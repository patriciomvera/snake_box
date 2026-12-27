import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s37955 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3219847) (lf 828752501456273430) (lf 155653)) (node (lf 123708011454609) (lf 9372026939125384740892) (lf 7969903271426765963326) (lf 123708011454609)) (node (lf 125908377182403) (lf 136353133035596) (lf 125908377182403) (lf 125908377182403)) (node (lf 110621361578709332299202606) (lf 5903633718300100444168) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1155211) (lf 1144013269854748683) (lf 7453232287984164061210) (lf 1155211)) (node (lf 1400875) (lf 918833285130797108) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 9371954915616207143002) (lf 7449731143) (lf 7449731143)) (node (lf 17114783975) (lf 999900281473581064) (lf 17114783975) (lf 17114783975))) (node (node (lf 1450129) (lf 1008922873824018516) (lf 8191120070829955956772) (lf 1450129)) (node (lf 62126769446929) (lf 1035930175722176566) (lf 62126769446929) (lf 62126769446929)) (node (lf 1794139) (lf 134702523645972) (lf 1794139) (lf 1794139)) (node (lf 3522841) (lf 828752500785184780) (lf 3522841) (lf 3522841))) (node (node (lf 120409073885339) (lf 9150359765465805717532) (lf 972878685991010346) (lf 120409073885339)) (node (lf 102816283967642) (lf 116560715481146) (lf 102816283967642) (lf 102816283967642)) (node (lf 13134604253569890156580) (lf 134702523875376) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3162439) (lf 6125039689778361270292) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335431) (lf 810733704162213916) (lf 7305703369191469744150) (lf 1335431)) (node (lf 12013854883) (lf 1026915279751790636) (lf 8191327257303536304202) (lf 12013854883)) (node (lf 15503843527) (lf 126458065109076) (lf 15503843527) (lf 15503843527)) (node (lf 9372026984762097385646) (lf 6493947543058389352456) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 112711552868493) (lf 125353654517814) (lf 7453376403172240179226) (lf 112711552868493)) (node (lf 6862972516324592599178) (lf 8412580087702768582708) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16175079631) (lf 9371981940512506298464) (lf 16175079631) (lf 16175079631)) (node (lf 69826975096895) (lf 8191264170624869285896) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 5704491029) (lf 15301959780) (lf 7453340379872779288612) (lf 5704491029)) (node (lf 16174686353) (lf 1080976068271767606) (lf 16174686353) (lf 16174686353)) (node (lf 69825498701915) (lf 1103492969447112726) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211559) (lf 8781415867995595816972) (lf 3211559) (lf 3211559))) (node (node (lf 1279039888305586188) (lf 1008892084880850972) (lf 972870984980430890) (lf 1279039888305586188)) (node (lf 140200686117023) (lf 9371972912422530613306) (lf 140200686117023) (lf 140200686117023)) (node (lf 135805726941383) (lf 1103489673596534846) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424597) (lf 7453232284685629177876) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630618117) (lf 918828887084204043) (lf 8781505945485701529622) (lf 4630618117)) (node (lf 15369347237) (lf 116559775957036) (lf 15369347237) (lf 15369347237)) (node (lf 99739700883462732043010058) (lf 9150611997831264501844) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811091) (lf 720650714149552136) (lf 811091) (lf 811091))) (node (node (lf 81605370723245044590002182) (lf 1008908580441292858) (lf 7453277327278972731424) (lf 81605370723245044590002182)) (node (lf 130303739076749) (lf 8855392017465150701620) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916739) (lf 1103464381204840456) (lf 14295916739) (lf 14295916739)) (node (lf 3227907) (lf 7453151215494289850380) (lf 3227907) (lf 3227907))) (node (node (lf 1237015) (lf 1117012563684425818) (lf 855785095410728998) (lf 1237015)) (node (lf 11363716796102272647188) (lf 16643981366) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9371954918371161129118) (lf 1103500666699710496) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3244337) (lf 7969849200743446724620) (lf 3244337) (lf 3244337))) (node (node (lf 4228112411) (lf 9371810766343270563868) (lf 8781541988576371720240) (lf 4228112411)) (node (lf 106115691389089) (lf 9150539929242110165056) (lf 106115691389089) (lf 106115691389089)) (node (lf 1621361844068098150) (lf 134703731245130) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3539297) (lf 999900282278887444) (lf 3539297) (lf 3539297)))) (node (node (node (lf 319495) (lf 12080701492) (lf 1071939182069088278) (lf 319495)) (node (lf 11879637157) (lf 8412724198492798189612) (lf 11879637157) (lf 11879637157)) (node (lf 1495237412451287052) (lf 131956428636256) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 958565) (lf 8191102041038283653128) (lf 958565) (lf 958565))) (node (node (lf 1187857) (lf 1116998269764829248) (lf 7969903254934091546656) (lf 1187857)) (node (lf 7449600047) (lf 9150593965840568942644) (lf 7449600047) (lf 7449600047)) (node (lf 1098997070630109380) (lf 1103464381473275916) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3178765) (lf 6272586616372495335436) (lf 3178765) (lf 3178765))) (node (node (lf 5972860937) (lf 1080990363735162982) (lf 8191264187117543702566) (lf 5972860937)) (node (lf 12953526453) (lf 1117019159478976566) (lf 12953526453) (lf 12953526453)) (node (lf 6913040483) (lf 1103489671985922086) (lf 6913040483) (lf 6913040483)) (node (lf 3522875) (lf 7305586274501646270484) (lf 3522875) (lf 3522875))) (node (node (lf 1318945) (lf 8412697168098940895260) (lf 108864000032838) (lf 1318945)) (node (lf 15235326147) (lf 9150593972437638709312) (lf 15235326147) (lf 15235326147)) (node (lf 1941733) (lf 7010393326728413020168) (lf 1941733) (lf 1941733)) (node (lf 3457393) (lf 828747003898052630) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 286731) (lf 3441021) (lf 828753600967917590) (lf 286731)) (node (lf 1008911880453079184) (lf 8043591158634331406380) (lf 8781623061066245931070) (lf 1008911880453079184)) (node (lf 14295801989) (lf 9150593979034708475980) (lf 14295801989) (lf 14295801989)) (node (lf 16175194319) (lf 6493929528659879837704) (lf 16175194319) (lf 16175194319))) (node (node (lf 1155085) (lf 112159246352438) (lf 7969759136447480545306) (lf 1155085)) (node (lf 10994466657705893576714) (lf 1035926877187260468) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1827023) (lf 8855473103149164445786) (lf 1827023) (lf 1827023)) (node (lf 1693419988264583272) (lf 7453340364479616499720) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10134659219) (lf 1080980468130512980) (lf 7010555471708161441828) (lf 10134659219)) (node (lf 11879702701) (lf 954868679756480566) (lf 11879702701) (lf 11879702701)) (node (lf 1558297154224275482) (lf 1103492969312894996) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3277083) (lf 8191093036038052151308) (lf 3277083) (lf 3277083))) (node (node (lf 6862900449933387776138) (lf 8043591149838238384156) (lf 7305766430581369323562) (lf 6862900449933387776138)) (node (lf 69823350956091) (lf 9371900854828492554298) (lf 69823350956091) (lf 69823350956091)) (node (lf 1099008066820260004) (lf 1103492971191943216) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3293511) (lf 7231844334202947633172) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597579) (lf 954848891969896476) (lf 882806692101259286) (lf 1597579)) (node (lf 8338730055520019054755) (lf 7084387488397454164012) (lf 8781650096957661364312) (lf 8338730055520019054755)) (node (lf 13356277897) (lf 8412697198885266473044) (lf 13356277897) (lf 13356277897)) (node (lf 1657386792662138928) (lf 7453178234893030866952) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 112711552966797) (lf 131948911968267) (lf 909811794104107034) (lf 112711552966797)) (node (lf 24741897609229) (lf 9371810779537410097204) (lf 24741897609229) (lf 24741897609229)) (node (lf 16175079629) (lf 8855473108646722584676) (lf 16175079629) (lf 16175079629)) (node (lf 1720444884563509310) (lf 8781623031379431981064) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 117108525670547) (lf 15436177510) (lf 7969885242734605287460) (lf 117108525670547)) (node (lf 3691421747) (lf 981901273039798326) (lf 3691421747) (lf 3691421747)) (node (lf 12913153249393756454942) (lf 1103492969715548186) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326247) (lf 7969786150348663422988) (lf 3326247) (lf 3326247))) (node (node (lf 88521223348365) (lf 1116978477548355612) (lf 909828291610361904) (lf 88521223348365)) (node (lf 1144019871287689390) (lf 9150666026733141884986) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1108016365720846534) (lf 1103500669115629636) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3359067) (lf 828755799856988180) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9463472261) (lf 1026915279751708683) (lf 7969885235038023893014) (lf 9463472261)) (node (lf 99517413499013) (lf 8486457131592242069548) (lf 99517413499013) (lf 99517413499013)) (node (lf 120410282221763) (lf 9371981933915436531796) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023669) (lf 828752500516749320) (lf 2023669) (lf 2023669))) (node (node (lf 1433745) (lf 1080966172666970123) (lf 882806692772347936) (lf 1433745)) (node (lf 1062944631225090188) (lf 123157382692916) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 981901281160872082) (lf 1103478674856214536) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3416479) (lf 8781316788803793485836) (lf 3416479) (lf 3416479))) (node (node (lf 86871553228934) (lf 1035951068926492768) (lf 972878685722574886) (lf 86871553228934)) (node (lf 99517816152213) (lf 1035947767908483126) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332690018337) (lf 1103475378200330276) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375413) (lf 7969885229540465754124) (lf 3375413) (lf 3375413))) (node (node (lf 6375858207) (lf 116558702215196) (lf 8191327243009885143088) (lf 6375858207)) (node (lf 106115624272032) (lf 125357211287616) (lf 106115624272032) (lf 106115624272032)) (node (lf 15906660555) (lf 1103512765085892696) (lf 15906660555) (lf 15906660555)) (node (lf 3457381) (lf 7969849205141493235732) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1368199) (lf 1008905279020367883) (lf 6493974574551758274586) (lf 1368199)) (node (lf 11879637129) (lf 8486529189186280128556) (lf 11879637129) (lf 11879637129)) (node (lf 13758980237) (lf 131956697071716) (lf 13758980237) (lf 13758980237)) (node (lf 2007269) (lf 7010528434717234380808) (lf 2007269) (lf 2007269))) (node (node (lf 2214731785) (lf 13691314252) (lf 8191327234213792120864) (lf 2214731785)) (node (lf 16040468655) (lf 9371972909123995729972) (lf 16040468655) (lf 16040468655)) (node (lf 1098997070629994644) (lf 1103478675124649996) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3162383) (lf 7305604284502109274124) (lf 3162383) (lf 3162383))) (node (node (lf 50031738724379) (lf 1144040758518464614) (lf 972868785957175334) (lf 50031738724379)) (node (lf 136352328261812) (lf 1144050653250650166) (lf 136352328261812) (lf 136352328261812)) (node (lf 15369789635) (lf 1103500667102363686) (lf 15369789635) (lf 15369789635)) (node (lf 3309887) (lf 675621314945531924) (lf 3309887) (lf 3309887))) (node (node (lf 6509830173) (lf 8412724189696705167388) (lf 111063023288394) (lf 6509830173)) (node (lf 14161633475) (lf 9371972915721065496640) (lf 14161633475) (lf 14161633475)) (node (lf 16175177933) (lf 8190984947447971807240) (lf 16175177933) (lf 16175177933)) (node (lf 3391859) (lf 6051252714582900473878) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 7969741119849947774998) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 9150395803058917769260) (lf 7969903275824812474438) (lf 2885984291)) (node (lf 56630151012419) (lf 9150611993433217990732) (lf 56630151012419) (lf 56630151012419)) (node (lf 140203907735759) (lf 7305586267904576503816) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 42334217805837) (lf 1105974) (lf 909828290133966874) (lf 42334217805837)) (node (lf 96218878664867) (lf 7084387492795500675124) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040714443) (lf 9372026973210245202010) (lf 16040714443) (lf 16040714443)) (node (lf 136905708437720) (lf 8781505937789120135176) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10403111059) (lf 14630838362) (lf 792723701350400036) (lf 10403111059)) (node (lf 132504104607919) (lf 1026926274868150326) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610245001371) (lf 1103469879702585366) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490077) (lf 7453232280287582666764) (lf 3490077) (lf 3490077))) (node (node (lf 8043618172539877081226) (lf 8855247889082935050268) (lf 7969876238833885413418) (lf 8043618172539877081226)) (node (lf 96111964126363120197550110) (lf 136351925076026) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029942616163) (lf 134703329247300) (lf 61029942616163) (lf 61029942616163)) (node (lf 3260747) (lf 8191075026037589147668) (lf 3260747) (lf 3260747)))) (node (node (node (lf 7158066364012550996100) (lf 981870490002604060) (lf 999900282413105174) (lf 7158066364012550996100)) (node (lf 10773132750418740527108) (lf 9371783753541599313964) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1777861) (lf 9371927890719907987540) (lf 1777861) (lf 1777861)) (node (lf 16175194289) (lf 6493974564656153624584) (lf 16175194289) (lf 16175194289))) (node (node (lf 7527046286980976582794) (lf 139646432886795) (lf 7453223284083444187168) (lf 7527046286980976582794)) (node (lf 1351104630041640972) (lf 8855355988668131672116) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1843345) (lf 9372026978707803340900) (lf 1843345) (lf 1843345)) (node (lf 140203773386943) (lf 6051198665889813790732) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 117110136348821) (lf 16643981323) (lf 909817291662245924) (lf 117110136348821)) (node (lf 12148170915) (lf 1080980466318344246) (lf 12148170915) (lf 12148170915)) (node (lf 123710025195679) (lf 1103478676466827296) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260715) (lf 909828289194442764) (lf 3260715) (lf 3260715))) (node (node (lf 86321998758028) (lf 9150422815860589019164) (lf 1071957878195994672) (lf 86321998758028)) (node (lf 1144019321196232862) (lf 8412634137495366893632) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1108016365720617126) (lf 1103492972668338246) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3277151) (lf 828759098391920660) (lf 3277151) (lf 3277151)))) (node (node (node (lf 11074117765) (lf 1116987274648551468) (lf 7969903249436533407766) (lf 11074117765)) (node (lf 10847144907794593103878) (lf 123156845821996) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893198019) (lf 123159932829786) (lf 13893198019) (lf 13893198019)) (node (lf 2023651) (lf 7969732104954111623176) (lf 2023651) (lf 2023651))) (node (node (lf 1695883) (lf 954868683179196480) (lf 999900283084193824) (lf 1695883)) (node (lf 3288719399) (lf 136351522422836) (lf 3288719399) (lf 3288719399)) (node (lf 12544308436063486623812) (lf 1103490769484300296) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3547567) (lf 6493929530858903093260) (lf 3547567) (lf 3547567))) (node (node (lf 2214780949) (lf 1080989263955099748) (lf 7305766428382346068006) (lf 2214780949)) (node (lf 9002839869819446395028) (lf 1026943867054456886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1585320401457315872) (lf 1103490771363348516) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3506485) (lf 972854492306014220) (lf 3506485) (lf 3506485))) (node (node (lf 14966595743) (lf 9150539909450900865052) (lf 972881985465417790) (lf 14966595743)) (node (lf 1597507) (lf 8265123235300205346880) (lf 1597507) (lf 1597507)) (node (lf 16040681643) (lf 5460866824533992112136) (lf 16040681643) (lf 16040681643)) (node (lf 3309929) (lf 8191264177221939052564) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1188959098322862084) (lf 1026919680415924276) (lf 7453205266386399789082) (lf 1188959098322862084)) (node (lf 12416491657) (lf 8855473077860397006892) (lf 12416491657) (lf 12416491657)) (node (lf 15906480269) (lf 136354877866086) (lf 15906480269) (lf 15906480269)) (node (lf 8523817079) (lf 7305703361494888349704) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805715085) (lf 1026932871938015243) (lf 828753601907441700) (lf 10805715085)) (node (lf 12819226791) (lf 9150666023434607001652) (lf 12819226791) (lf 12819226791)) (node (lf 8120901717) (lf 1103500665357533196) (lf 8120901717) (lf 8120901717)) (node (lf 3293455) (lf 6272613637970259607564) (lf 3293455) (lf 3293455))) (node (node (lf 85232590831888008332066826) (lf 1144046255204073483) (lf 7010555475006696325162) (lf 85232590831888008332066826)) (node (lf 1414164371814629418) (lf 8486367067296275890234) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504007331) (lf 134702523826218) (lf 15504007331) (lf 15504007331)) (node (lf 3440961) (lf 6272586620770541846548) (lf 3440961) (lf 3440961))) (node (node (lf 6510092321) (lf 8486529180390187106332) (lf 122058139566174) (lf 6510092321)) (node (lf 55531042086981) (lf 9150666030031676768320) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906480301) (lf 6493920521460625080328) (lf 15906480301) (lf 15906480301)) (node (lf 3375481) (lf 7231844335302459260950) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 828755799991205910) (lf 1335429)) (node (lf 11476967587) (lf 954857684640120876) (lf 8781623065464292442182) (lf 11476967587)) (node (lf 1468229558850871302) (lf 9372062994310682837068) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 17114718415) (lf 675614717875765256) (lf 17114718415) (lf 17114718415))) (node (node (lf 81000834017453136398098442) (lf 123154362794038) (lf 7453340374375221149722) (lf 81000834017453136398098442)) (node (lf 12550774955) (lf 9150422829054728552500) (lf 12550774955) (lf 12550774955)) (node (lf 1695949) (lf 9150612004428334268512) (lf 1695949) (lf 1695949)) (node (lf 3113076) (lf 7969885227341442498568) (lf 3113076) (lf 3113076))) (node (node (lf 14161240211) (lf 15033171979) (lf 972878685588357156) (lf 14161240211)) (node (lf 106114751766673) (lf 954875276826345526) (lf 106114751766673) (lf 106114751766673)) (node (lf 120410617757850) (lf 1103478675795738646) (lf 120410617757850) (lf 120410617757850)) (node (lf 3277089) (lf 7305676342096147333132) (lf 3277089) (lf 3277089))) (node (node (lf 15944730714125) (lf 864776894657511452) (lf 7969903260431649685546) (lf 15944730714125)) (node (lf 106115691405487) (lf 9150593969139103825978) (lf 106115691405487) (lf 106115691405487)) (node (lf 61029808136231) (lf 134704671424600) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457357) (lf 828752501322055700) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483101701) (lf 1144000076588236828) (lf 7453340372176197894166) (lf 2483101701)) (node (lf 15369281699) (lf 9150449846254446313516) (lf 15369281699) (lf 15369281699)) (node (lf 118760544960648) (lf 9150593983432754987092) (lf 118760544960648) (lf 118760544960648)) (node (lf 958547) (lf 7305631303900850290696) (lf 958547) (lf 958547))) (node (node (lf 385035) (lf 12483354682) (lf 7969741125347505913888) (lf 385035)) (node (lf 95119232770189) (lf 8043735278220454035508) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 9372063008604333998182) (lf 1728595) (lf 1728595)) (node (lf 140203706269886) (lf 828743704692031500) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 954862087519248530) (lf 1008926169741606919) (lf 828755801064947750) (lf 954862087519248530)) (node (lf 837768498751226002) (lf 15033172022) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 140202699612319) (lf 1103489671583268896) (lf 140202699612319) (lf 140202699612319)) (node (lf 3457325) (lf 1071957875780075532) (lf 3457325) (lf 3457325))) (node (node (lf 2214846487) (lf 8412580074508629049372) (lf 855780693203468336) (lf 2214846487)) (node (lf 175926223028256) (lf 116561118134336) (lf 175926223028256) (lf 175926223028256)) (node (lf 66528037642343) (lf 1103512763877933126) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408225) (lf 855785094202769428) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221798021) (lf 98959670804491) (lf 8191327228716233981974) (lf 13221798021)) (node (lf 11745419427) (lf 136350985551916) (lf 11745419427) (lf 11745419427)) (node (lf 1679437) (lf 136354072559706) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 7010510420318724866056) (lf 1859763) (lf 1859763))) (node (node (lf 1433759) (lf 1026926277485690944) (lf 7969849211738563002400) (lf 1433759)) (node (lf 4228243499) (lf 8855419039062914973748) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530437) (lf 1103503963624030216) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227913) (lf 7969669056758351577100) (lf 3227913) (lf 3227913))) (node (node (lf 5972959255) (lf 1144039658738401380) (lf 7453367402570055188518) (lf 5972959255)) (node (lf 11437260579116744491030) (lf 1080989262411497526) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101321377) (lf 134701181108260) (lf 15101321377) (lf 15101321377)) (node (lf 3424567) (lf 6272568606372032331796) (lf 3424567) (lf 3424567))) (node (node (lf 12819095703) (lf 125354795368476) (lf 972885284000301124) (lf 12819095703)) (node (lf 5033746499) (lf 9150566950839874437184) (lf 5033746499) (lf 5033746499)) (node (lf 130857723052202) (lf 6051162634893771505672) (lf 130857723052202) (lf 130857723052202)) (node (lf 3309935) (lf 972858890352525332) (lf 3309935) (lf 3309935)))) (node (node (node (lf 106507) (lf 1080962875676033076) (lf 828752501724708890) (lf 106507)) (node (lf 96768164659336) (lf 9372026947921477763116) (lf 96768164659336) (lf 96768164659336)) (node (lf 5302214727) (lf 139654620758136) (lf 5302214727) (lf 5302214727)) (node (lf 8523800631) (lf 882806691161735176) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879456905) (lf 1117004867103031372) (lf 7010528450110397169700) (lf 11879456905)) (node (lf 1450033) (lf 12482723894) (lf 1450033) (lf 1450033)) (node (lf 136904298930389) (lf 1103472078591655956) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277079) (lf 7969714092754625363980) (lf 3277079) (lf 3277079))) (node (node (lf 102815008792731) (lf 7822194192156302082076) (lf 792726999885283370) (lf 102815008792731)) (node (lf 102816351084699) (lf 8412634134196832010298) (lf 102816351084699) (lf 102816351084699)) (node (lf 57731139264549) (lf 1103492970789290026) (lf 57731139264549) (lf 57731139264549)) (node (lf 3547567) (lf 7305604288900155785236) (lf 3547567) (lf 3547567))) (node (node (lf 123708011454623) (lf 8855473069064303984668) (lf 7453376422963449479230) (lf 123708011454623)) (node (lf 13758931139) (lf 9150539935839179931724) (lf 13758931139) (lf 13758931139)) (node (lf 69826572574799) (lf 7969660047360073564168) (lf 69826572574799) (lf 69826572574799)) (node (lf 3473785) (lf 720658410730946582) (lf 3473785) (lf 3473785)))))) (node (node (node (node (node (lf 286725) (lf 3375485) (lf 7305649325995941199894) (lf 286725)) (node (lf 864779649745649808) (lf 9372062967922403770396) (lf 8191264200311683235902) (lf 864779649745649808)) (node (lf 14295867589) (lf 139651667968076) (lf 14295867589) (lf 14295867589)) (node (lf 13503584176538181550126) (lf 6051207670890045292552) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1269899) (lf 102263909990454) (lf 6494019610548032061466) (lf 1269899)) (node (lf 32438747504683) (lf 12080037940) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449862223) (lf 8486529214475047567450) (lf 7449862223) (lf 7449862223)) (node (lf 139654621749478) (lf 101164197412872) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 1204243) (lf 1008922874092453972) (lf 765702103586127908) (lf 1204243)) (node (lf 11215908654132681342992) (lf 1080966172666970166) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232909840411) (lf 1103486372243030036) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162395) (lf 7010501415318493364236) (lf 3162395) (lf 3162395))) (node (node (lf 102815008776339) (lf 810733698457960476) (lf 999900283755282474) (lf 102815008776339)) (node (lf 855786745484361882) (lf 8412670162993851039802) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 13134604255219358924836) (lf 1103486374122078256) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3211591) (lf 6272613642368306118676) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597575) (lf 85771235541020) (lf 7453277321781414592534) (lf 1597575)) (node (lf 15235080355) (lf 1080958476085542956) (lf 972888577166475338) (lf 15235080355)) (node (lf 1035941177349128326) (lf 131955623329876) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1974385) (lf 828747002958528520) (lf 1974385) (lf 1974385))) (node (node (lf 95118293049477) (lf 126452897726518) (lf 8781541976481743814682) (lf 95118293049477)) (node (lf 1417261) (lf 8486367063997741006900) (lf 1417261) (lf 1417261)) (node (lf 1843405) (lf 9150666047623862812768) (lf 1843405) (lf 1843405)) (node (lf 69826438225983) (lf 8781559980984648679432) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5704687637) (lf 15435874311) (lf 7969849213937586257956) (lf 5704687637)) (node (lf 132504104607889) (lf 1117004865827602486) (lf 132504104607889) (lf 132504104607889)) (node (lf 69825498701903) (lf 1103500666028621846) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227943) (lf 828759097855049740) (lf 3227943) (lf 3227943))) (node (node (lf 88521223397525) (lf 1026906483658768412) (lf 8781623050071129653290) (lf 88521223397525)) (node (lf 140200551866543) (lf 8855473085556978401338) (lf 140200551866543) (lf 140200551866543)) (node (lf 135805726941351) (lf 1103500668712976446) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490133) (lf 7969741118750436147220) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483200005) (lf 954857688062918700) (lf 7453367393773962166294) (lf 2483200005)) (node (lf 12148056197) (lf 8043735273822407524396) (lf 12148056197) (lf 12148056197)) (node (lf 12175202411205714526218) (lf 9371972926716181774420) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 811059) (lf 8781370829800298774536) (lf 811059) (lf 811059))) (node (node (lf 1187979) (lf 1026922978950807610) (lf 7969786161343779700768) (lf 1187979)) (node (lf 792728653582860428) (lf 9150539922645040398388) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916691) (lf 1103469878763061256) (lf 14295916691) (lf 14295916691)) (node (lf 3252619) (lf 7969660049559096819724) (lf 3252619) (lf 3252619))) (node (node (lf 3691175955) (lf 1144034161448697946) (lf 882806693175001126) (lf 3691175955)) (node (lf 1387172460461588500) (lf 17046683702) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1144037465621381278) (lf 1103503965234642976) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3260721) (lf 855760901994168332) (lf 3260721) (lf 3260721))) (node (node (lf 6375596059) (lf 8855355975473992138780) (lf 7969903263730184568880) (lf 6375596059)) (node (lf 106115691323553) (lf 9371900858127027437632) (lf 106115691323553) (lf 106115691323553)) (node (lf 1621361844068098148) (lf 1103512764146368586) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3375461) (lf 101165002719252) (lf 3375461) (lf 3375461)))) (node (node (node (lf 581639) (lf 12080021515) (lf 6051252716781923729434) (lf 581639)) (node (lf 12416508069) (lf 8855446056262632734764) (lf 12416508069) (lf 12416508069)) (node (lf 182524098150412) (lf 136354475212896) (lf 182524098150412) (lf 182524098150412)) (node (lf 958549) (lf 8781397851398063046664) (lf 958549) (lf 958549))) (node (node (lf 1140957193) (lf 1116998270033264704) (lf 8191264183819008819232) (lf 1140957193)) (node (lf 11879702699) (lf 8486529193584326639668) (lf 11879702699) (lf 11879702699)) (node (lf 1098997070630109332) (lf 720652914045222924) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3195149) (lf 6493947545257412608012) (lf 3195149) (lf 3195149))) (node (node (lf 5972959241) (lf 1117019160485757030) (lf 909818391173873702) (lf 5972959241)) (node (lf 136902151184565) (lf 1144040757645852726) (lf 136902151184565) (lf 136902151184565)) (node (lf 6913024067) (lf 1103490771497566246) (lf 6913024067) (lf 6913024067)) (node (lf 3211583) (lf 7453160227091591118868) (lf 3211583) (lf 3211583))) (node (node (lf 35736342749213) (lf 8486484144393913319452) (lf 1071965575314260038) (lf 35736342749213)) (node (lf 13624729795) (lf 8486529200181396406336) (lf 13624729795) (lf 13624729795)) (node (lf 1941709) (lf 7305541231908302716936) (lf 1941709) (lf 1941709)) (node (lf 3482023) (lf 7010456384819777716246) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548875) (lf 3473789) (lf 7010510428015306260502) (lf 548875)) (node (lf 1008911880453062800) (lf 8412526040109193527340) (lf 999903577860980798) (lf 1008911880453062800)) (node (lf 15369543813) (lf 9371954907919625748556) (lf 15369543813) (lf 15369543813)) (node (lf 16175194287) (lf 828744803935240200) (lf 16175194287) (lf 16175194287))) (node (node (lf 24740957921293) (lf 112159514787894) (lf 828759098794573850) (lf 24740957921293)) (node (lf 10994520702001000833034) (lf 1080962874132054068) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1958095) (lf 9150621008329054142554) (lf 1958095) (lf 1958095)) (node (lf 1693419988264583256) (lf 7969849198544423469064) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10403094675) (lf 1117009264881107028) (lf 7453277329477995986980) (lf 10403094675)) (node (lf 106114751783085) (lf 12885426230) (lf 106114751783085) (lf 106114751783085)) (node (lf 1558295504352788506) (lf 1103500665894404116) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293467) (lf 738667311682322444) (lf 3293467) (lf 3293467))) (node (node (lf 8043492070650799079562) (lf 8264952078723155656732) (lf 7453340383171314171946) (lf 8043492070650799079562)) (node (lf 69823350956087) (lf 123157785346106) (lf 69823350956087) (lf 69823350956087)) (node (lf 1099004218327990436) (lf 1103500667773452336) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342663) (lf 7305631310497920057364) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 954848892238331932) (lf 891813891356016662) (lf 1335443)) (node (lf 1351717) (lf 102266124582956) (lf 1071975465952804952) (lf 1351717)) (node (lf 1777863) (lf 8486484175180238897236) (lf 1777863) (lf 1777863)) (node (lf 202317723713584) (lf 8191047997842755108872) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 6346382602072256233604) (lf 131950724382774) (lf 972862188887408666) (lf 6346382602072256233604)) (node (lf 26941055082509) (lf 112162266251316) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101173905) (lf 9150621013826612281444) (lf 15101173905) (lf 15101173905)) (node (lf 140204310388959) (lf 5534689831825006821388) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 117110136283283) (lf 16107233392) (lf 8781541981979301953572) (lf 117110136283283)) (node (lf 3959857203) (lf 1008922871206674486) (lf 3959857203) (lf 3959857203)) (node (lf 12913288357382577569822) (lf 134700510019610) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162411) (lf 792710507210866700) (lf 3162411) (lf 3162411))) (node (node (lf 720662262378037388) (lf 1144000075715231772) (lf 972878686393663536) (lf 720662262378037388)) (node (lf 1144019871287689374) (lf 9372026955618059157562) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1108016365720846502) (lf 1103503967650562116) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391835) (lf 7010528441314304147476) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000343173) (lf 1026915282369413164) (lf 8191246163922941165590) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 8855392013067104190508) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758980291) (lf 9150666041026793046100) (lf 13758980291) (lf 13758980291)) (node (lf 2007267) (lf 7010501413119470108680) (lf 2007267) (lf 2007267))) (node (node (lf 1695889) (lf 1080966174479351866) (lf 891813892027105312) (lf 1695889)) (node (lf 1062946280693858444) (lf 125356405981236) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1744981) (lf 134702523547656) (lf 1744981) (lf 1744981)) (node (lf 3449251) (lf 5682272791614206427148) (lf 3449251) (lf 3449251))) (node (node (lf 86871553228934) (lf 1080987065200279648) (lf 999900283486847014) (lf 86871553228934)) (node (lf 101716973625493) (lf 1080983764853276726) (lf 101716973625493) (lf 101716973625493)) (node (lf 193520556818520) (lf 1103478676735262756) (lf 193520556818520) (lf 193520556818520)) (node (lf 3391797) (lf 8781541968785162420236) (lf 3391797) (lf 3391797))) (node (node (lf 10805829787) (lf 8043735265026314502172) (lf 972874283515314224) (lf 10805829787)) (node (lf 106115624206496) (lf 131954281152576) (lf 106115624206496) (lf 106115624206496)) (node (lf 15906463915) (lf 134705073422430) (lf 15906463915) (lf 15906463915)) (node (lf 3506533) (lf 7453376399873705295892) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1630343) (lf 1008905281906409524) (lf 828750302701420570) (lf 1630343)) (node (lf 12416508041) (lf 8855464070661142249516) (lf 12416508041) (lf 12416508041)) (node (lf 112713566560397) (lf 136354743648356) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007253) (lf 7305676339897124077576) (lf 2007253) (lf 2007253))) (node (node (lf 3288473609) (lf 13691347020) (lf 972865487422292000) (lf 3288473609)) (node (lf 11745452199) (lf 8855473082258443518004) (lf 11745452199) (lf 11745452199)) (node (lf 1777753) (lf 134702523580428) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 7453178237092054122508) (lf 3211535) (lf 3211535))) (node (node (lf 50031738740763) (lf 1117024658043895920) (lf 999890383721447462) (lf 50031738740763)) (node (lf 1531963) (lf 7822284280641524072506) (lf 1531963) (lf 1531963)) (node (lf 15369789603) (lf 134701315325990) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 5903651739295679725588) (lf 3350935) (lf 3350935))) (node (node (lf 35736342732817) (lf 8486511165991677591580) (lf 999917876880851032) (lf 35736342732817)) (node (lf 15235375299) (lf 8855473088855513284672) (lf 15235375299) (lf 15235375299)) (node (lf 16175177901) (lf 5534689829625983565832) (lf 16175177901) (lf 16175177901)) (node (lf 3424627) (lf 6493974572352735019030) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 8191102048734865047574) (lf 1106053)) (node (lf 2886000675) (lf 837764092583657516) (lf 8191264204709729747014) (lf 2886000675)) (node (lf 1468216364241534982) (lf 8855473095452583051340) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 17114718439) (lf 7453160220494521352200) (lf 17114718439) (lf 17114718439))) (node (node (lf 80999653353768227677749252) (lf 442379) (lf 972878684917268506) (lf 80999653353768227677749252)) (node (lf 11745468587) (lf 102266661453876) (lf 11745468587) (lf 11745468587)) (node (lf 14966972615) (lf 9372063002007264231514) (lf 14966972615) (lf 14966972615)) (node (lf 136905708437688) (lf 7305793433487435923464) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12013723795) (lf 14630871130) (lf 855785095276511268) (lf 12013723795)) (node (lf 12953460909) (lf 1035933474257109046) (lf 12953460909) (lf 12953460909)) (node (lf 122060489244874) (lf 1103472078725873686) (lf 122060489244874) (lf 122060489244874)) (node (lf 3522845) (lf 6494019602851450667020) (lf 3522845) (lf 3522845))) (node (node (lf 1286173) (lf 9150395794262824747036) (lf 7453376411968333201450) (lf 1286173)) (node (lf 96114251527134608856825886) (lf 139650460008506) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 61029942616135) (lf 134703463465030) (lf 61029942616135) (lf 61029942616135)) (node (lf 3293515) (lf 720657311219318804) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1089541) (lf 1026906486276390940) (lf 101165136936982) (lf 1089541)) (node (lf 10773348923200854310916) (lf 105564659515436) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613961) (lf 8412724220483030745172) (lf 1613961) (lf 1613961)) (node (lf 16175177905) (lf 828750301493461000) (lf 16175177905) (lf 16175177905))) (node (node (lf 7527046286980775231620) (lf 139647305891894) (lf 7969732118148251156512) (lf 7527046286980775231620)) (node (lf 1351106279510409228) (lf 9150503893848021368884) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1974417) (lf 9372063007504822370404) (lf 1974417) (lf 1974417)) (node (lf 140204243271902) (lf 6124985642184786214924) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 117110136283269) (lf 16644137080) (lf 972867686445547556) (lf 117110136283269)) (node (lf 12148170899) (lf 1117009263874179126) (lf 12148170899) (lf 12148170899)) (node (lf 140202833862863) (lf 134702523744288) (lf 140202833862863) (lf 140202833862863)) (node (lf 3309867) (lf 972878683977744396) (lf 3309867) (lf 3309867))) (node (node (lf 87971467526284) (lf 9371783744745506291740) (lf 7231979457584931782704) (lf 87971467526284)) (node (lf 1581121) (lf 8855355995265201438784) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 1103500669249847366) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3318163) (lf 7010555462912068419604) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 1116987274916986924) (lf 8191264178321450680342) (lf 13221601413)) (node (lf 10847144912192639614982) (lf 125355869110316) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14698537163) (lf 125358956118106) (lf 14698537163) (lf 14698537163)) (node (lf 2023635) (lf 8191093033839028895752) (lf 2023635) (lf 2023635))) (node (node (lf 1302663) (lf 12886007872) (lf 101165808025632) (lf 1302663)) (node (lf 4228259887) (lf 139650057355316) (lf 4228259887) (lf 4228259887)) (node (lf 12544308436063486623764) (lf 909801899371872264) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3383707) (lf 828744804203675660) (lf 3383707) (lf 3383707))) (node (node (lf 1543675913) (lf 1080989262411497483) (lf 7453340380972290916390) (lf 1543675913)) (node (lf 1098977826827436180) (lf 1035951066443415606) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 193520556769312) (lf 909817292534661156) (lf 193520556769312) (lf 193520556769312)) (node (lf 3522869) (lf 8781623033578455236620) (lf 3522869) (lf 3522869))) (node (node (lf 10671579287) (lf 9371900838335818137628) (lf 999903583229689918) (lf 10671579287)) (node (lf 4765294659) (lf 8412697187890150195264) (lf 4765294659) (lf 4765294659)) (node (lf 15235375275) (lf 5534653800828964536328) (lf 15235375275) (lf 15235375275)) (node (lf 3342697) (lf 909808495569223700) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1122437) (lf 1035926879402246196) (lf 8191075029336124031002) (lf 1122437)) (node (lf 12416589961) (lf 9150620983040286703660) (lf 12416589961) (lf 12416589961)) (node (lf 130305886822541) (lf 139653412798566) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147495) (lf 7453277314084833198088) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879456909) (lf 1026932874555457612) (lf 7453232293481722200100) (lf 11879456909)) (node (lf 16040452263) (lf 9372026952319524274228) (lf 16040452263) (lf 16040452263)) (node (lf 8120967257) (lf 134699570495500) (lf 8120967257) (lf 8120967257)) (node (lf 3326223) (lf 7010483400919983849484) (lf 3326223) (lf 3326223))) (node (node (lf 85232590957989897477251082) (lf 1144046256076603504) (lf 7305703380186586021930) (lf 85232590957989897477251082)) (node (lf 1414164371814629402) (lf 8855301948771138011194) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1859779) (lf 1103489672254357546) (lf 1859779) (lf 1859779)) (node (lf 3473729) (lf 6493947549655459119124) (lf 3473729) (lf 3473729))) (node (node (lf 87046201075363972919820304) (lf 8855464061865049227292) (lf 130854232637544) (lf 87046201075363972919820304)) (node (lf 11953868503918561476612) (lf 9372026958916594040896) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1957999) (lf 828743704423596040) (lf 1957999) (lf 1957999)) (node (lf 3408249) (lf 7453205264187376533526) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 7305676347593705472022) (lf 1597573)) (node (lf 12013838499) (lf 11543167020) (lf 999907975907491910) (lf 12013838499)) (node (lf 12027736546106338197510) (lf 119860995244116) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 17114718383) (lf 8781325793804024987656) (lf 17114718383) (lf 17114718383))) (node (node (lf 86321394720901) (lf 123154631229494) (lf 8191210137324945391642) (lf 86321394720901)) (node (lf 11745452195) (lf 9371783757939645825076) (lf 11745452195) (lf 11745452195)) (node (lf 15101190349) (lf 9371972933313251541088) (lf 15101190349) (lf 15101190349)) (node (lf 2007277) (lf 8191246156226359771144) (lf 2007277) (lf 2007277))) (node (node (lf 7748434236364146507923) (lf 15033524320) (lf 101166076461092) (lf 7748434236364146507923)) (node (lf 132504104607917) (lf 13690830902) (lf 132504104607917) (lf 132504104607917)) (node (lf 999919527894007962) (lf 134702523662358) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195173) (lf 7453250294686092181516) (lf 3195173) (lf 3195173))) (node (node (lf 18143888187405) (lf 918820090991263772) (lf 8191264189316566958122) (lf 18143888187405)) (node (lf 106115691405471) (lf 8486529196882861523002) (lf 106115691405471) (lf 106115691405471)) (node (lf 131407143526599) (lf 134705074077790) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490125) (lf 7453223277486374420500) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630585349) (lf 810742499986800684) (lf 7969849206241004863510) (lf 4630585349)) (node (lf 99517413499043) (lf 9371810775139363586092) (lf 99517413499043) (lf 99517413499043)) (node (lf 1663051) (lf 9371954912317672259668) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 7453205256490795139080) (lf 974947) (lf 974947))) (node (node (lf 647179) (lf 12482723851) (lf 8191102054232423186464) (lf 647179)) (node (lf 130303739125925) (lf 8265096207105371308084) (lf 130303739125925) (lf 130303739125925)) (node (lf 6107603027) (lf 9372063014101892137072) (lf 6107603027) (lf 6107603027)) (node (lf 1148553160883421374) (lf 7010429357724455305228) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 954862087049461892) (lf 1026940571136852058) (lf 7453250308979743342630) (lf 954862087049461892)) (node (lf 1482805) (lf 15301640246) (lf 1482805) (lf 1482805)) (node (lf 1144037465621479630) (lf 1103490771094913056) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3522861) (lf 7231979437793722482700) (lf 3522861) (lf 3522861))) (node (node (lf 4228128799) (lf 8486367050803601473564) (lf 7453367408067613327408) (lf 4228128799)) (node (lf 1441187619047604256) (lf 8412670166292385923136) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 66528037642341) (lf 1103500669518282826) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440993) (lf 891813891221798932) (lf 3440993) (lf 3440993)))) (node (node (node (lf 7231862348606289805445) (lf 98965375074356) (lf 972859989864153110) (lf 7231862348606289805445)) (node (lf 15503515811) (lf 8265123224305089069100) (lf 15503515811) (lf 15503515811)) (node (lf 42336231399437) (lf 139652607492186) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 7305658325498614562824) (lf 1728691) (lf 1728691))) (node (node (lf 1695903) (lf 1035933476472012864) (lf 7453376406470775062560) (lf 1695903)) (node (lf 7449468971) (lf 9150566944242804670516) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530389) (lf 134699302060040) (lf 119311307530389) (lf 119311307530389)) (node (lf 3260681) (lf 5903651734897633214476) (lf 3260681) (lf 3260681))) (node (node (lf 5972877321) (lf 1144039658134208523) (lf 7453376409769309945894) (lf 5972877321)) (node (lf 11437512784544503578662) (lf 1117018059967332406) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101272225) (lf 1103512761596231716) (lf 15101272225) (lf 15101272225)) (node (lf 3522871) (lf 6493929535256949604372) (lf 3522871) (lf 3522871))) (node (node (lf 14966579351) (lf 131951865233436) (lf 909835988728627270) (lf 14966579351)) (node (lf 13356277955) (lf 8412724209487914467392) (lf 13356277955) (lf 13356277955)) (node (lf 129757540335786) (lf 6124949611188743929864) (lf 129757540335786) (lf 129757540335786)) (node (lf 3375473) (lf 8781623037976501747732) (lf 3375473) (lf 3375473)))) (node (node (node (lf 221195) (lf 1080962874132037643) (lf 7453223280784909303834) (lf 221195)) (node (lf 101166211170440) (lf 9372062976718496792620) (lf 101166211170440) (lf 101166211170440)) (node (lf 6375989323) (lf 8412724223781565628506) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 891813890416492552) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187977) (lf 14228185172) (lf 7305676355290286866468) (lf 1187977)) (node (lf 35737416622125) (lf 981886979388424246) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711885013) (lf 1103473178103300116) (lf 16711885013) (lf 16711885013)) (node (lf 3293463) (lf 8191075021639542636556) (lf 3293463) (lf 3293463))) (node (node (lf 120407194837147) (lf 8043555121041219354652) (lf 8781442906086034505770) (lf 120407194837147)) (node (lf 104466155454634) (lf 8855355991966666555450) (lf 104466155454634) (lf 104466155454634)) (node (lf 57731139018789) (lf 1103500667370799146) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195205) (lf 7453178241490100633620) (lf 3195205) (lf 3195205))) (node (node (lf 106113677893777) (lf 9150620974244193681436) (lf 7969885257028256448574) (lf 106113677893777)) (node (lf 14295802051) (lf 123158993305676) (lf 14295802051) (lf 14295802051)) (node (lf 69826438291535) (lf 8191020976244990836744) (lf 69826438291535) (lf 69826438291535)) (node (lf 3506553) (lf 8781370837496880168982) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 548869) (lf 3391869) (lf 7453223278585886048278) (lf 548869)) (node (lf 1008894837821505680) (lf 7822230229749414133804) (lf 909831585313407038) (lf 1008894837821505680)) (node (lf 15369609413) (lf 9150566957436944203852) (lf 15369609413) (lf 15369609413)) (node (lf 16175194343) (lf 6124994647185017716744) (lf 16175194343) (lf 16175194343))) (node (node (lf 1400971) (lf 105562176487478) (lf 7010528444612839030810) (lf 1400971)) (node (lf 32438613270563) (lf 981883680853508148) (lf 32438613270563) (lf 32438613270563)) (node (lf 1695947) (lf 8855464095949909688410) (lf 1695947) (lf 1695947)) (node (lf 2039929) (lf 1071957875511640072) (lf 2039929) (lf 2039929))) (node (node (lf 1812111379) (lf 1026937272601968724) (lf 8781415881189735350308) (lf 1812111379)) (node (lf 11216124826914795126800) (lf 1116994970222805046) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 50033349713947) (lf 1103489670777962516) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195163) (lf 7453223273088327909388) (lf 3195163) (lf 3195163))) (node (node (lf 120409073901723) (lf 7084360458003596869660) (lf 101166479114282) (lf 120409073901723)) (node (lf 1564735) (lf 8855392020763685584954) (lf 1564735) (lf 1564735)) (node (lf 130307497435301) (lf 1103489672657010736) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227975) (lf 828750302298767380) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204363) (lf 837755301926486044) (lf 7969786155846221561878) (lf 1204363)) (node (lf 12013887651) (lf 1116987273641377836) (lf 8781623067663315697738) (lf 12013887651)) (node (lf 1630405) (lf 136353669906516) (lf 1630405) (lf 1630405)) (node (lf 62129856913457) (lf 7010456377123196321800) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112710479093893) (lf 131948911968263) (lf 7969903251635556663322) (lf 112710479093893)) (node (lf 26941055131685) (lf 8855301945472603127860) (lf 26941055131685) (lf 26941055131685)) (node (lf 1974477) (lf 9372026976508780085344) (lf 1974477) (lf 1974477)) (node (lf 1720444884563640414) (lf 8191327221019652587528) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 46732801187861) (lf 15436144742) (lf 8191210142822503530532) (lf 46732801187861)) (node (lf 8855301943827497320592) (lf 1144026463994478646) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 69825364451407) (lf 134700241584150) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260711) (lf 7010555458514021908492) (lf 3260711) (lf 3260711))) (node (node (lf 88521223397517) (lf 1035913683047727132) (lf 999892582744703018) (lf 88521223397517)) (node (lf 140200551866527) (lf 9150620990736868098106) (lf 140200551866527) (lf 140200551866527)) (node (lf 131407143297191) (lf 1103503967247908926) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539285) (lf 8191102047635353419796) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630683653) (lf 11543830572) (lf 8191237156723686408214) (lf 4630683653)) (node (lf 15369412773) (lf 8265096202707324796972) (lf 15369412773) (lf 15369412773)) (node (lf 12175256455500754599946) (lf 8855473099850629562452) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 679987) (lf 6272631650169745866760) (lf 679987) (lf 679987))) (node (node (lf 1187975) (lf 1035930178205564986) (lf 792721502327144480) (lf 1187975)) (node (lf 1062946280693907620) (lf 9371900851529957670964) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569923) (lf 1103472077786349576) (lf 14698569923) (lf 14698569923)) (node (lf 3318163) (lf 8191020978444014092300) (lf 3318163) (lf 3318163))) (node (node (lf 3691241495) (lf 1026943869671735392) (lf 891813892429758502) (lf 3691241495)) (node (lf 101716973740197) (lf 1008926169741606966) (lf 101716973740197) (lf 101716973740197)) (node (lf 1144036915530023070) (lf 87968782811168) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3309873) (lf 7453367388276404027404) (lf 3309873) (lf 3309873))) (node (node (lf 4228112407) (lf 9150503880653881835548) (lf 909823888732012592) (lf 4228112407)) (node (lf 106115288670369) (lf 119859653066816) (lf 106115288670369) (lf 106115288670369)) (node (lf 16040960203) (lf 1103503968992739416) (lf 16040960203) (lf 16040960203)) (node (lf 3391845) (lf 1071957876316946452) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1122439) (lf 981883684142137396) (lf 6125039693076896153626) (lf 1122439)) (node (lf 11208532105) (lf 9150593961442522431532) (lf 11208532105) (lf 11208532105)) (node (lf 13758980293) (lf 139653010145376) (lf 13758980293) (lf 13758980293)) (node (lf 958517) (lf 6494019600652427411464) (lf 958517) (lf 958517))) (node (node (lf 2214731789) (lf 1144019867797536832) (lf 909815092638990368) (lf 2214731789)) (node (lf 11879702695) (lf 8855464075059188760628) (lf 11879702695) (lf 11879702695)) (node (lf 9002984002601856041108) (lf 1103472078054785036) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244301) (lf 828747003226963980) (lf 3244301) (lf 3244301))) (node (node (lf 1261056276323008520) (lf 1117019160754192486) (lf 8781559997477323096102) (lf 1261056276323008520)) (node (lf 16711622837) (lf 1117024657037197366) (lf 16711622837) (lf 16711622837)) (node (lf 15504023779) (lf 909818392046288934) (lf 15504023779) (lf 15504023779)) (node (lf 3244351) (lf 7969669061156398088212) (lf 3244351) (lf 3244351))) (node (node (lf 4362346527) (lf 8855419025868775440412) (lf 972888582535184458) (lf 4362346527)) (node (lf 14161600707) (lf 8855464081656258527296) (lf 14161600707) (lf 14161600707)) (node (lf 1941677) (lf 7453115184498247565320) (lf 1941677) (lf 1941677)) (node (lf 3539313) (lf 7453178242589612261398) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 286739) (lf 3506557) (lf 7305658333195195957270) (lf 286739)) (node (lf 1335331) (lf 8486313016404165951532) (lf 1071961172301643838) (lf 1335331)) (node (lf 117111747289221) (lf 8486529206778466173004) (lf 117111747289221) (lf 117111747289221)) (node (lf 140203907735783) (lf 7010438362724686807048) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 42334217707533) (lf 116557292929078) (lf 7453277323980437848090) (lf 42334217707533)) (node (lf 10994520700901422022666) (lf 1116991671687888948) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 13893198023) (lf 9371981937213971415130) (lf 13893198023) (lf 13893198023)) (node (lf 1693419988130267224) (lf 8191210127429340741640) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12013707411) (lf 1117009265149542484) (lf 7969786163542802956324) (lf 12013707411)) (node (lf 12953460911) (lf 981890277923356726) (lf 12953460911) (lf 12953460911)) (node (lf 122610245066955) (lf 134700107366420) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375389) (lf 6272640659568023879692) (lf 3375389) (lf 3375389))) (node (node (lf 8043618172539944263818) (lf 8412526031313100505116) (lf 855777394668585002) (lf 8043618172539944263818)) (node (lf 34638576148527) (lf 125356808634426) (lf 34638576148527) (lf 34638576148527)) (node (lf 1099008066820014244) (lf 1103503966308384816) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3162443) (lf 7453205263087864905748) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597587) (lf 10470088732) (lf 909828289865531414) (lf 1597587)) (node (lf 55528894275619) (lf 8412553061706957799468) (lf 1071978764487688286) (lf 55528894275619)) (node (lf 1630345) (lf 8855419056655101018196) (lf 1630345) (lf 1630345)) (node (lf 202317723664432) (lf 6051252706886319079432) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 7526974222789667537028) (lf 136348502523958) (lf 999883786651680794) (lf 7526974222789667537028)) (node (lf 1351106279510458404) (lf 8043699249423435006004) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16174915729) (lf 9371981942711529554020) (lf 16174915729) (lf 16174915729)) (node (lf 140204310388927) (lf 5682263784414951669772) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 99516339626117) (lf 16107266160) (lf 7969903257133114802212) (lf 99516339626117)) (node (lf 3959873587) (lf 1026937269984591926) (lf 3959873587) (lf 3959873587)) (node (lf 123710025195727) (lf 1103472079396962336) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195179) (lf 882806691430170636) (lf 3195179) (lf 3195179))) (node (node (lf 87971467575444) (lf 7084387479601361141788) (lf 999900284157935664) (lf 87971467575444)) (node (lf 9371810785588751483038) (lf 9372062984415078187066) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1071983720075411622) (lf 134703328591940) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3440987) (lf 7453250299084138692628) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221568645) (lf 1035922481624170540) (lf 891795196571336726) (lf 13221568645)) (node (lf 1368103) (lf 9150539918246993887276) (lf 1368103) (lf 1368103)) (node (lf 14698520779) (lf 9372026969911710318676) (lf 14698520779) (lf 14698520779)) (node (lf 2007251) (lf 7305649318299359805448) (lf 2007251) (lf 2007251))) (node (node (lf 1302667) (lf 1116994971498381370) (lf 909828290536620064) (lf 1302667)) (node (lf 1433647) (lf 126455917625396) (lf 1433647) (lf 1433647)) (node (lf 48933972369429) (lf 1103486371437723656) (lf 48933972369429) (lf 48933972369429)) (node (lf 3482023) (lf 6051207673089068548108) (lf 3482023) (lf 3482023))) (node (node (lf 10134634630) (lf 1117015862219309152) (lf 101166210678822) (lf 10134634630)) (node (lf 1098979476296319140) (lf 1117012562409111606) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1585320401457315872) (lf 134702523777060) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424565) (lf 7969903243938975268876) (lf 3424565) (lf 3424565))) (node (node (lf 10805829783) (lf 8412670146501176623132) (lf 8781623053369664536624) (lf 10805829783)) (node (lf 869299194036617376) (lf 136352327729216) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16040878283) (lf 1071978764957499486) (lf 16040878283) (lf 16040878283)) (node (lf 3539301) (lf 8781541973183208931348) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1122313) (lf 1026919680147488820) (lf 7010483408616565243930) (lf 1122313)) (node (lf 12416589989) (lf 9150611975841031946284) (lf 12416589989) (lf 12416589989)) (node (lf 15906480325) (lf 139653278580836) (lf 15906480325) (lf 15906480325)) (node (lf 2007221) (lf 7453250292487068925960) (lf 2007221) (lf 2007221))) (node (node (lf 3288604689) (lf 981896878281670732) (lf 8781623044573571514400) (lf 3288604689)) (node (lf 12819226795) (lf 9150620987438333214772) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769429) (lf 1103490769752735756) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244303) (lf 7969687071156861091852) (lf 3244303) (lf 3244303))) (node (node (lf 50031738707987) (lf 1117024658312331376) (lf 8781650069469870669862) (lf 50031738707987)) (node (lf 34638576050203) (lf 105565599039546) (lf 34638576050203) (lf 34638576050203)) (node (lf 1892579) (lf 1103512761730449446) (lf 1892579) (lf 1892579)) (node (lf 3375425) (lf 6051225691885624573972) (lf 3375425) (lf 3375425))) (node (node (lf 53330676293661) (lf 8855446047466539712540) (lf 118759604682840) (lf 53330676293661)) (node (lf 8338874188302428700867) (lf 9150620994035402981440) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906676941) (lf 5682263782215928414216) (lf 15906676941) (lf 15906676941)) (node (lf 3539315) (lf 828750302432985110) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 747680008495218710) (lf 1138821)) (node (lf 6644129827) (lf 864785690750533676) (lf 8781560015069509140550) (lf 6644129827)) (node (lf 12027736546106338197510) (lf 9150621000632472748108) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911055) (lf 7969669054559328321544) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000833945388945089052676) (lf 1138742) (lf 999900282681540634) (lf 81000833945388945089052676)) (node (lf 102815948431523) (lf 8412553066105004310580) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714439) (lf 8486529217773582450784) (lf 16040714439) (lf 16040714439)) (node (lf 1121531563521802424) (lf 7453367386077380771848) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14161207443) (lf 15033171975) (lf 891813892295540772) (lf 14161207443)) (node (lf 11879686289) (lf 1080969471201902646) (lf 11879686289) (lf 11879686289)) (node (lf 122060489244826) (lf 1103473178237517846) (lf 122060489244826) (lf 122060489244826)) (node (lf 3178785) (lf 828755799320117260) (lf 3178785) (lf 3178785))) (node (node (lf 18143888236565) (lf 9371756723147742019612) (lf 7969885246033140170794) (lf 18143888236565)) (node (lf 96114251527134608588390430) (lf 8412697184591615311930) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 61029942616103) (lf 111063023394890) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342667) (lf 6272631656766815633428) (lf 3342667) (lf 3342667)))) (node (node (node (lf 872488965) (lf 1080949681804935196) (lf 1071957876451164182) (lf 872488965)) (node (lf 11611185315) (lf 8486367059599694495788) (lf 11611185315) (lf 11611185315)) (node (lf 14564237449) (lf 8486511196778003169364) (lf 14564237449) (lf 14564237449)) (node (lf 132507124990128) (lf 7010483398720960593928) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 253969) (lf 864793392365174842) (lf 828753601639006240) (lf 253969)) (node (lf 97318390292645) (lf 9371864822732938641460) (lf 97318390292645) (lf 97318390292645)) (node (lf 16175079569) (lf 9150666050922397696102) (lf 16175079569) (lf 16175079569)) (node (lf 140204243271870) (lf 6272559594774731063308) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 810733704834072708) (lf 17046757502) (lf 8781650068370359042084) (lf 810733704834072708)) (node (lf 12550824099) (lf 1144030862041055286) (lf 12550824099) (lf 12550824099)) (node (lf 140202833862815) (lf 855771897982861344) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391789) (lf 999900281742016524) (lf 3391789) (lf 3391789))) (node (node (lf 1302559) (lf 105563585773596) (lf 7453340386469849055280) (lf 1302559)) (node (lf 35738356162593) (lf 9150503900445091135552) (lf 35738356162593) (lf 35738356162593)) (node (lf 62129454243941) (lf 1103503967784779846) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342687) (lf 7453277320681902964756) (lf 3342687) (lf 3342687)))) (node (node (node (lf 11074183301) (lf 1144008871808172043) (lf 909809595080851478) (lf 11074183301)) (node (lf 10847144912193109417990) (lf 126455380754476) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14698504387) (lf 126458467762266) (lf 14698504387) (lf 14698504387)) (node (lf 2023603) (lf 6272640657369000624136) (lf 2023603) (lf 2023603))) (node (node (lf 1433735) (lf 12885426187) (lf 1071957877122252832) (lf 1433735)) (node (lf 7449485359) (lf 8412697181293080428596) (lf 7449485359) (lf 7449485359)) (node (lf 12544308434414017740820) (lf 1103492968507588616) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3178761) (lf 7305586270103599759372) (lf 3178761) (lf 3178761))) (node (node (lf 5972877333) (lf 1117018060974129252) (lf 855775195645329446) (lf 5972877333)) (node (lf 1098979476296204436) (lf 1080987063388209206) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15101321433) (lf 1103492970386636836) (lf 15101321433) (lf 15101321433)) (node (lf 3359031) (lf 5682272796012252938260) (lf 3359031) (lf 3359031))) (node (node (lf 12819095707) (lf 119857237147676) (lf 104465953521726) (lf 12819095707)) (node (lf 5033730115) (lf 8486484164185122619456) (lf 5033730115) (lf 5033730115)) (node (lf 130857723248842) (lf 5682227753418909384712) (lf 130857723248842) (lf 130857723248842)) (node (lf 3244399) (lf 8781559987581718446100) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1187977) (lf 1035926879670681652) (lf 6272631660065350516762) (lf 1187977)) (node (lf 828759099600830600) (lf 9371981911925203976236) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1062962225558880396) (lf 136355548954736) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121147447) (lf 7969786148149640167432) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187981) (lf 1035940073810214988) (lf 6494019616045590200356) (lf 1187981)) (node (lf 16040583343) (lf 9372062981116543303732) (lf 16040583343) (lf 16040583343)) (node (lf 1549304248956297300) (lf 1103464382010146836) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3211543) (lf 7305631306099873546252) (lf 3211543) (lf 3211543))) (node (node (lf 85232590957989897410068490) (lf 1144050654123114616) (lf 7453277332776530870314) (lf 85232590957989897410068490)) (node (lf 1414162721943142426) (lf 9150449853951027707962) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1859747) (lf 1103490771766001706) (lf 1859747) (lf 1859747)) (node (lf 3506497) (lf 828747003763834900) (lf 3506497) (lf 3506497))) (node (node (lf 106113677910173) (lf 9150611967044938924060) (lf 7453367415764194721854) (lf 106113677910173)) (node (lf 11953940561512599404548) (lf 9372062987713613070400) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 69826572574823) (lf 7305577260705321746440) (lf 69826572574823) (lf 69826572574823)) (node (lf 3424633) (lf 7969714098252183502870) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1138823) (lf 136348770959367) (lf 7453250300183650320406) (lf 1138823)) (node (lf 15235063971) (lf 981879282806997036) (lf 8781650087062056714310) (lf 15235063971)) (node (lf 13893165251) (lf 123159530176596) (lf 13893165251) (lf 13893165251)) (node (lf 140203773452495) (lf 6125012661583527231496) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 95118293082253) (lf 125353386082358) (lf 855768598575562778) (lf 95118293082253)) (node (lf 12550791339) (lf 105565196386356) (lf 12550791339) (lf 12550791339)) (node (lf 1843407) (lf 8855473106447699329120) (lf 1843407) (lf 1843407)) (node (lf 1999084) (lf 891787499989942280) (lf 1999084) (lf 1999084))) (node (node (lf 1220629) (lf 15301927012) (lf 1071957877390688292) (lf 1220629)) (node (lf 12953460881) (lf 981896874993221686) (lf 12953460881) (lf 12953460881)) (node (lf 1826911) (lf 1103489670912180246) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 7969759128750899150860) (lf 3227941) (lf 3227941))) (node (node (lf 1279039888305635348) (lf 10469425180) (lf 909820590197129258) (lf 1279039888305635348)) (node (lf 140200686117051) (lf 8855464078357723643962) (lf 140200686117051) (lf 140200686117051)) (node (lf 131407143526567) (lf 16443179112) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375445) (lf 6272640663966070390804) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1409392645) (lf 810742494416699403) (lf 8191210135125922136086) (lf 1409392645)) (node (lf 12148121765) (lf 112161729380396) (lf 12148121765) (lf 12148121765)) (node (lf 50033081294923) (lf 8486529211176512684116) (lf 50033081294923) (lf 50033081294923)) (node (lf 974931) (lf 7969714090555602108424) (lf 974931) (lf 974931))) (node (node (lf 647199) (lf 12483387450) (lf 828755800662294560) (lf 647199)) (node (lf 97318390243469) (lf 8412670159695316156468) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107586627) (lf 1103458883646619656) (lf 6107586627) (lf 6107586627)) (node (lf 3187075) (lf 7231790286609372577804) (lf 3187075) (lf 3187075))) (node (node (lf 7822230220957683957892) (lf 1080983764853276679) (lf 828759099599880230) (lf 7822230220957683957892)) (node (lf 1387172460461703204) (lf 15435874358) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1008928926708908190) (lf 909815093511405600) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178801) (lf 7305766414088694906892) (lf 3178801) (lf 3178801))) (node (node (lf 6375612447) (lf 8855301932278463594524) (lf 7453376415266868084784) (lf 6375612447)) (node (lf 175926222913568) (lf 8486457142587358347328) (lf 175926222913568) (lf 175926222913568)) (node (lf 1621357445551800420) (lf 1103503968053215306) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3490145) (lf 909828289731313684) (lf 3490145) (lf 3490145)))) (node (node (node (lf 73735) (lf 954862086109429812) (lf 8781623039076013375510) (lf 73735)) (node (lf 15503581351) (lf 8855419034664868462636) (lf 15503581351) (lf 15503581351)) (node (lf 182524098199620) (lf 125359358771296) (lf 182524098199620) (lf 182524098199620)) (node (lf 1108019663920054450) (lf 7453232278088559411208) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1695919) (lf 1035933476740448320) (lf 7969885240535582031904) (lf 1695919)) (node (lf 4228243495) (lf 8412724202890844700724) (lf 4228243495) (lf 4228243495)) (node (lf 117112149942421) (lf 1103512759717183496) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293449) (lf 6051225687487578062860) (lf 3293449) (lf 3293449))) (node (node (lf 2214764553) (lf 1144039659006836836) (lf 8191246172719034187814) (lf 2214764553)) (node (lf 11437512784544503578646) (lf 1144039658134208566) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709958062240) (lf 1103478676869480486) (lf 123709958062240) (lf 123709958062240)) (node (lf 3359035) (lf 828744804740546580) (lf 3359035) (lf 3359035))) (node (node (lf 14966841503) (lf 136349911810076) (lf 972886383511928902) (lf 14966841503)) (node (lf 13624713411) (lf 8486511185782886891584) (lf 13624713411) (lf 13624713411)) (node (lf 130857051963562) (lf 6272523563778688778248) (lf 130857051963562) (lf 130857051963562)) (node (lf 3408241) (lf 5903651740395191353366) (lf 3408241) (lf 3408241)))) (node (node (node (lf 352267) (lf 1080962875944468532) (lf 6272640667264605274138) (lf 352267)) (node (lf 101166882275464) (lf 837768490630168628) (lf 101166882275464) (lf 101166882275464)) (node (lf 7449731147) (lf 8486511200076538052698) (lf 7449731147) (lf 7449731147)) (node (lf 17114800375) (lf 909828288926007304) (lf 17114800375) (lf 17114800375))) (node (node (lf 11879587985) (lf 14228217940) (lf 7453250307880231714852) (lf 11879587985)) (node (lf 35737416605713) (lf 1008908577555300406) (lf 35737416605713) (lf 35737416605713)) (node (lf 16711950553) (lf 1103475377126588436) (lf 16711950553) (lf 16711950553)) (node (lf 3408153) (lf 720652913172807692) (lf 3408153) (lf 3408153))) (node (node (lf 102814874558611) (lf 8412490002516081475612) (lf 891813892698193962) (lf 102814874558611)) (node (lf 104466155454618) (lf 9150503897146556252218) (lf 104466155454618) (lf 104466155454618)) (node (lf 13134604255219359170628) (lf 134701583761450) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3227973) (lf 7969687075554907602964) (lf 3227973) (lf 3227973))) (node (node (lf 123705863938193) (lf 9371981903129110954012) (lf 891817186803892286) (lf 123705863938193)) (node (lf 15369543875) (lf 126457528238156) (lf 15369543875) (lf 15369543875)) (node (lf 69826438291503) (lf 666607518621007880) (lf 69826438291503) (lf 69826438291503)) (node (lf 3539321) (lf 6272631657866327261206) (lf 3539321) (lf 3539321)))))) (node (node (node (node (node (lf 155659) (lf 3416479) (lf 7969732112650693017622) (lf 155659)) (node (lf 1008911880453079196) (lf 98967589650476) (lf 972881980096708670) (lf 1008911880453079196)) (node (lf 15369674949) (lf 8855446073854818779212) (lf 15369674949) (lf 15369674949)) (node (lf 17114734831) (lf 6272568599774962565128) (lf 17114734831) (lf 17114734831))) (node (node (lf 1663115) (lf 105562444922934) (lf 7453250302382673575962) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 1026919677798301748) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695943) (lf 9150612001129799385178) (lf 1695943) (lf 1695943)) (node (lf 13872496543863466164312) (lf 7305766411889671651336) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1812127763) (lf 1035944471588290644) (lf 828759099465662500) (lf 1812127763)) (node (lf 11216124835161333678096) (lf 1144016568389681206) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1558297154224275530) (lf 1103490770289606676) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244315) (lf 7969732107153134878732) (lf 3244315) (lf 3244315))) (node (node (lf 120409073868947) (lf 98966515908636) (lf 7231979454286396899370) (lf 120409073868947)) (node (lf 35738356244535) (lf 9150539925943575281722) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099008066820260036) (lf 1103490772168654896) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3260743) (lf 7010483405318030360596) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335435) (lf 864776899690758172) (lf 855785094336987158) (lf 1335435)) (node (lf 15235113123) (lf 1144008871808253996) (lf 999917871512141912) (lf 15235113123)) (node (lf 14564253893) (lf 139652204838996) (lf 14564253893) (lf 14564253893)) (node (lf 202317723713640) (lf 7305604282303086018568) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 112711552835717) (lf 131950455947318) (lf 8191264180520473935898) (lf 112711552835717)) (node (lf 26941055131661) (lf 9150449850652492824628) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679505) (lf 9372063005305799114848) (lf 1679505) (lf 1679505)) (node (lf 1720444884563640382) (lf 972852293282758664) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 99516339626131) (lf 15435874315) (lf 7453376408669798318116) (lf 99516339626131)) (node (lf 1466419) (lf 14227767350) (lf 1466419) (lf 1466419)) (node (lf 69825364451359) (lf 765696606900404250) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309863) (lf 7453277316283856453644) (lf 3309863) (lf 3309863))) (node (node (lf 86322065875085) (lf 1080949679992520732) (lf 891813893100847152) (lf 86322065875085)) (node (lf 864796144299262110) (lf 9371981919621785370682) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 135805189808295) (lf 134702925938750) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277145) (lf 6494019607249497178132) (lf 3277145) (lf 3277145)))) (node (node (node (lf 4630814725) (lf 11543863340) (lf 7453376400973216923670) (lf 4630814725)) (node (lf 15369281669) (lf 8412670155297269645356) (lf 15369281669) (lf 15369281669)) (node (lf 13893214411) (lf 9150621005030519259220) (lf 13893214411) (lf 13893214411)) (node (lf 13651122103079349665842) (lf 6493992579054663139336) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1302673) (lf 1080966172666970119) (lf 855785095008075808) (lf 1302673)) (node (lf 1062946280693907596) (lf 119858847760436) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14698569875) (lf 1103473177297993736) (lf 14698569875) (lf 14698569875)) (node (lf 3326211) (lf 666609717644263436) (lf 3326211) (lf 3326211))) (node (node (lf 10256632915856606773254) (lf 1035951068658057312) (lf 909828290939273254) (lf 10256632915856606773254)) (node (lf 101716973740181) (lf 1026940568519524406) (lf 101716973740181) (lf 101716973740181)) (node (lf 1843297) (lf 134700912672800) (lf 1843297) (lf 1843297)) (node (lf 3326257) (lf 7969876222341210996748) (lf 3326257) (lf 3326257))) (node (node (lf 6375596055) (lf 9371864809538799108124) (lf 8781560002974881234992) (lf 6375596055)) (node (lf 106115624272048) (lf 123158187999296) (lf 106115624272048) (lf 106115624272048)) (node (lf 16040960171) (lf 134704670769240) (lf 16040960171) (lf 16040960171)) (node (lf 3424613) (lf 7453340371076686266388) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1237127) (lf 1008905279020367879) (lf 6272613645666841002010) (lf 1237127)) (node (lf 12416589991) (lf 9371954890327439704108) (lf 12416589991) (lf 12416589991)) (node (lf 15906480331) (lf 126459138850916) (lf 15906480331) (lf 15906480331)) (node (lf 2040053) (lf 828755799051681800) (lf 2040053) (lf 2040053))) (node (node (lf 3288473613) (lf 954875280517398604) (lf 8781559994178788212768) (lf 3288473613)) (node (lf 12819243183) (lf 9150611980239078457396) (lf 12819243183) (lf 12819243183)) (node (lf 1098995421161226388) (lf 1103475376589717516) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293453) (lf 7010456379322219577356) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 1144040758250029158) (lf 8191327237512327004198) (lf 1269787)) (node (lf 16711688377) (lf 1144046255204073526) (lf 16711688377) (lf 16711688377)) (node (lf 1876195) (lf 1103492970520854566) (lf 1876195) (lf 1876195)) (node (lf 3277119) (lf 8191029990041315360788) (lf 3277119) (lf 3277119))) (node (node (lf 4362346525) (lf 9150566931048665137180) (lf 999910180299456586) (lf 4362346525)) (node (lf 15235342531) (lf 9150611986836148224064) (lf 15235342531) (lf 15235342531)) (node (lf 16175177957) (lf 7969624018563054534664) (lf 16175177957) (lf 16175177957)) (node (lf 3359091) (lf 8191048005539336503318) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548899) (lf 3539325) (lf 7453232285785140805654) (lf 548899)) (node (lf 2617548835) (lf 8855247897879028072492) (lf 8781650085962545086532) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 8855464088253328293964) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507192058031) (lf 7231799291609604079624) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 42334217674757) (lf 116557561364534) (lf 792718203792261146) (lf 42334217674757)) (node (lf 10994520702000933650442) (lf 1144013269854765108) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14966972619) (lf 9150666044325327929434) (lf 14966972619) (lf 14966972619)) (node (lf 136905775325369) (lf 855758702970912776) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161191059) (lf 1144030862913814612) (lf 8191147092427720228900) (lf 14161191059)) (node (lf 16174686383) (lf 1008911876090232886) (lf 16174686383) (lf 16174686383)) (node (lf 122610245066907) (lf 1103466581167652886) (lf 122610245066907) (lf 122610245066907)) (node (lf 3440925) (lf 828753600296828940) (lf 3440925) (lf 3440925))) (node (node (lf 8043618171440365453450) (lf 8486313007608072929308) (lf 7453367404769078444074) (lf 8043618171440365453450)) (node (lf 69823216705591) (lf 131953878499386) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892455) (lf 134701986414640) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 7969714097152671875092) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597603) (lf 10470121500) (lf 972878684648833046) (lf 1597603)) (node (lf 55528894341157) (lf 9150422824656682041388) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564253833) (lf 9150566961834990714964) (lf 14564253833) (lf 14564253833)) (node (lf 16175194349) (lf 6125039683181291503624) (lf 16175194349) (lf 16175194349))) (node (node (lf 7527046280383705464964) (lf 136348770959414) (lf 828752502127362080) (lf 7527046280383705464964)) (node (lf 1351106279510458380) (lf 8412634130898297126964) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1974497) (lf 9150666049822886068324) (lf 1974497) (lf 1974497)) (node (lf 140204310257855) (lf 5903624713299868942348) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 117108525670533) (lf 16644104312) (lf 8191264186018032074788) (lf 117108525670533)) (node (lf 12550840499) (lf 1035944469373550646) (lf 12550840499) (lf 12550840499)) (node (lf 140202833862875) (lf 1103473178908606496) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244331) (lf 891813890684928012) (lf 3244331) (lf 3244331))) (node (node (lf 87971467575436) (lf 8855274910680699322396) (lf 101166881767472) (lf 87971467575436)) (node (lf 1144019871287591070) (lf 112163071557696) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1108012517094375590) (lf 1103512763743715396) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3244383) (lf 7969759133148945661972) (lf 3244383) (lf 3244383)))) (node (node (node (lf 10000375941) (lf 1080958476085461003) (lf 8781541974282720559126) (lf 10000375941)) (node (lf 10846928735012479320070) (lf 119858310889516) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410416439491) (lf 9372062998708729348180) (lf 120410416439491) (lf 120410416439491)) (node (lf 2007219) (lf 7453223270889304653832) (lf 2007219) (lf 2007219))) (node (node (lf 1433739) (lf 1144016569262653498) (lf 972878685319921696) (lf 1433739)) (node (lf 3288719403) (lf 131953475846196) (lf 3288719403) (lf 3288719403)) (node (lf 48933972254741) (lf 1103489669972656136) (lf 48933972254741) (lf 48933972254741)) (node (lf 3514795) (lf 6272568601973985820684) (lf 3514795) (lf 3514795))) (node (node (lf 10604437638) (lf 1035953267681312868) (lf 1071957877524906022) (lf 10604437638)) (node (lf 1098979476296319124) (lf 1144034160575987766) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 193520556818464) (lf 1103489671851704356) (lf 193520556818464) (lf 193520556818464)) (node (lf 3473717) (lf 909804097522712588) (lf 3473717) (lf 3473717))) (node (node (lf 12819112095) (lf 8855392004271011168284) (lf 909831590682116158) (lf 12819112095)) (node (lf 106115221553312) (lf 139650862661696) (lf 106115221553312) (lf 106115221553312)) (node (lf 16040878251) (lf 134706147213416) (lf 16040878251) (lf 16040878251)) (node (lf 3228009) (lf 7969903248337021779988) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1140924421) (lf 1026919677798285323) (lf 7305631313796454940698) (lf 1140924421)) (node (lf 11879620745) (lf 9371972904725949218860) (lf 11879620745) (lf 11879620745)) (node (lf 13758931085) (lf 131956831289446) (lf 13758931085) (lf 13758931085)) (node (lf 2023543) (lf 8191120055436793167880) (lf 2023543) (lf 2023543))) (node (node (lf 9731940489) (lf 1008918476045942860) (lf 6272640672762163413028) (lf 9731940489)) (node (lf 16040452267) (lf 9371981916323250487348) (lf 16040452267) (lf 16040452267)) (node (lf 6510288981) (lf 1103492968776024076) (lf 6510288981) (lf 6510288981)) (node (lf 3260687) (lf 693631315408535564) (lf 3260687) (lf 3260687))) (node (node (lf 85231410240267290920763402) (lf 1144046255808168048) (lf 828759099868315690) (lf 85231410240267290920763402)) (node (lf 32439015923739) (lf 8412580091001303466042) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504007363) (lf 1103478677137915946) (lf 15504007363) (lf 15504007363)) (node (lf 3408193) (lf 6125012668180596998164) (lf 3408193) (lf 3408193))) (node (node (lf 4362346513) (lf 9150593952646429409308) (lf 1071975470918910040) (lf 4362346513)) (node (lf 1613893) (lf 9371981922920320254016) (lf 1613893) (lf 1613893)) (node (lf 15906676909) (lf 5903624711100845686792) (lf 15906676909) (lf 15906676909)) (node (lf 3252619) (lf 7010483406417541988374) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 6494019608349008805910) (lf 1204357)) (node (lf 11208532131) (lf 918828887084285996) (lf 972886378143219782) (lf 11208532131)) (node (lf 1468229558381068294) (lf 9150666036628746534988) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 16040911023) (lf 8191029983444245594120) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000834017446539126980612) (lf 119856096297014) (lf 101165405372442) (lf 81000834017446539126980612)) (node (lf 11611234467) (lf 8855274923874838855732) (lf 11611234467) (lf 11611234467)) (node (lf 16040845519) (lf 8855464099248444571744) (lf 16040845519) (lf 16040845519)) (node (lf 136905573990584) (lf 7453376393276635529224) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 12013756563) (lf 15033491552) (lf 909828290805055524) (lf 12013756563)) (node (lf 16174686381) (lf 1116998268757737526) (lf 16174686381) (lf 16174686381)) (node (lf 122060489179290) (lf 1103475377260806166) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211553) (lf 7010528436916257636364) (lf 3211553) (lf 3211553))) (node (node (lf 18143888236557) (lf 837755296490635292) (lf 8781541985277836836906) (lf 18143888236557)) (node (lf 96114251522628260181950494) (lf 8412724206189379584058) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 57731273252903) (lf 134703731900490) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391821) (lf 6493992585651732906004) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1409359877) (lf 1116978478823964700) (lf 7305766419586253045782) (lf 1409359877)) (node (lf 12148056227) (lf 8855301941074556616748) (lf 12148056227) (lf 12148056227)) (node (lf 1777801) (lf 8855446078252865290324) (lf 1777801) (lf 1777801)) (node (lf 974965) (lf 7231844327605877866504) (lf 974965) (lf 974965))) (node (node (lf 647185) (lf 918836587893719098) (lf 7453232291282698944544) (lf 647185)) (node (lf 97318390292621) (lf 116560312827956) (lf 97318390292621) (lf 97318390292621)) (node (lf 1080987069697327248) (lf 9372026979807314968678) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 140204243140798) (lf 6493920523659648335884) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 954848892909928580) (lf 17046790270) (lf 6494019617145101828134) (lf 954848892909928580)) (node (lf 12550824083) (lf 14630469686) (lf 12550824083) (lf 12550824083)) (node (lf 140202699612367) (lf 1103486373048336416) (lf 140202699612367) (lf 140202699612367)) (node (lf 3440941) (lf 101164465848332) (lf 3440941) (lf 3440941))) (node (node (lf 2214846491) (lf 8043645193033766928412) (lf 7969849220534656024624) (lf 2214846491)) (node (lf 175926223028272) (lf 9371864829330008408128) (lf 175926223028272) (lf 175926223028272)) (node (lf 66527500755045) (lf 134703462809670) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375457) (lf 7969786154746709934100) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221666949) (lf 98965106638900) (lf 8781559988681230073878) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 131952938975276) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8043708269824413548682) (lf 131956025983066) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859795) (lf 828753600028393480) (lf 1859795) (lf 1859795))) (node (node (lf 1695879) (lf 12886040640) (lf 7453340377673756033056) (lf 1695879)) (node (lf 3154468903) (lf 8486484157588052852788) (lf 3154468903) (lf 3154468903)) (node (lf 12544308436063486509076) (lf 1103500665089097736) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3211529) (lf 7453160222693544607756) (lf 3211529) (lf 3211529))) (node (node (lf 2214780937) (lf 1117018061242564708) (lf 8781505954281794551846) (lf 2214780937)) (node (lf 34638307581975) (lf 1035953265466703926) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025179297) (lf 1103500666968145956) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408183) (lf 5903633724897170210836) (lf 3408183) (lf 3408183))) (node (node (lf 14966579355) (lf 123155772080156) (lf 909834889216999492) (lf 14966579355)) (node (lf 5570601027) (lf 8855419045659984740416) (lf 5570601027) (lf 5570601027)) (node (lf 130857723248810) (lf 5903588682303826657288) (lf 130857723248810) (lf 130857723248810)) (node (lf 3285391) (lf 8191327227616722354196) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1138699) (lf 1080962874132037639) (lf 6493992588950267789338) (lf 1138699)) (node (lf 101166882275492) (lf 9150666019036560490540) (lf 101166882275492) (lf 101166882275492)) (node (lf 1695823) (lf 139654083887216) (lf 1695823) (lf 1695823)) (node (lf 8523800679) (lf 855785093397463048) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805715081) (lf 1080976070084001868) (lf 828755800930730020) (lf 10805715081)) (node (lf 8781505959783715651750) (lf 864793387331960886) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101272277) (lf 1103469879568367636) (lf 15101272277) (lf 15101272277)) (node (lf 3227927) (lf 7453205258689818394636) (lf 3227927) (lf 3227927))) (node (node (lf 87421711769747) (lf 6641602571436743295004) (lf 7969786166841337839658) (lf 87421711769747)) (node (lf 105015911211163) (lf 112162668904506) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876069) (lf 909820591069544490) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 7010456383720266088468) (lf 3522881) (lf 3522881))) (node (node (lf 123705863954589) (lf 9371972895929856196636) (lf 7969876249829001691198) (lf 123705863954589)) (node (lf 11953940565910645915652) (lf 116561923440716) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129856897103) (lf 7453151213295266594824) (lf 62129856897103) (lf 62129856897103)) (node (lf 3449251) (lf 8191075027137100775446) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 810733703893778460) (lf 7969759134248457289750) (lf 1204359)) (node (lf 11476983971) (lf 1008900880973873196) (lf 1071965570348154950) (lf 11476983971)) (node (lf 15503777987) (lf 125358553464916) (lf 15503777987) (lf 15503777987)) (node (lf 140203773452463) (lf 6272586614173472079880) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112710479126669) (lf 125351036895243) (lf 7453367395972985421850) (lf 112710479126669)) (node (lf 12550758563) (lf 8043645206227906461748) (lf 12550758563) (lf 12550758563)) (node (lf 1974479) (lf 9150621011627589025888) (lf 1974479) (lf 1974479)) (node (lf 2089087) (lf 7969903241739952013320) (lf 2089087) (lf 2089087))) (node (node (lf 3557007381) (lf 15301640203) (lf 7305766427282834440228) (lf 3557007381)) (node (lf 16174817457) (lf 1035940071326974006) (lf 16174817457) (lf 16174817457)) (node (lf 53332690034767) (lf 1103490770423824406) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162407) (lf 765688909446594572) (lf 3162407) (lf 3162407))) (node (node (lf 1279039888305635340) (lf 981870486713974812) (lf 8781559999676346351658) (lf 1279039888305635340)) (node (lf 140200686117039) (lf 9150611983537613340730) (lf 140200686117039) (lf 140200686117039)) (node (lf 127008828350631) (lf 134706147819630) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391829) (lf 828753600833699860) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483134469) (lf 94561624227851) (lf 855766399552307222) (lf 2483134469)) (node (lf 11611185285) (lf 9150503889449974857772) (lf 11611185285) (lf 11611185285)) (node (lf 50032947060803) (lf 8855464092651374805076) (lf 50032947060803) (lf 50032947060803)) (node (lf 974899) (lf 8191075019440519381000) (lf 974899) (lf 974899))) (node (node (lf 647215) (lf 981886982677020730) (lf 7453250305681208459296) (lf 647215)) (node (lf 130304007577741) (lf 8486457135990288580660) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698586323) (lf 1103463281693196296) (lf 14698586323) (lf 14698586323)) (node (lf 3195139) (lf 7305577262904345001996) (lf 3195139) (lf 3195139))) (node (node (lf 954862087519248516) (lf 1080983766665396314) (lf 7453277330577507614758) (lf 954862087519248516)) (node (lf 1387172460461703188) (lf 16107044918) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1144037465621479582) (lf 1103492970118201376) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3211569) (lf 7453340366678639755276) (lf 3211569) (lf 3211569))) (node (node (lf 2080595991) (lf 9150449837458353291292) (lf 7969885249331675054128) (lf 2080595991)) (node (lf 106115691389105) (lf 8855392024062220468288) (lf 106115691389105) (lf 106115691389105)) (node (lf 1621361843598311524) (lf 111058526994506) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3514795) (lf 972878684514615316) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 954862086377865268) (lf 999881587628425238) (lf 188423)) (node (lf 1035923583015338118) (lf 9150566939844758159404) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 182524098199564) (lf 126458870415456) (lf 182524098199564) (lf 182524098199564)) (node (lf 991349) (lf 7969741112153366380552) (lf 991349) (lf 991349))) (node (node (lf 7600842271574581133446) (lf 1080969473014235200) (lf 8781541979780278698016) (lf 7600842271574581133446)) (node (lf 7449468967) (lf 8486511179185817124916) (lf 7449468967) (lf 7449468967)) (node (lf 119311307415701) (lf 1103463281961631756) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326217) (lf 6125012663782550487052) (lf 3326217) (lf 3326217))) (node (node (lf 5972959253) (lf 1080990363466727526) (lf 7969903258232626429990) (lf 5972959253)) (node (lf 11437512784544503480342) (lf 1080990361923141686) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1859683) (lf 134702523793446) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 7010438369321756573716) (lf 3391803) (lf 3391803))) (node (node (lf 8191210140627843104918) (lf 8265123215508996046876) (lf 999907981276201030) (lf 8191210140627843104918)) (node (lf 14161584323) (lf 8855446067257749012544) (lf 14161584323) (lf 14161584323)) (node (lf 1974509) (lf 6493884492663606050824) (lf 1974509) (lf 1974509)) (node (lf 3441009) (lf 6272586621870053474326) (lf 3441009) (lf 3441009)))) (node (node (node (lf 614411) (lf 1116991672963498036) (lf 828753601236353050) (lf 614411)) (node (lf 101166882259080) (lf 864790088797044788) (lf 101166882259080) (lf 101166882259080)) (node (lf 6375989319) (lf 8855446081551400173658) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 972878683709308936) (lf 16712130791) (lf 16712130791))) (node (node (lf 1319057) (lf 981901276328181844) (lf 7969759141945038684196) (lf 1319057)) (node (lf 62126769446957) (lf 1026922976333217846) (lf 62126769446957) (lf 62126769446957)) (node (lf 136354476007636) (lf 1103478675661520916) (lf 136354476007636) (lf 136354476007636)) (node (lf 3490073) (lf 6272631652368769122316) (lf 3490073) (lf 3490073))) (node (node (lf 120407060603027) (lf 8855211860285916020764) (lf 909828291207708714) (lf 120407060603027)) (node (lf 104466155389082) (lf 9371864826031473524794) (lf 104466155389082) (lf 104466155389082)) (node (lf 13134604255219359170596) (lf 1103512761998884906) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3342661) (lf 6051252713483388846100) (lf 3342661) (lf 3342661))) (node (node (lf 123708011454621) (lf 9150666010240467468316) (lf 8781541996272953114686) (lf 123708011454621)) (node (lf 117111747289283) (lf 131955086458956) (lf 117111747289283) (lf 117111747289283)) (node (lf 13503521126143398363182) (lf 5682272789415183171592) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 3187075) (lf 6493992586751244533782) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p37955 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x80a9cfc2a306054e76060878f0dd54e6e08080dea7330f6422252fba5f603029cbc2d725c14e560809390a7271e0c3c7c8010f1d4e4604282e301bd1bb61e28202800b030437486ed0ffe1fbc36a8785000a104a9c7c06905ca037a9c5c1c100f64e2a002c00500e14e362448544a717041c9c4c35725f94e1e147800d02dd4e1607584790d854a46183929125c11bce37980c08d471a8c1cb4a3b81821ba43ff86d500e11b0e02e86c294531ba40604a15945228ec1c78a14a5c74b8c12847e9900e1fa432353838e4e1ecc37d8146a4f7015493d538186da0e429bfd3330e814df61da8306a5f74bec12a47678fae1d9a975c01101824bac35f537b8f661cca9bcc10926ef019c0ed814aa6e7070403d9372a6eb042499f478b8ed61e2a9b9c39102de4dc63b4936f8f661c2a9b6c6eb01814bb61b680c125da05ba9b5d3330dc90a1e1b68286a6d301f414352bf8cbe4afa9b3c389076d4d96060851f03e51d7e403875ea6c71f5c398536181264d7e39987b30dcd4d7604080f3057a4c8a9adc7f50ee14d6634488058d321fcc40388048d9f197c25d84f10d9d4afe33886888f57201c3d5475da57e1d723fac7f70fe91bc637880c08f3f201c3cf53578cca054419f528f86560cfa395c72b251e0c0a9aac213263f4c7c970476d876e1db43ae535383fe0f2a9a8c32b067b199419e534f83aa0ec291bd2370d314d362db9252a6970cb41c78372a69303c497c48119026204492c53478cbe0cac1b9875d10261fc434453458916037a9a1c2f904f94c2698483cea68303bc35e52db818e033496d533f80ce07640a4533d878203dc101533b81824bac39653398ffe1caa99bc0c125f64b8299ac7ef0e454cce3f786d8a663151c0f952fd80be030497e81468e7b1cf4183532f90261d72996c0ff2657156c104532981b60ec2982c72d260a0c12371c8010dc54b7696e8304a4af191c34c92570fcd4c9e36986a8a59b197c96647c3a4821f0a992d2830afd4c8e02880aaa64301f4030821326264c7e144931d8e424c6e400872ca5f74bec391471f83fe0f3a362c06126251af604080490155105638f87270d7a1b1436a878908294c6637680c08d87030437486ed0d7a1b0c36a8785082b105403853178fde1e1298ac7270f661e22989c21304a14c460ec930f80ce053a986c3d908354c2e06f802502954c260e783b0a60f024c18186e3260b200439f5303810e4c0624280dea5ff1fbc37b52fd8dee4bee3f786ec8e8b1b143a24415800a105297cc08103524b6a97bc7d70e114bd617883b0a5cf4b9c38f52f38ffe1c7a978c8010e094bbe24785448f031ffc3c052ed8e0a4bae40086ea875b0f0c1d6418d81060632974c10902911be637c87d70e494b9e3ff86d4a5cb1b1439352e38e4e030436286f08323020c0c852e18426093a0c8c11103214b7e18192dd81821cf43ff86e8a5b7013c05552d981920ec296bc4df02751f8631486cd8d9a1f8296ad2430d0d4b4e36986a6a5a309146065247810606421d5c671248d0ea61d580d907514ae630686b48eb719ac20184e08da31b443ad504da5721d72111c221044619722a5d2c70a954036827900d0b2a4132349c66706ce1a4a348c66709f61a42367c4d30f461a2c36787faa59f07a42a652cd8da64962965c1690339496633886a88d931b244029258a5931fcc3a5c8070e951b2e3fa86cb0ee20eda369c8110da6200e4018698a58f4abc3dc52c58cce1a4a3b6c6d30ed94b0e33c86a8a58307c41dc52bf8da61db41dc52bd8eda1d5640987548f431e84365880990121a623a6c74d07721b2c3b852bb90224ae64098748a56f0cfc940c69925021d3295ac1ed25670ee4958c76f255f1b244028698a55b197c34552ab82b20d72954c66706ce1a523f5c7eb0c8d1c3e38792a78fee1e82952c67d0d691ea607f83ce8dff059436786fe8f3b1e7440987a8a547199c34852a18d961d641ae529f8fee1d3294ec3230622037a94dc64b0d394a6617682a0a52f194432584f90d211f6e40888130fb54a562a5925f8fea1fdc3dd4c138cf20e2c1ad421b843608641c04c11873a0df2607c3e324bd3036336836106992dee5bd8c0d0b6a16ec60a4c0d982e16dc6094b7b9822303c2dc8c0c96f32de45be85bb16f54a4e18292918e3e4a3e3ff873ca51b032c06d8204a5171e1c944c7d70df14a1e197834ca50b19842c192838d321f1c940c7f7101149fe10d821d0cb949f633e853aa4f70d2c09a527980d61a4433f8422a4ef03dc93ac1cd040549ce24b80dea4e3043c264526f891249b60e8853c8a9f14842a7526b81ee49a60e682048417042409b42078416031c103469789fa1a5a933c6670d2d4996333867d0d29498e1748620a4bf021c24684568a7f021c1ee925e8a7714fc06d853aa4c307442ac84890a81497e232848508ad497634c83b7100a201c3b7523790121b2c3a688050d921fcc91b525b8cea13cc34552598cbe1a6292bc8131005495610f82a0a4a7197c344857f0fe61f1640387c4a4a30ab4927c6990e721f8c405524d8c9a492e2f8869ca493127425880dea48f1a24922c6a724871fc4920c813102148fe08c818aa47b31842768c22a477197c33a868aa47313042618030a46f1a2c31f833ca46b0bfc3165233865a0e1c1b85231843e0bac12f522f85fe0ab2343c65f0d0d) (ReplayFast.packedGroup 6 0x1ccc40087b30dd61cfc38580c102de064c0cb90b701ee0c0c1d9820303a245868b0847f22b710b48ad468b85a61a2c93792e1a10e40740e0835722fe041c030938300c209c49d990fca4df0b4c9378fe506ae084c03e806125c21c8c3f7872f05120a9483d8271212149be109807d00c20b4c1b6828f0e5e1fbc39193a9042601841699055085a09443c2c597208d1a2e89d9081201e017c34580b724de1cbc3f78785086610b48ac915b07a6104a937d00f020e0db403e80ef05a60a3c145932304220bf40c990f326e609c49e9519f8ab249ba345d00f020e070489d836d00fa0b4c345819302de1c243eb8731051e08443b4d0f30e4f09c48a3468b809203bc04082d30d7a02b499182a30e5a200439f830307660ed485b84a3040d0e56393839522a646d484c918b1d1240e4168807b042603ac0ab815b02a6435c9008fc701e206a497c82a305121cb4400873f06060ecc98e45f980f6467a1cac727072a44fc89d8e5d2102403c03e836d0382041c2fc817502de1a2c3b453318d3e14ea345c19300fa0b4c078932326621a2c8b053318e5a20043b186eb27b14c8e03e8081051e0a2c10882a3264643ca2fcc36d00fa0b4c2fc476982ae42da345c15b169e457a292d2fd028e149437d8769072d17e638487d70e620a2c0ab8153054642dc9a48fa0872b1c9c040806105ba0e549e983571fca408c709901d00f60704075836d04260a3c397872d0e661fbc40087b30db21c7439186eb0e2e1cfc3b1870b04a203042c784770d1614049aa905327aa3fcc1da937d07260c0c31185f90d3e0a8c1529057200a188402880c901b202ac2a0819326614f560e080f103a24f541d9820327bb01ec0c981a902de04147b153d583a203ac16e839306061a7c15185412692155c7b1937182c241429aac0eb018211fc8238425208600ec038468b80f605d40b98103000204140c98f63009e04d419d834b200a0a94118439585ba01841ca8e29210e3f9403e821302ae4b84838872302a61fbc7bd872f26920a8c144439585ba018403d9371010245d480e8e6d02ae03ac85f80f122fe056c0a991991f5a06a40279349015a17c45a7868b072a4c762ad8206969f07442ab82048d171a2c9f493d48e4f4d543938501169e4c7489f913b1cba42048078f1105a601f41b680eb038200d4153828b0e5a1ccc40087b30dd61d8c37380930326065c85b93d922c24f741d98559040d4f7616983930d3e49829ecc0eb00ba0b4c060852507260ecc0ad82072703156c8af531d86ae4f847f24b4fa6aa4c749aa872700f607045a7913f227639748078f1105a60db402e8107054e0a2c37bc6f70e5d2d3e0e0807b00c20b745a78e7322ea408c793836d0426041c0718035051e1cbc39687ef10021b0439186eb0022095c06083d10822163c23b91bd084701ac2114b4f85ba018403d8b4f26e30db4109936f851e1cbc3f7872325c12d3e16e81c100f6140480e8e6d02ae03ac85f815b23322d3c075815b2332466c16e938b08fe10ac8c9439585ba070403d850107660e548cd8b4f83a2155c5a7853c8ecb4bfc3b24395820e0b7403081c126de0e543b286f78fde1bdc0a3536f85ba14949c55355a2a646d484c918b1d123cfc03082d100f6084c0758035054e4f7c1444727a7ca1c9c98ed081211a3bac843806105ba01e415393548e4f4f949b7807b03824f8c0e0807b05ba1c9c8ba902306da084c083919f82ea2bde9b1828e8e4f0b7403081c100f61c9c1d98af701d64f6c98e8f1b02ae00d485f815b02a646643458b4f233e1a7c1ca93dd0ec9467e2ab8d7783a2150a5a7c06108ee124c24b92fb232616648cf46a1a51a150a345c37f1aee466c28b8afb06c20d9c5428b4d251e1d4c3bc87fd0d422d3c35b866f0d151a86350868a95ef070403d8e6d1c260db49c0810726e205d2393c2dd038201ec9ec872715ee4f6c98e810702ae42fc0ad81d12332155c10382090326032c0b885430e0a1a7c400876307292bde736836d06fe2bda393c3b5263a041c3938e6d217e07440ad91990aae4fae07f82088e4f0b7403081c100f60db4393531d85ba018403d901d1dae0db497082a7263a0a2a9ecd3d527b22c349f38b4b05fe28742f293e98bb6194435b53e78c0e1ae29f2d3e521020d5c7f253e580f607049f093e3a27e44ec8078f1105a60db408382a702ea0a2c9b1d3630e114f8603d806105ba0d5c8118e13203a3b5c075836d042600d414793df8e5e4f763f786d900e14dbe84891cf27a64dbc8a347698f661da29edc2dd00c207049c093db25c14dbe16e8061038201ec8bf902d06da041c393d2e102ea4dbc39353db8e461fbc3b253d98a364f5e32986b6a7ab145c5868b4f07120dfc57d53d3a28e4f461ab902c8f2b1dac3ca47038ffe1c0a9e7c07901ce0aac01f8092a79b1fbc400871d0e461cfc1198251279716d418253c9805a103a9e3c08303ae4ed29e2c10b00614f0e0e68148a783073406f53bf805e103a99dd33b051d4ef615580e725bd4eee5a48b4b0b6a2d1a9dcc06104a11bbe37780c0a76f040424380dea76b04044d6c48901bd265e4cb838b13594ece107824ea7630c3406f430f861e037a9d7c0dd07614eb617383b0a75703d40d953a986ae4b829d3c07d25f94e963c086d48fcb1f943bc877707794e8e9788782a523017494853a18326)) (q (ReplayFast.packedGroup 6 0x1f5c3d347198fae1c6235fc8010d7d1dee400877a8e37200438d4699901e1a623f6c80d0d311f9e40586988c8f1fb432346c78fce191a008c6c700211b0636080108d7f1afc008523186da070416c8390a40701849cb51b5836e4dca8b2c665251d456e0e7933c8e6719fc348472d810a4a6222bc08708ad02ce04080b2815f020405745898cd216221a8c66d06a10d4e336835284bf01a412f42a1810a0a82395c08524a9138e33584e2815b020405640ab810202aa058c0810161052e033814a8b0f19a42c3458d8cd216322c5c6690b1513a633584e889cb19ac27244e18cd61382273c66b09cd0d3e336834e86ab19b41aa434d8cda0d3234ac6670d291c5e041923e8317020c0c54189810606220c7c083031d1bae33f92a28d7b19b4943441180d248c21cac049051706a435e425185ea4d12060c06508ee037c17a91650902456a000c3950002454c0a790d701823a240ae87391f8d05363958288818346d40a790d701da42640db918b042601ec1688061261e076c90180c10dd62004396828925f2473a060c0c108fe49ba000c395000209440a6908d227e45d4793807b03820b741b68213051e1ccc3d9870b08221a2c9c1414d85a6053c0a690811dd6421c8388079054e084c38b414d851605349898e6c829b0b4c033821326aa0532145c07b05a644ec72e90b71e220db40758197006a0a9c1455387839a4ba603392e884a30e54128908d227e45d403d81c106da0b74109828f0e661ecc3858149270743049b987391f694dce03d8105032a05ba0a4c067039a052400b810323350946000839504a239b40a79313a17e057439c8fac8e7f15cc018473982121c8e033814c85ef186c17b46e985621d3c36cc7e30e71094600083950dd2019c9c182511c5241c40ae93731ef5094603386d926e6094236cc2d300fa084c1b6828f0e5e1fbc36c8061020a1c240ca8e3b01d600dc038425185a601f4109836d051e1cb440087630e7e1bac39787ef0e46070403080671bee3e3407583b501824c4c9be839308ee163c31185f70d3e3f5431080c901b209440a4538380ce397485b815d1f424dce084814ca6df11c434e53658d3a17b41b0824aa33703c40408709032602b405585f10e2b1a7432585da8dd3053c1ca46bd81e20204056924b01550946081801706da01f41698081051e1c243968193100202ac39f939e800300048468251227d1a2e03393c2882301ec081810902de06647da4251a2ea0b7403d821306da0a3c39787ef0e46018498991c50b2e10b48de4001872a0b4c3458001210e07040a790bf076a09448bf8f1b210e01ec0308067082204240a481db04e2466c87e86bd2779104678d8fad007a42fc843819701da01ec98382ab04e243f2128d0bf076a421c0e082d322fe42fc076908700f60184033827121fa46741078251021205240ed919b0822064c35e80c125c61ba42cb87ff23261c5421781f30a92466235ec47f085a464a208c04901de020435e80ad0be20b12128c27121fa083c8ce80ef217e03b4843807b1f5a04140218251054606b435e425180c20c0c96f87410fde1b0438e8723002208cc12884110af6464c214918e8a3f018439793cd0e590006169807d0426053c28f80011dd641c4153871785121cb4400873f225d000610982d30e2e3cc486680e7054e065c0005361854e3cc29aac10302121c24991d323032e065476053239dee06647c6471784261c5c15382a5263f09c4782471785a601f41b6828f0e5a200439f872f0fde1c748978ef701ce00040cc871700963e32000c07d06da0a3c39987b30dce1c240008092a25f0b4c991471783263bdc0cc8f8d021204d419d834b216200fc118451f8a3e4244109807d05a609c483d82a5263e0a2228fc21300fa018416981c106da0a3c396873310021ecc37587170e164d543848173020644bc1698067219a03b41da81f3029203040ed851f23cd44be39688010e2e1bac109807d00c20b4c033931f02920a9413881db216244bc07683b526c94d56077821303261af4151931ea64703b41da8302a63f1cb4400873f0e5e1fbc391806105a6094498f80ed25c14c7e1698303076a4b868728597085a436a57bc2890e5a1ccc40087b30e7e1b9c181809307664e823bec2a7054a3c120a7c067039a053a384c07d03820db457b816e8d170b4c89d908103820db434590b7076a03b41b682d30e12451a382c07d0e321c5c3eb88010e621c149c3470980fa09c48798211054a1cac147468b80fa019c0e681490056009400b8103022604247d0868b1e22039c153803d03320a2e9b0828a8d1703dc6b3868b0d7a492c056468b81ee01f46b3819302de1c1c38487ef0fae1df4398828f0516003c0018211054643cc057827108b20d3c1258577080a0fd48ac4395872a1a2c8a991b525c2462a97cc2a504e24482970d1cf05a209c48909205054a4c842cb926f885a47e2345c68b211a44fc8ba90230def01ec0e0836d020e018416e821306ae1bdc147468b85a61a2c93792e105a601f410992f91fca3b5c1b6828f0e5e1cb43f788010e3a1c8c39f902d054e039c109806104e2401401f9313060a08cc2da9054a5f30d5c109807d00c20b4c97c8eeb054e4c7a97cc357042601f403082d306da4dba937c2d3227642048078f1100fa07041b6805f020e039c153828b0e5a) (q (ReplayFast.packedGroup 6 0xa2415283950979191e9cb83a6872b09c41ca436f86de12f66fb81512622384a1b7c38504e20dbc1cacf9b02a24c44802436f859e1cbc99a86c50426093c33d873125ee1c7407681b700c201f4152872703ce0e540828151236a010c0b8836f0a3e08cc360835d1b7e158425e8646a6c706b40554715a5020cf21ebc5db0ace15d4125414d8182084c03e8001070a1c54075814d27aa03fc1eb536184264ce49aac28f25cf0dac1d343d7829a1c54060800107ae073c1098af71e62073c1e0937504123b5c0ad855b1e990f5e06082130e2a00040e78af7029a0f5c7984af781d60b3c03e82a7006a2bda1ebc1cf078206c4101414d81ea0f5c00080c10e2a4b9c7c693751fe606fc0ad90e1029a0774871804f1a7e03ac9d4821300c20b3c03e82a305124c6c9b6847f1b2b10ac86d414da6ea3fcc0278d3f010203ac6ca8193029a4cf615193a8829b041c0df821300c20b3c03e87d305120534982873126360ecc97b936d02de4e641b580d5074d36560278d3f01d6084c16780ab1b2a0a8c858828900724e2a973c15326223fca7a2c16f26c60a3a6cad2e326a90f5e38a80eb0182084c03e8001039e03c47a2939f01e2073c0758213070a3ef4082815302c240b46ca8d9723ca0f5c88b932b039e0144078807d0766053434e82a3015e17b49be814aa4ff49fc1254f4f80e24b9c9014f4581e2073c1e08209040606a469ed30f1a7a054c0b0855b20a134f67b1815b0ab63f3a669c69d0fd319b433383688efb1b1c3a447158182084c03e8001070a1c543be8d3d1dee0a9c073933c8efb1fa40738de508663d147988213059e09c43be8f050512011c397871d046615ec7a747e9842601f41c287e91bca334c9e647e98fd210b49b092e1a7b21f4a3f4c2712786456a38ac0c125c20304000871519aa0a2c6fb8e7d01e2073c1e082090ab63a7c0aa87e8a72f0bd4359471581e20004024939704e21c543e9842d27b1488e911859724214f668f4859723b54e5e13b80f1039e0f04104804927b11e163c290548fd34c3c70945638d3a4dbc16080ae87af084c03082cf00fa0a9439380430fa60a2428f872f0e3a4cd436082330462093c2b183290cf60ee43b787c50fd20f5c2be4715854602bc2388714a5c338ec9cb82a525c21f4a9f0c48708454f7e6cb869ca7b34e8425180aea7ab34f477b93cd854e4cf29e1c1931fa54ef62b092529fa7084c3be82cf05121f4c7e991591e9e147c02384331e894ede17a93b3892a037a9d4d385015d4e862f282c4a73f4d240d482a3029a0ecc1015305859e4c14144539988ee17dc06f82f521cd4e5e858827121994e2e28f90e4a70b178c34e53838d620bd41d75381a50616029bec02b02260d3c1255373880a17b4898d29b0b0d449e690936e9fa744c42cb842d224d0e567e98597085a3f2a060c395216e00040608e5d02ba3e849ba8157201d191e3688646a6bf03d423780aea6ab013c07a80aaa68f0d6c3b4d2af0ead03061ca90b701da0b3c00080c11e220a9c0cb91590ed14c1e15382cf00fa204c001814ca2c317941635159807e08446b2c09326be0a22060d0b701da06dc8ac8fa10182451a393c07d054a08440a640c181de0204167807d04e24dd4879900f054a084402f828926364db406081dd22c10e5600083951e22073c1c28d6521e64d1c7d08727260e39729a3d147070a3c446b290f3039e0f049ba8271201e397407f820902b64e026b2c0e7054e07846b2807d04224cf6959814ca6431ddc1dc531387c20f7c32e530d8bc602ba1cac3951cba00046b3930d05163e82986c1cf260f054c987900ea5f70d6c97cc7550e910e566b383951f4245668ac9146a5c70b0434e51638e3a1cba8acc2cf04e243cc8b182a50422010c144872f0e3a08cc2bd843322b14a660cc9254a523039c01f82ab10254a3e22e92878f361fb293cc24f0e4b1c949448146a4df042493d428b809e0a2a3b1c28f26361d8a92ac1050e1148fe12a8a29a62a106a292c1c90a490536167814c902701e4983480f80f24ef2406c06125c5202e03092fa900f19d49a3480180fe4e123ffc2d12521105603184148e130b64384428780fa0a1a3fbc2d326f91fbe03f93988fd70b749c547e388f64c323ecc66724f11f5e03593b68fa70b5c99046978cce1a5a038c05d00e11606330858082df01ec0b7424f80c2093a04bc079012d0a3603e828c851301f4144417180f605c20bac07b02e9105e0318416812701e4049444380fe110a209c0630825106e031841a8833018c20c417380f605ca129c06104a5095e030825684ab018412a414780be051a220c07f0881025603c8094813301e404c43418cca0d0219fc665067d0d0e332834289af198c26b44d58cc61352269c66309a50a3e03e828e888b01fc22246898cbe1a22346c65f0d19134633184d08b0719842c1457d8cc215f22bfc6610afd1f3e3fb87ea8eb31fdc3ac47c78fee1f1a3cbc8070f2d1cd640387348d831fbc36047bf8fde1f3a38ec7ef0e391e363ff8a288ef31ffc3c647778ef21dda3b0c7790ec11d4e3bc87528e771de439d47138ef21c4a380c7790e011ef63df87bc8f471efc3d1479b8f7e1e6a388c7bf0e211e663f187988f931f8c3e446c790261b1a3b5c76b0fa51ed63b587b48eff1dac3bf47b38f661f623e8c7b30fa11ec63eb87b08f4f) (ReplayFast.packedGroup 6 0xf148a9c1cd265543ce879914688db11b434e50f38002026472e94111f4203f41e294131e22505c0c990f322a6073c9ba9415041143ce16c86e521e5505e1e280fd040e1bb4a0ac55b201e056c8af54139ace4232a08c153029e403a976c07d05b24bb299dc07d05b20db499d540fa6360a3a846d08d269150369c38ed6a817013c69f940899a70f14669539783264e5a0a4c21302915026986869ca80f15ec11953dfa7be4c3615f930ca80b0394798531584260db4147872f266a4e1c98a540384e6335434e5401a39e084c7cd53ff84e64ff674492551bed4fee6fb81951c75184630886b28517194496242538516094a9fcc27322fd0d069408340a7ef073c1d353f580ce076406f53f38ab208229f4c14f1fc93e6e9f48f308ddb07343764f059e0a4a647cd53f18bc6176a9f7d2bd076d4fb61098f31270e4fa694c8fbca7cb18643594f459c2639f49ba93d51bee0dac0828f44a7c7065c372826d1c9d4f560ec82e7279b0efc1d353cb8bbe4f0e30385d8a78306dc0df8ff2a76f0f0c17381cf074e1a2c9d4c11307014d5616b821300fa0184378937b26a94e7e0e191e6a73306fc0839397a5ce3d129c5d31f1c514d861e29090a63f09cc848531584e649ce9e99202a463473c1098709020a3ef28ebc2d704e6445c8f491d70af6011c119522386264d02910c0672781471e0e081b721ad471606c8202a35318c4192519d8ac21602319c6330d39463e1d983c524624e1c9e9516383ba0e9a8adc36d05b21c0c99c915b001a0a3a879c26d21e5456e1b681c102dd45661e1913f839e080a04cc099228d449e1cd80dea2170b9c0ee93b4a18307746a9423384220a248b18232a11b0afc34e5023826e04fc086834c9fa71884793c56d0bb53a8e1e984128c13182406f409984e6000604c800123513a5623f880c84a30764033825080030264000917e86df125c1b74d798926108a6a9c2f524e5147e2b385da85174c5420c414d8ada16ba060c5df0bb5000604c90910182084c1688001054e02640a681972046147c0208e7d0866475a000c09921220264798814d013200041458e7d02ba055c6a98fbc8bef17dc6a94d65a44a120c9104d53a6ea40b22fbc159086e47921b7c6b11b7d0a2e1b78099051603021b7c0ef013217da145c0ef1d450266000828b013244fc8ba836f2182354c6bc8e729aa73c9c89f82d7211a43040cb80e50dca09c488546e5855245621b7d1751e4e073c1e0836f1ce6038c01a91c505ae01c436a92f326c21b1406780d50192471a28fc03501c635921b7d1751e4e09c488582a9085a47143e9859723790266145800101820b441b78099210e3bac10986e51ef64dd47f2851f02ae38a228fc0ed210e084c1688eeb054e0a24138907b007e147c85446e581da066c01e8af681330264372815d02ae3eb49ba901c8dcf0cac1b846e585a2084c372803520451b960ae8ec126ea055c76b409981da026478d8e6d032e09c4372803f21f91b961688271233a43f410782ab01261b94373871d266a1d1411993cb277102668ad8d530132449a6a9d15b02b202646f28e9f008210c474a40999fa6065c02080ed054e084c168828926f61b9c04c915908ba1e643f382711aa5456e10982d120463794168821320463f4e98f80ed04561c9c0f38fd2a24f3794709803d26ea37da811c0ed032e2bde1538d6486df0304168828b00020dbc8438eeb20e2084c15380e7039e408c71480ff15ed408e138915b20f6064c8ac436f81820a2c000814d1e3642fc0e7836f1cda408c840c3c1039e056c9969198a0474c3c80e436f81ce0b44138915b21fa064c10782ab007e024c37286e70e3a4cd43a2823327720c142da919c81834204060913a851700048c7836f1ce60a2c6bc90c09f6b0cf43a5876f076d35e60ae81571f6a4dd4811428b9b1234a4145902302a63ed21b7d18f00020dbc6bc8e6d224e3eb49ba901d0516055c85f51b58a321512893d12702ba42fa893cd2902a64072694c1cf261d0dbe8c780011a520dbc714815d1ef64dd40ab8fe486df34a4076922300020dbc8da937502ae41549ba804f01ea4e2c1519127015d4e2e10982cf05121f4c39785972666411c03884250076410a949d32f100516162c2869ca377199c34e51b582ba055c9888f629a53463c000814d1a5238a483881cf05163dec98781531fc9463e8c7913f22ea0b5c02480ef086609c421691bb238a442c8de857b008e165c1e987d30d8a0a8c39080af0ef611641fa518fa36a44ec168918ea3270b442ca862525264ee28c7c43304e210b48c7919d21fa464c107859707a64ee49b1c7290f16105a8dad223236a09c421690a920f64284152933d8b2e1f4a911c0c12101471e2ca8597238e4edc8de51b580da0dba751c04900ca0204216827725c20a8c05580af08e20f5c2ed85730d8136fe17a86208f0b00ac12546c1824e08dc01845f7818205340f08563809210b497082a326c50dbe07a836e897b064c09a436f800203040a6836f26ea12f47098cd5009e03b40db821300c20b3c03e81591d3e158c378937b0d81158e02785f71c9e33542b145f788ee084c15287d3260a163c31185f71d460bd431086b11d4211fc2158e968d834cf414444bda6ea09c42168437097a1f4c152900502b244b225ed22302b21e121cac1dd0a790dbe10982cf06de)))) (q (q (ReplayFast.packedGroup 6 0x9cc709473184e637da292c0e1042614922b1d1e51f7a05548164525878a080c214c19327fd0e5e2b18429072e41c40ae8f7b02ae1ce47f243978852158c04c80010ec60e5c292937505ae084c03e93c11b2a058c0ab905120a641543988fd51019365616b821300fa3fcc0ad90e108563a52292d37903ba0b9c9e0852502c6055c828902d077e4d5478286b120ae12047e8452583ba3fcc76b815b21c2155424481dd0a861ac487384811b290e5e00080990ac610a43b183970a4a1ce40ef4d3d807201c2292d2e9238e084c0308d3d267614940b18157200b4144829873188fe3f42292c36d05ae084c030807d1fe6149487143978852471c00080990ac61d8c39881db1a7a40141cb5043829a1882802c15703b6058c828821305ae0db4147872f266a41543628fd58b2e3f4621590468e7f15d439f4731a5d212248e382d7042634f41b6828f0e624bdc3b3839702c6055c82885551e0a1a7c1c981e702e6140429e4f058aaa17e62448542872f084c16b836d051e1cc43b38ff3020e056c1ab85f921c20e5c280855526613b5e17390cd077e4d522cdc02d021a043c211859b0b42197269ed0d702ae40e23b1c6e526221b9416b821300c21d8c1b6828f0e5e4ccc69e81db1dae00dc0384ed7842601847c6919b02c610ac7e74d3da38e1d8c99d847706da040437280671dae05740b0929921c23bdc69e808121c6037c24182e921cd3b5e8e38763267611dc1b686e51f1a058c7e78d3d0856466a69ec55526ee14f408185010bf11d8e7e3815d21ad1b963728ff302ba3d8a372c15302ae3e32214c56301320b5c00084290ec63dec9b086e5039e07340e890991fca429c0ad8d3d214a11fc21590a08dcb1b948484d3d85ae018403e81c506ae4cda372c0fd0406064c0d4826d1dd61b9483d476382a64fa2214c00101fa158c04c82d7042634f43b18429039e08242ad8ed71faa3f4276bc0fd039e080c0d4819326ea3b5c0ad826d215110a600080990ac634f43b18f05200a06d40e681d1239e0b5c109806100fa0db49e991e7085240b2802c0fd0426080c10481930ab6427c7e8d38720593c1607e82d71fa203640da81cd03a2401481c815b2402156c103819303523c12802c2d70426018499d86f720a64154241847f20ae411c3188325084a0a8c1369043200a00eca034fd181fa0b5c10982030412064c0d4855b1fa2427e083815b22b11d8e16b821307861d8a7eac0fd0786073c101819305ce4e627e8d3871daf3b5c372826d20091d8e1e28763239d3e6e1e28f45a69206a402782bf057a408c6b3c66b0d3934f607e8d3d21e607346b382e70786080c10483af224206c26b3cd3d21e6073484f80fd05ae084c03091cf06da070499d828f08ee1cc497b83911faa3d147cd439184260e447cd4d3d81fa0f146b381cf1a7a082274fce9f02a64dc274fcf6302b63f3a6b3c3c501fa0b5c10980611d3e080c8c78193010209b46b34e9f842606d40e681d11d3e04140a9816120724144384855b0326081a74fc2d70426018403e8fc71ec63a7c7e84429820e10a28c7cfd501fa080c10487d70326156c2ac918f23373f1c7e88fcb038211fc99d4fd581fa036417482030412064c2ad85591faa463e082816122b31c249004fd59f8e3f547e881c109064cea890d0f305ce02049fa84770a664e7c1739354a1e7427c816439184260b5c1b6828f0e621d9c0e083b307224f447de81cd0296041400b919aa13f054c7de4f0584da3c127a2c0810406037c03393dc8ddb041c0a987091f8d158e04c82d70426000437685631c5238ec2fb8e7d1c520b5c7a2909f02023354a04509fa7c637927a2c04f00aa379484f8e4e8bef38ec0db8df727f605447a293fc8ac70264000931f0ac609cc21685f7201d439677b90b121ca436c154933c8bef09cc2fb4e95a1ca436c871859703863a52807c2d704264f648e786c506da503c390456384de0b5c139900f01f2158a85bcfbd219a057c8f250a99e9a1b9489645f78bee433284fc1970dc9403e99190b68ddb026416b8213000203f437682331c5243cc8079120a11b0b9c192500f85ae084c030807d036a073c0e681d11d12384c7508e9f86da14960838357085314942fc4233813200041378273086610b421481a91d3e08cc84691d720f60aa47754e9f81fa0b9c1e181cf041212bc19282a325c110a613782d7201e10a4775907b213e42a401f82a9280d1bb607e82d7042645647148df70dda064c9fe83c3039e08242ad85591d3e3a840aa81c31e891bb673e80fd078a1bb41038e130ab6457e0aa8e9ea2b34c7c07e9159032609cc91882e70786073c10481b100ca0204924515981fa09cc8ac8203040e073ca008049094602b28acc3c324465002890c203032606a46f286e51c9e09b473e50f387863a243b1c36d0ec6463a85bcf310dca445a846c2d7262910a6139826f01fa403c2149159046510a616b821306da423414783b30e5e49dc99a927284670b5c79f9121240a00fc15482330fa615ec2cb91f5085247e2846d3ed27a64f6a807c273009609bc811866b21193e861398e289acf359c782cf3f0dca44826b3c7091e0a04143728ec08133026472e8d67216e05740ab8fa10e72403a788c3e707ca19726b3c0991cba359c00090f301c63c448af908d1f41457e07e815302c2451c807915f2823) (ReplayFast.packedGroup 6 0x3d5475581971ead508e7ac836d1ea9508625d84ef0246507e2699405867e1e963a987a4a0ef020404181ae9dbb020404280831dba41d41539076a0cb12fc28c4f6f9ede0d5c7aa8fdd03363b2a7b7c081010641947b7819b1dbd349e3f386cd0c4d0dd6042808306ea349c949506781020214a024f718bd60b1a3f0c7e10fcd23963f387c90af922ce040808501063b84833819b1ee1221e47288b30712221a472c387071e2392a0ec943071e225aa0dc0350e3b11e438e53c3810e02149e1540586260b1a950c23d05913dde04080831eee3bcea028f8703323bca836d2a1102d3dde7bb906ca80f1d4ca03506b8102020c8358ee503363dd2a0cc26f079d505e336869ca82b0cac95b5413911e13b444d54118a3a0e3c966540f870e4acaa06c025019a052aa05c4bb22bd50263d084d09def197c77b54078ffa1a227bbcf7703363b9aa02c195032e3aea45fc521117d500e02980aea80319949574225844a089c32e53ff8a86031c25b539388f20f6420d939308894ff608084b6a7f711f41ec85990835375e07380ed1bad4fe61f28422a7db013c15bc0f3056e02ba9f4c6770d4d4f8e07e93df839e037a9eec5150a7d4f6607e93d583a2037a15ac2e3056a4f4e10c82a0a7a3073c17383c3074d00f679b803d1f85204640887f0a78348ac8b48599242d4ede2088278a7534d2406f808307014e7e32f9399900a48ea9cbc2ff24b94e2e36687f8a6f33f8c91d53779d86056c755435f8bba178c22b435986b218fc1af5369854a4da2220c50308814dc602a813aa6c3169412f535d837e041c0b75355a6d6024a9a4c08505da037a99ecc0f2677178c2eb533788e202bc2f584b6a663045c923532b8d7e1b5a98fc05900614c5610882a926d14c1618c85f101420b1a144c2cf04220a9414452ff8902164c20d52e183a604440a5529983aa0ddc17683a6a5170ddc39642bf857e4a1e07980aea4f34a7c3b85277871e48ec92186a8a4e702a40d9525fa2160f3a92ad2410d4948c62b0857e903315343de8818a447134c9538816a3eb0c4c1e751d786ce499a8e7c23d069904fe0858188827304fc00b8138a38f0bb41d7519b897e13828c7c5df0d39462e07a84b6a2ff198c8afc7a109a545663d084d6a2a719943f3513b8fce1b34316512181ea02ba879d2a30ca21622873c32921cb1d4c19e50e3897e138a230d28708c1435e36487f3205943361978380a17f1e7c3e2857d0c82134285bc4bf09cd42c603c807d1f8d42a618f8634a14f101c27450a5848a0d52850c4f12559427e194838b06b9426e14c8380a13316ec344503da07a134a848c5670ba9421e327869ca10307fc1e4507b870a0df2838c44d0a25415e0c08514a0ab154c92f92aca07b1e8c3fd92aca0731eb495384d2a05b19c4956501d863e0f3a807c7b90f761e7c7f9c7f509a618f49564fe783e2154a2b4c56b0ad200c27f2d28708bd3f8e9ad83b89fab07f40fb80de9fa304c41a94fc785fe0aba7d6c24506993e8620384e09ef70e141dc470da65e1c3279fc2990bad3cc638986989e0b1994401832b265e0dd277bc8050d0d3bae14c837a9daf197c74fc66f1d2b20149564e7d86260f1a71dc6af06f937de3fa92ac8a1712ec2854d9585da0ddc9a74d2980c21e2498b92e5263200249dc478d80fe11f43c64cd3810203c406f476380a602b2397c763037e1cba3b1c7631fc6071c84d4763838a07040e48fe68e5f070c0e0903c8e3b0f6438bc41b0e134e9403846ed83a203fc4d646e580be1f8c94581468bef00ec2b1c0eb00e1147e2b685d48853039c22d8041012d0e5e02480ac872317c423a428f8a1e1c5a119c10b0396068c0c441498bc2147a04cc189031a0464289406f854a08449824001800201bc89d93f91cda026485f815d02ae3eb439c901c813345fc04c8149270e40720a4d3f91cda421c0df810704660524840918a82930b740a44233841e09b487e414986ae49e204cd3f91cda3eb40a98161203a466407e941080df000404c839701c208cc074806f01c6052477b90cd05ae084ca0590710dca3e3414790d7267e4ea49ea428f820a0db4384828f0326047c397935d0e3a42c411882a30156005c3914149829242440a483911e8a3cc21c8c14921e63cc40e68563239e10a41c8932a8ac702040e6806705ce0f0c12893f52216082425083af064a1acc15f85258c921a72214cfbd02c247920a4c3c502923bac2148f7b02a605847f29153214905261e28213029210a4a06810702b63d342ad8209040e073c0c987091e7d10a69a482bf19a505261098429039a08242ad81491d8205847a6414985ae34a40a48fc702c24802214ce9f0ab6082410381cf03261bb47b19255207108ce000938b04660e5c04c80010852149473e839701320004137842d0ac650148724563872e038402593df0001149607082731c7603946f2804f261a500a214c2d7042617dc1398437216d08ce2928429046639f2292c429212210a404c80010a4a158c9db8e7d085a403a398c1cf0411149621b8e7c885300047d08429270e00041cb809908520734988852488530e5c05a80e101320b5c1098001078a10a41198e13020e1cc417381cf272e080a398c1071b2910a61e287630e62156c1048207039e10a2398c27322be1cc26cac2d704263a241b68357051e1cbc97f81468ec7)) (q (ReplayFast.packedGroup 6 0x15b492b867b12c923fe34092b891ef021c04184b9097614644a0489b80021804429889501a2030c25b88f9121a033c0668087010200a400a808502923cb42ef8957081e0ec44ba85d907e20e3c31891871e760a9c8d9486b85563c52300c38d0c0221ac44d891b11fa13bc331808101063dcc1ba489b81a2033404080850106509c0d788470a7a3cd484a918306da0a9c8e983c3235921ae4178601071a21ac06880cd0106244c29e889a8c030e34300838d258a19f4489891b0a4224da479c0870106145a477c67d258923b6067802704be239e33f92c4913705a484a486b871a180696280d1019a021c04186530cfa150c28d4375a58e1532000c895108e1804a06838d113621ac196865f0102020c00081690d320dd47728fe10ec20a9c1548373211641e41ab826120fd00060009427122521ae33a865f010e021495787f30d1221ac0a4883290d7197c40192410cea16ec2db896090cb16ec9ac4001908e18041c6889b105e197c0438085000205244a286990ea63dfc435866d10ca4e1447748659206021c0428149128a0204014801508b2024476d4001908e18041c6889b105e021c04080830002128c47380911dca05a447f8ef10a2e50444874001908e18041c6889b105e19d432f8087010a052425180010bbe4abc3f9886511ee426447948658cbe1a643898015010e0e3406780cd0102009404180911dca05a44768ef10a320ec432d83c903c2068409b834f10c923b6048865f0fda1e6c0438085029224ec1f8846280030cb433a865f010e020404280830bb2176c2f986570abe1464476800101223b94303880302d250744a192410d4d3cb62ef93c280030cb433a865f019e021c0408085004e020c0a485db0abe15b412f800111da024440492571dca1f1c28288ff127e24ec2dd8edf87e215f2476c8e724ae12ec4764edb881e0fc4796489b887e226c76d843f120613c49cf889a9db719d421f808701020214041866b03620474098886b22ca1d4c3fe81491db6463c4a546019dbe3ddc3004f7f845e4d427bbc65f285d3db632f8e948c03151c32f88230c02504c44787ed0f461ef404080831eda3dce0f081ae9edb153428e80870102020c0d88517023a50b444b46018102020c0d881310c013b7e44a8f6d11fa197c34c8761065a509c76f8f7306e53b7ea138edf1ee705a44894edf871e0e14a13940d108e151c06880cf019a021c0408085004e020c49b853d0d6e194434085db04be178c76f809111d53dc62ed85dd0bbe18827b7c52121293db632f84ed273222524b0cf21010e02144b0856d0bba17cc3098973071e1a9a790c38d019e033418f85df078e4f0c1d84f1b8c0a18d278cd2ad1e1b50043f9438d871a3c344234f17867e3c4e3a987fd25593c361898ef29dff18a42f986b4916722cc7bb836d1edd3bce040808522c13b8e27b84e09dbb1f243a74edb8d1216ec490488b8102021418d8f7090b70ca408f833e8f1b0ca419f473d8102020c0d8438d871a22f221fc081010650c21c6c36712665034040808501060d8421f9077078a0f044458601071a3b6a300c65f10b650a4a0a438d86c241dc1e283c11116033c043808100ee0214013873d0c020e343c682ab1d9e0d5c786478da02e0d5c89b438d84be09ac1c64601810202148b882ab1e2d0e362c781c1071a0e3c3c68f1b1d9e3c4c78f8ddd00be20040758f190b4a3c8431286008f1b163c155803f202e39948ba805f01c61c748b985a522f61e3436a80708c0311f430087b38f661bc239ec36120ee0f141e0888b0766033c0438081010a009c76e90f921de3ff477f90fd21ea07041c6825f04d6017c07391030b1e391440090fb0b4a4414312878d0e793b8632f86989dbb021c04282a3002a009c779488b8546021c0408015010a009c445836d1e4a3bcc781488b8546021c00a8085004e3b7221fc361054650340438015010a009c21f83c5078220bc4458ee11dbb3b8c76e8ef38292092a770c025002a04d4040816906da219475d82a71f65222e1e083c5004a005409a82a3010202140138ee110b6047c67e8eb51f4e0244155888b26ca3e52770c025002a04d4040808501063b6c0b4943510ca3ad41558ee090cb217ca13811f10c93b86a118fab1f2a0d5c1318f9c9db73b847ef9083210a0d5c155907d04c641d221fc43f105d3b2e27b853c887f009400a8361026a50340408083116610fc7b68f731d96054476d443f86c2009400a81351166033c066808106da05a477983b1077e3dfc21f88649eff3bc4884443f82d2009400a81350546021c0408085004e052408f824b127608bc7bf81971d6110f621e843f25d53dce15382a9033641a413690629edb02040418ead054e0aa47b9826d1ed93b9e32f838f07553b7e7658edf06ae3b9a7b7c08101063dbc7bb54358102021478981991f4d3c9615482a51e4950ce9409350a21303440668087010a020c28c85170cae150c2ee86b107953b8e040808305520a947714f039e060a9c8844ef1810e020c2978516916702144598ef1032e06647c14ef1916602040428eb5032a3bc2a18c1ff035d3fce32f84ed0fda20243d18ff2a85f201492d50efa1f23ff41ab90eea85b13bca15c4bb09a550a60408083023a06c2a13c08701064192a11d423284a0f047af485fa84e048408f885ea84f2084091882aa84b) (q (ReplayFast.packedGroup 6 0x1a92a1fc381076150f624785110a8150ee2f1857308961752a1cc21704bd50de14c82c49fbf19cc2b08fdea86b0ca492b4fdf9fbe1a2287ec59921f950c625d84d0a847508c3fd52c7a58e154aa17c6050b5950b6288818aa8471ef42a947758f7a1dd2a0fc3571121507617f83bc8d7f01f410986bea827194c27140978556025aa08c5f507164fa29f0c1571f154b2634492c9067d4f26109880ca7870b5c98a46c585ae1b12470c96b05fe2382408c811257d4dfe2f5869ca6cb0e9c743530b8cea501c3c652eb8c261ad295cc01f002619b4335813a9e273c4c8b252558c7e0cfa916c7f324371d2c3c651f18aca1622864d2810f1916c63a583428b5b16c432885aca05340a40ab90c8a3bf002c20d506f8c6609f277ad17d054e469a774cee920de066477a4ee98336065477451b38ce21a928b6c44d0ba944de1079136a1d31a048d950d18ce23a5285dc8050d1942ce3f987178e960cf2001c00f00061c5a822c3f50ef61b5a809c31b079d2406033806512013ed61948fb49fef0a149184fa580d6019475485991d3138fe9bf83048aa338fc7b38551254539468038e5102ae42ca7c2c06900ce019472f901102ae42e27b3c0d701a63d9a71fc5511f0a019448b8fa51fee3a9480988d301a6031403281f1041238fa809c06700ca385c4488159208a0f0471f4ff79f0a0d9c48b88d32026034c062806703e208247fb50138aa2234c48b80d3018a08240f8815b21d13e96033806900ca459c730815b20253e162a88f8500d601a48ef914b0d2a19fc492859723e13e1606b80d30d2a3d9e33e8542928f39fc0ac8e0a9203236c4808df300ce0194483c1511c15240603388db00ca38ca46dc8db02ae05747ae48db9f0a054c7f647258e4a095a3ddc15721a115462a880d701a6031427d854311b61eec480836704111eee06980d70a86007c009890702760d8c3dd490780ce01944838e1702a237ea483c0671f4a05747b347bb81a6035c2a1890701aa019c00f8013075e1eec8228fa502ba251c7b3504580ce019470b83571d19240603380651c7e3e947fb48db920213ec069855101ae150c483806b00d20194473892511b618c413e490181a6154406b8543120241144738924a08b154406980d70a8624040328667018a01ac03390bb1c2e412c21884b7208a00ec1b382091fee03a438e905322bb119c34e50bb8aa2034c06b854309f6019400f80131f4a42ec1b1813b1bf623ec0918860a177034c06b8543018a019400f8013041238fc0a889471bf53e9606980c5003e004c0a9815706ce08247c8894786ca04ea483c0d3018a01a40338065003e004c730901302a6055c8a58fa5217604ec1b182089203035c06a806b00d2163c31088db22d645742c9916c91b7236c90d85952439236e2cb859924591ede92a87b691a30e2c9618899876e22163bb881a90bb004c01085ed0be2092a3e0c181035915462a887c103e2245a3e0c67d0d26234a3ddc89903e222122a8c67d11de1a4c1b284eb09f61eec034806510ba240444688d10aa20ca43dc87c10e961ddc19e83bd04560be413c47bb803e004c09d80d3018a0824035806910c2048c7c58f931f02165c3dd85b10cc601a40338f911eae3e043588f8706ae0dd444c47bb928e236c43988a3120e07c419481230aa20cfc94f87baa36701ac034860d0b61461e1ce83ca8f4b1e948b2517b80d6019c032902b1cf6055c865517580d601a42b285aea2e717442e985a8a26f0b444064415882a4ee288bc6570cb608a2884c117021a06b2882c20f21fb0b7c9dc50fb89c204ea87cc01b004600a4017923909c943d62b685dca1df036c0658208a1cb185484cc56d0b5142561ee8456a11704140cc8170a10b143c92346a38a0605d2170c1c905c21a8a841c1bf020e051a83ec3c106f541d61f5865ca0d70b5c12b47b38f6617fa834c1af0366042c92350638cea2cfa414c829023e048c4e64829931a048455e481fa0c6207c0918828a0c7048408f885c9fc3019c9854fdf8fe61f142be4fb38cfa4a8a7d5c60d1f3b1a043594f7f8ce61a1a7b9c5bb257d3cee9f084389e4f13ec3ad4f158c7a18fca0f4ee5897e15642ad85150466438a76dc1cf269125860d781ad009e02ba4a1c44d08e9244e2b28586921f02443f3879908c5240e199812b06a523e62f880a9058d23de1fe840b006123b600b93c8903b0e2c1dc47df810e02147934601878e0be4314455f8cca50ca21ec7c70fbd0a1687287cc850700040408085062608f4161416b847a0d52047c4070871000645e8895011e000421f882f071a10fc0b58169050605b434a4283804a005427c81370ab641aa0b5c38d11da10fc0b6869509f205aa0b6c0d1019e021c04286510cfe19f47b8416b804a005409b8913281a033c066808701063bc428b83b10aae22ca000c08f087e2254000838d10a620dc25180870102021404188f9012205240b588f7128105ae4ab88f9019e03340408029002a509c778890d081e0ec44ba83f1071e3cea047c0010c020e342af889b11f2509c4a08853103a021c0408077002a021401380830292255c4818837036204c443f824b045e41e4780911721ee05ac0b6808f011a0a0c142843c920723e40408083012223de0b48ee49137178c6b3455f8002180444a832d121a198c44d88f7010e02142f185db0abe) (ReplayFast.packedGroup 6 0x13cc61d55a7865219d41ad55a581060074ac6456b805613242b555a3ab020deaaa6c6712a99568609484e6ab3f19d4541559d891e150aacdcad30a422b1aaccc0c501ae12daacbc4f3159156561e4826d0795564eabc837d2b23073c0d650bb8cbe42eaac7c0af036556361be837f010a5602ac5c083010a0dfaac4c0c3019a561e1049076ab0b1994959558386524adaac0c335066e00c2abfc3b521c155f633a8b0aa9bf537cab8557b873a0f22470c8e110a155e60d681b101e20822abbc2ff076d55d617786b4aae719d459c5571873a1adaab7c6711e2d15ae33483350ad61972ab6c1fb079555ae27584e889b3194c26c92a29133226435355698bce51daa56c5ed2959559e2dc9482aacb09942d655638cea3c62a92c5650b1551063409440a5634ac41de5475a8ea5492929d2bf0e2f494c3f986430e2d0a1631f8284aac3068c0c5555f8bda161aaaec521264d556e3fe923aaab308bc8734f318cca3cc2aabc52118a54ade33292b6a953047c0f394a8aaab2d345ec838b1925554e1179526aaa3148463154898cbe5222aa7c4eb1ed955363398c72a92f07b4a4b554b8cb20deaaa4c56b04721622a44cf19101218fca445547823a438aaa2c4bf00b20154273554387164972aa0c35b049a16b2365c6cb0d1154fe1d7837aaa7b0e2c7da550f8ce6543aa9dc4bb18b1142e1f8850aaa73198c95755378246134aa98c7532a6154d61f89408a17f0fc485f5533845e48daa98c63f067954be09194d88f430fc43d0552d89da2d42a95c6490c9616a2a94c6550cb216a2a93c3290cca1c52a92c39d29ad5016a0284d6aa471f443c454e9a9d21f2aa77c66329dd4a3e21d928eaa4306141d293d70a294d362b086732699547e194867b0d8d547618f83c69dbb3b741a1551b83e24b1aa8cc22b28fd50263319408aa2f08bc859d0b3247554561a1833f0c8a18fc26a857b0d110c3e190830eaa2719f435955118cf61984a87c5b726b154361178a1aaa1719f4a84c4fd2545537633994dcaa0f0144059550589da3c62a81c5f32969540611794ff86520cf2a7ec3e920e953ee117947ea9f34b141338634a9ef17cc2d650e7a1ce1a62158c091056111860488460a9eb014405654e78652539aa79c38b256553c617c82c49eff16dc7bf54a9871652a2a77c7ed25020cfc3d194ed8c8a1352a75c0f5015953a63d184d6a9cf08ac19e54e584fe0e5c16554e3898e061c28a54e19e620672a6fc655182153762db86889e4b0fc47925437a86e1352a6dccb307162d6aa6cc6651e2a3a52990d3211035535ea2f86b698632ca41c58c30a9ab12ec62954d386f607540c550b3865242caa68c0a7058d533e2d68682a99b459419f832915fd16c62d892aca997021c91c84e109c60f740948030a99307a496354c783d226e2a62c0db075d4f1604384e109c60f749e254c3821604d2a60c65f0cc22b9aa5fc2330ab94de61c39378a97b0e2c9bc54bb8056491aa5cc4a701bd52de09186cea96b19e41c586a6a96700b400d813aa96305e40d7504da09a1b9aa0ac665282952be3d187caa94f1a042d943eb87d6529a3fac7f5102d52b620289128223074c088818aa957191426954a98e9a1e32a53c3dd0b0d51d61ce9474a94b1fcc34454a38b7642ea92ad2af10121fcc94f92550d1152862b0943483433cc40d0549f8f461352a4ec5610b6a23923d0c7a109a951ee189947aa93719fc2d445b18b621fca3ced2710cb9142e25d850b0f3a1342a4cc78d24f20ef2a4bc3bd26b61a22a4ac1210d9d524e18c82caa9230364104548f87122e3aa46c3130595522e0928ff2a45b48b491d47f58fea4afaa44d29f067d521e32f866315854fa62fa93e8a90b072c06f5483a55e1fcc95f54818be618d2a3fd281068551f63f98686a8f70904165547983da0672a3bc6690d3951d62e886b8a8e710ac2d654718cfa1adaa37c1ed17e150de322833ea6fb19c433a8a8e9fef16d47fb52778cf249da976c65f1e611b0612186c095ef039c57b41c183824bb27efc10926f9204e07388129e4b16dc7ef4f039e4a3c0a9ffc48927fd1b960e386e48b3712542cd530781ce4c1a3ffc0eb0ffd354e0408d528d7f1794a1b4097807e025a030c0610d7d1a8e0e186a2a8db071c0a3533781ea4cda9f1c2e727c50a1e16c82868fef03b43fb47ef88f21fba3f1c0630fc50eae32f83aaa87b075ca1e542d83ae50b26ebc0eb1bad51ae2da9230a6c30bcc9b0546987164b0a9c1c1dd270542961b090a4a61b03d4986525b8cbe496aa33c32f06f542462f09090a10b075c842428f83ae0a3a395c2eb0e550ac692782b0a8cb014412554638b321052a30c1810a2d454e24b82ef01bd42c68a986d92161517e32a837a908321044314fe5845e0ac2478c18128852106420866500fe01e47f248418bc22102157d24f055d210642085e311e12106a2f85e51081517e03e8079045e0ac439d86650d3121062f18840a8bb14442ee545b8cfe1a4aa2cc39d0d69515e32c85aea8ab159c2f0858886bf0d7c2eb54538c5a4e2c3465451865e0df2a27c3d3082d513607a80b0a8970a94897441580061052835c21320d551262b285a8a88f311c1f88c14a88b160c21e8628a10b04648424d5380ca03bc6a9439781de0e5aa21c4bf0a2904fe0eb813ea883197498992d58ae200c2352c67125aa))))) (q (q (q (ReplayFast.packedGroup 6 0x5c1e0348065063e09f2b82c125256d4e2e9c58688ae07054c0a88e40a6574cac0385701865a0e1c1ad56ff8bd60c6c31a56fd8cd6197426d8352adf701ac03485acadf33cfc14c954a9e7f179479f56b98bbe5ae2b7bc0a90721354e0ee8d52812f039c04b49438bc6250aa60c665298150d633294348087010c1e9857b099e0fda514c599145243f28acc66322b10c2e18c830b01bd5bd6090915eade713dc2ae56f18aaa4a8ab77c6810c3e1ad2b76c5872a9223dab75c0ff26895ba610096e29fc73f8c34456e786565b9608f8f168e1f12ec09084d30e1e4b2a9ecc2e927b15b8e1d0839f01bd57c6af896a4adc314849615493813a524a73fd02f1cfe054c7df44758102021c23a56df8106021c28c56dd8ca6195408d55a5819a033c1d795a481df03bc05756db81c6506ab6cc15d02a23822b6bc0cd0a855b562a2855cada7168c32e56d183fe06cab67c51d0ab95b361c4925cad275604b4956cb81f609f2b49d69300615b260649490ad8f072c92356c5836606bc0859370ad87015c09d56a7ad4e2fd2b60c1cf03555afe018817d2b195a260d981af024e5a22b5ed11b1e6e0aa48c2490791b638cc4838df2ad770a941db56b98c0a175ab44c083006145be0418085070121ae8b7886b21ed52eea5d82a0a2ef46048d582a71e65443692381aea1ff021cb444f2983ba0df2783cf0722ee3ca4154910c9e0f3c1c15282ab1e393c1e78382a721fd284e1c5838914252a3e1c38a8ead6f197c9584a9182fe2a42b5ac2e305d2175ab59c2e305415ac688c8f33055646aab57c0590b0d5ab6197834ead570754923568987ba00c27fac48508ad37e670a8f8f1bf2055c7b24e159c7a38540ae8ff49c7b05440a98e3c87d30fa422b5551aaa231623a6c74d06791aa635492c32d11521e3329486ad5305dc0d681cd0235427e33c909ead4f2eb41c38b68ad4b0e241dc56a3ac6e316297cd4ff25f2427ab50c17b0a295a4e094817d2b255a0eb419692ad3f46ac88c82a523015a762ed860b05415a6e0938030ad330cc41998030ad2f197caa68e94a6bf014c9af52458ce24912b4ac2f304bd5a4e5ba838f162d5a464818353066200c2b47c13106a959d6b3a8bccad1b48e4018812909c55a2e1c4838b15f15a2633b8b60ad0f0e245c05685a3a246ac1da90ce9f7339dc7dc815d218d2dae341865c96132dac1c78b08ad070e2c1c48b04ad030434087865cac8f19c4b234afd86560ca457e567f87124fa2b3ec09d035d41a67ea80df013a41a2548c4c70a2929fe53f838f15211fd63fa91b2acf719a4b3c51278732449ab3cc5e50d3959de04e8319058d59d62788bb8ace7004c011806500d6103c21c54838cc2520ab38c0252c9959be2788a40acdb196c270566b8b6e16ec57556518cc22014b285253845e494ab34c1810a31599e32984e0accb07dc0d191c6acc7032406383aeacc306cc028965fa24206cab2ed54d0d0d596e1b0901cacb30b9c1d7562390123bdc3e39622acaf58bc1a6565587160eda6fbc661101237dcb29c67118ed528e33094a2aca34ab434686750b762cfab27c6612501593600a813b0e79592e53b822f15e1592653d8bf5272e32eab23c679168159161b183c8ac872214353564187164c84a5a563f8cfe5422b1ec38b0da71b4c9f4563b87164e5ab1cc3a502f20df2b1bc4bb184955d61d1957506f512ae255849b01bd434632f90d118d956ee19495bb2ac557ee3308374ab7713acafd84e2850b0a142bf52d58ade4b522b8c5712b7558d62788c1cac67191428455338cc254caad6c3292b5958c633a8b36ac5f08dc1218030ac5b10842d7562b96ce554c53c5629875e0bd417885ac8f9f0ca433c87ceac4f05440ac84d2ac4b19d459d53998cbe4e6459d48658cc22192365c5bb0d953eae3068fab221618d2b11c63b0afd56f60b395bc855b0a0415656218cc23a52b0fd60514b158760f892b28ddf55b406f45298dde1ec4294561b8cc24e5a640cb4507163202b0cc4fb1f6557bea3895ef0a79585e1948123067d585628e932690332064354561380aa1e12b08c02b2bcd583e0f894f2ac1b13bc0918809256e4a9ca55560b870a4e5ab04c12328fd581e1b28694ab670bfcad95605a55e1dbca0e560387de16023dbc7b70a9958062908c56abff148452755fda8d24aeca7f55ad845e56b2afdc11d256d57e633092aeabef14845e24f7ba55e0dd43b78f7a8fcb1f9431655f585fe48d43b983b6abe74b04af8d279067d57be952849728e157b61928278abd7123c29e54b9893252e29d9c06b276541960c090649ef714747bd9470abd3048cac154af8302564aa18c36511dd160e1f89431295e160aaf3c1ad035e013c09d540582465012af2d59d0a31578e32992c4abc34974aefc2ff18e9491692292ac8ee71b343b955dda846496aaedc1150e45576634086b4abaf03fc10495d581b612daae9c2450b15574632f94828fc30bfc3f055cf803200ac09d55cd827656c2ae5d5b12b93014c0d855c784c616baae2c6552589471e1c091c706f9570e17f86288ad700bc2b5471584561c52ae0c123256d56fe171837aab7b04740d655bb84b616baadcc5af04ca10e2adbc4f12a5d56d628e86b6ab6707c41de5295a52a4ab2ad8c1ad036203c405755af848e1632365c2ff0d9556b6374833cab5719d43398b2eab53) (ReplayFast.packedGroup 6 0x4a0e941946aaf83111c2ea57bf892a48824c3cab70242261abdec6690cda5eeeb358ae30b722b92446c66b0cda22340918856af734e3c2d554078cea501ca7f57ad8c860cf2377c30b0ddd5e66bcc81230cce19b42788ad0af335e64333866b09e63092bccc66b183a5eb4bcc86670cda057c6ce8d4703fe0da2bdbc1ff0ab95eb6335866d2f5a13c44e4811f156d5ed610782d1277111ae235840eaf6710e43b1c0f508de1d8abd8c4251b592b9e33486670cda2b9c09289f4af5f158447257ad8cce19b456886670cd6309409289dc9fc719d47f157ab8cd2199c33597a4af5313c4334866b184216dc60f57a793a2048c4c957a598825e8e62585b5188d5e861c38b86af3b19a4335979d2f3f16e42dd8c3caf3b19a4335979b987e16dc62257998cce19ac336979915a2048c612579989e219a43358c1f0b76308c257979789e63072bcac64d01a25b7c29e57938cf20e3c96957918bca15b42eb578fa29a40cc1ab91d4af1b0d84a8e578b83a2072ca6f578986ce39f2bc3c56d2f0b184c2eb54f1870e48cc1db828129e15e0e3309358af035a04018577f8c2615b434085aaaefb0e741e3413f8a3204fc289577b845e0a1214ac29507015de630985a8aeef013c0595775848217bc2c453d9892e4f62bb9c44d28c15dc61b482769e53075c79451178cae194c2d585c7222d5dbe27b840eaedb017402f80631c215dae1c08347066e04eabb4c3b505a64a42929c67124a527c62dd89f0a36714848d940ef809203babb3c05122415d9602b84e086e30e3c1968370a85b179414c837f06f6196408b942d0bb55ae62b696b88bdb17b42c6576388d2013c89057618216043c28a575f8c0a147abaec08505de5baa91fc59705ba48fa5b8cbef16e20e3c58954638902518a822c03b07aa116c822975b81c601c23b6d233070e1db2bacd6e30d6d2216442881caeaf03fc2ae575589f24a8aba9cbcb291e31da7bccf791d7d3df67618f7d032e3e3a7bccf8b032e3de2ba8c62514ed4e2e9c5862cae9f255c429822f10fd39d61a583ce8e8707cc38c8742928f251c0b18157205d3826704816302ae4092704ce0902b239d2ba6c02b026950ce32f9432ae970bc413c574985ea50fa112c22505415d1e0ea837701313a6e74d85031d2d3da60ab8f68ae8b14040c55743844a1cb2ba0c3d908f2106ab9fc32d06e55b660eb81889eb7076c9874df19eb65b646f84f558e8a1fda6f6cf5502ae37b2b9ec05900621004b9347279d6e3ac43938eb4ae773aec7558ead1d661bdc75a573982a23ae28ddc5e5237527ae4f581f113755cde0e68208ae6b55e40e681acae67012c09d573181ee0822882cc95187a13b46554d29891a0f8c211480d8b2a4414394876b0b79002e694841b0016003c4064fd78bc23f5ab97c44d0a315cb629785148a5b14b424285128e2f13c47b642858e2e18ec14247178e2e1a22b95c0eb1c7e01c2b94c2f328715c9e02c824aae4b0d941229723ab8a0d32b90c5ad085a09f2b11c5bb0cc2588ab8fc48f08ad299652684ef14c9291627984f114895c76b378a58ae3717d42dc8ee6ae33178c8dd46018bea48c43e187c5070a1f7430057178c4e10f621e857cae2b57e43f957138ada16aab88d23909c11b9e14086e6ae1f115428947c3a7d21f0ca35570d8b4a10e2af8c31b079556d602c90fea31711a48c54f7b9f6613ac7bd556f8cf24be2a3cc5990b2a4782836c67920da4b0aa0fc37d0c9e4e12980c1cb010603fc98043ad839e0eb2954c78b002128ee02e8a3a9d4711fc751521b81f601940ee89aca2cf11e41ec8412844f0a8411385d49eb705740ab8f5aa0b3184cb7d4fd78ace175a7e4c6070c693e8e30385d6897b12f449788611122245c2799562897b218425e84fb11f6048cac18890897b3ecc25e4f67a2920d5c8e84ea5845601a4032827a92230e14ada48b9a6e6566234ac0e30e3915462b68f3e897b12f42a889350ce2553a2a8c92f10c212f42a8812309f623ea2a8c92f1dae4b1448b893510c224bc1b388910652234c74095f2897b3b5c48b84bd0aa222e434a892e9173019c03284f31cfd15462a889351ece40b43f9879f0ce212f406b80d30a860314033806510c23a9448890e311f637e409182051e26134c0c984b911713a96033806520b23a940a98fd69ecf459c2a8cf67122e12f449785511222438c27788fa9ecf12f4033806510c224bc2a8891121c623ec0918f651bf2034c06280690412048c1e08fc9283e3e8a25ec935003e004c09d80d701a6150c48b84bd12221544430892f11223d9c08e9259243620527b3c89109e63d9a25ec0d701a6150c9548551097e0474430892f097a22e48b3832b2add12f600f801309794aa606b80d30a86047476b801f0026218495484bd097e22e4195956f254624ba954c91701ae034c2a1811d28f2234c8b392a9125d51e62a484bf0a2a059caf8832b11723cc4a3c55f1abe20cfc45c87510e2251e271dc6550ca6060471d9056917320b482b88b89d03234c1c588908f7740c43dd8e80945312041078a28a2cf13cc48b4f6780d2019c8b3835720b13b5e48b8f6709e63b5ab84c3292e115c2e1958372ae1313ccb724f679ece24ba81bc59720b53d9e32985510cfa3d9c48885132376177c23395989223245c49a85211221402e035806900ce41048058599206d)) (q (ReplayFast.packedGroup 6 0x5d3c125910106da4492146d7c50766005404280271de65d3c1259101260e443a10ac8370a02253406880cd003a021c0408029002a0214041836b1bea21fc8b7958d2b1241dc33288af064e0e141ce83c3078225d42a08521258641b48d691e71e6a460c40b935d054e14143e7870b042a4dec14648238a0200fc3d8894d01a203340618081004a0054041819303d208143ef89750a82148477d9073033205a47c888cd1bea04d23efc03f2f8a3cb44ab896d0b6a25943098750807f00fc06880290fbe108a410c3f122b11f7e3ef803e8fc70aa41538f968fbf10ac37547b1807e034401489332c7e108a3d7c5e50fbd1e5633193968f2700d49d2975a8f2337d4141403f807e24cc1b297c68ecf0d944734751810e021487a4463806a170cbad876b0dbd0e4e048846286bb431c0ab9026807f00fc499839306ba1d4406680250296030c00a8083026a080c036876702a605747ee47679bda3daa1aec35d0ea341dc1c9875102da4a8a3a8c0cd26590d761c980cd0186080c1ae4393819e033404280830d26023432a867d287d0d7606880cf019a030c1ae885f1fc213ec03681611c290d7600a8025026a033c066835d1f661ebc1c98839104e052c41183af07161e421c9c0cd010200940418f7d02b6052ca12435d802a009409a80870102020c1ae839326461ebc46b80cf0102009c0f38eaf01c600d438e858f0b2e097c7c0435d802a009409a88210f5e209c3ca882509d6033401280850106052c411879306520cfc3a487510eaa1e8c1ae838507160e0c41c865b28e25b7c3b38831285620aa1aec08706ba1ec4074815706b23d8c7b082d708f210523d8c08701023e2c75796db1f190d7633d835b06ba165c9f047af819a00941b3814b11b51e561b580cf019a00940a583a70f260db43c84793810a3e0c0ab8f588f233e1c0ab8f5e8ecf0344066942709f214f2397c1ed256100febe2803e8e37199492e46038cb2162a222cef51e5d0e4e7748f78872323ac1c88dd9054a377a1c8c2a70552391a16dc26b0b5d02361c68e10807f00fc046893285b30e741898000850f033c0668001074d08c632a94568383020404181ab114220cc45988c282e710dc93340e59d6215ec75e408d82da10dc951403f807e0e440728287019e009c12f80d1019a02140418e551c3a0234310808b0cb250fc72c823107060db445a88830716233a046c0cf004e097c0438e5d08f202046ed80831c3a021472a8063019a398c2c985d90bba17942f18659109a23d4a1f8173012202340e08e5881cb033c013825f010e021434f80e5050e395472e8e6308f20f642c982db0c061f5498b841a81cb0394143c597125105ce0418e1d019a0094083817281cb009406680cf004e097c072817382963812072c0cf004e097c34f81731cc21ac40428e550106387472c836d05b206fc08380871cba11e40408ddb0d3e018c06680c300ee459c3c18787262e4bc43b3931902de0e4c07281930766080c7174173810638740df80871cba0f6423c85030a561ebc98b8412811703440678087010a3dc201fc03f108e0334b14945b126500fe423839100c6021c0408077010a020c01f940d1c4a3784397871b1bfe374c7038e171c26140c23f83d9088a0b64281836d0f261e443ca937b25ee1bcc351817301160034143471b91ce38942c78081004a0214041871b1bd238ac737836d05b21ec43c1931b25e24c549ae8e530326066493d8dfa8f63021cba08ea08e37071433f858f010e0214041847f0e3638a4736836d05b2106404380851cda02046f2847f00c601dc3c1931726364c6498a80e71c9e09b4739471b8b1e020404187e30f064bc43d8871b1baa0db408386a28f631f8c3c387b1251211fc0e280850106387c08385032106378c1c7852a8e37163c3f1931708fe071403180d1019e01dc04182d90e364c640738e2104ce16b431890429c4b163c04380831d1238946f0871b1d19378633f96f101a25b5a38dc503272500fe713884712ea163c01f83908463562c790403f915e0e34471838b06d2021c74483d908f2021473480811bc20cec20d87830f121c6c97286c51cb2098c1338e4b1e0600fc10882309c4f211c4ba88af1c4e38444714e27871639da708d58b1cfa00021c6c08501060dfc1c64df5810a020c8664de3810a020c70f8e6f1bbb1f8c9d186a291d7377472282ab1cc9211e34087218ada5de21c8c3910e42378c423868121321ac447548479bc6211cb6f80d1019a1512423c0cf019a021404186530cb6426442386b1287d211e0418e27010a39ac7438383108d378e0418e27010e3a6a475c0831c4e0214735801d00520054743958d108f0db446647218cfe4b1433f945b06ca211c2c780831c4e021473580cf019a00540138e5b0b5e084c36286590e424c6c4758e4d04960a8c1c0828726c923ae0428e6b0426020c71380811bc6033c06682a927860a1c1b59364908f0214735808104ce098c73882c31c9a0a944234391819a030c012892912665f1c1c888eb06ce0d940a58e111bea38e425782089beb009400a815102b237d496b8e9891d724842da892c872302046f180871d2e00540138e9308b623ac490857b1c9a0d941c8824a9d37145c74d8940af8f05b496256d98a325b6428957c5810a021c0a457c385321afc16480f30159590e1c496432d49) (q (ReplayFast.packedGroup 6 0x3961358eb8801b00347598ec7003a03dc03284331d7a122c2168ebf07a6039475a8edb05de3aec37692211d8a3aac23f8357247d03967598ec7085a3afc2cb800d08663af400e80f700ca039406c82f51d7625cc1ab92030e521e2ca2740e58502122cb759221039e072cb9d400d88663b1c7598ec901ca25d400640e59d8e1894532400d9d6203944064007838a017c1ab800726324bf499a800d04ad001e00380090e492eee16682e505ce3acc75d821306ae095c37c90829743077435885d123692e669e68eb8972725d47584b8980ca03e406f4b7185a20b5c75b93951d692cd6989931e9603165c7634969838e070c4b48eaa92ef11fc4bb8ec494cb3adc518c2731d71289e2cb93b8860b0a941824a158b26039497f95230b79284e03e93c892f30074763497788f23b04043921a92eb09c475c4973a61e3aaa4b6c2631d7125a69708eac92bb16641e9848108351d0e89783b503761d0a4abc4f109e630ca4a6cb8709de2e624a5cbdb09da2eea4a4cb71174e0e1c5b1493f96ba2fa41c38ba0927724ec588838f16dd24ee1c5838915fd24de5b8838b07122c02499ca151426289c1c38a30925b50e413f4929a19e38cc0ad8fec92435a0cb53490d82b605840b18f569213344c1548ce0920b241415482a51da1241676682a71ffd23f65228a6491eb23d44bc812312ed23d608f8121140923ae8148e7891bf355cbcc8cf891bb0f4c97f48dba88e32aa308c5330c2123666e78db70b3235aa462c059081d11ae02986690cd611aa09ec057027911ae1ee846a918719a43358019277d22ce6d997991a0d22ae45585950b2e36e2455cd6d0b26358a44ac18528a1223e33f88838c0a5c4a43fc38103aa0dea43ec667231d21d60918121132921c611586be90bf07c4b204835897640e42834833966a2e241c38bc2905f2e4c5a18387179d20962ef96b50c1618d23d8c12529da4ada2f3c31f04fd0d06098873c8677197c92e428d8eee4d9a01fc087010a030200ed7c506820cec6fa87b1003a24842dd803f106a197c3c88825255e079c3b783b9070e22aa01fc33b007e0a3219dc3410676007443e85bb10e10d0601f97c50bce0d023efc081010a4a822f3cdf5003a197c04380852796177cb5c85d9110617cc338965b25a600742f385b711860e2446c45e7918a0e2446e4341af8a0cec00e808510e216dcb5c887486771f7c08f801d0682179c00a80250676064c09a9489003a13cc257801d010a20cc49085b72d7225223efc03f20ee20ba2f3c33b002a009409d85e7007e020404181ab10be007432f87df10fe4abc3f692b710121fcc3d18329253e54544474883803a25a42db895c8bcf007401f834106760054012813b0102020c0d5885f0cbe179c3f692b710121e8c3228329253e0d0c115858d07de135444747df803a00fc19d8015004a04ec04080830356217ca444341803a0d043ef9489023e20ba426c11f29110d0600e884d068121fe2788904909b007449685bb0676009400a87df026a2484419c4eb214d1f7e83b803f909a1f7c00e803f10fa16ecbe28870807f0334061803f040650a442697c5010a020c95b832706560e043d8470b85fe5ada01fd7c5007d0eb627b90a6807f005401287df0e1607fc09a884d007e021c0418833127e20d408f83ad1eea3ef40b485030f623f04ac5839d24c120ce38581ff007e078400e85bb106624ec08f8f31256e4b2c193916f11851c2e0f0801d0cbe220c38585bb10fe2512385c7df109a033406182090e16225400e894b09e6558c4554883819a030c104870b0102220a44ac01d010221f42dd8871110717bca3d470b909a007406680c30412197c0438085110645bcac5839d0cb20e14be285dd0e1617cc442c67125a5220e06680c30002082243fc4f3258d213606680c3095e08244458001107302148b7958b073a1964b5c808a906319ac8c7482b89ee138a3efc0cd01861e4410484af0fbd209e31e8f6c8fbf00fc3c880cd0186080c39e811d02620074be287df0b7624fc48490630d9d1f7e32f893b0fbe2412412c01d11b216ec46f4823a0c63db23efc4f128151ec600e88c30b76232a385c01d12e616ec4ae403f819a030c01f82030106021c10285190cb645bc7788505819e03341d8808c875b0f041c6434189e223f201fc03f03fe3bc4479851d03c224dc44a88d7042b2214a34403f819a0094a1380c3075a082200ec0cd018600943d8803f129a08544a0942706821c2c00e8205075b1e44b26401da84e24342778081010600740d583ad03d220da00ed427003a02040148025002a009c282470b929a509c48684ef019a007406180810052009400a802711c608240f883ad0a0b04dcb44813a875b020404181ab1f1e048441b4341a84e13fa146c01d010200a400a80272d11085601f87b1019a030c41188372b0e00fc41188370f6203440618085042a222c18988f9096d085601f8823106e085428087b1129a0344066808320ee0a34ac583c1073a25d42a08f6e851b00fc4118837050621fc33288cd06561cf408e8341007e0a0cbe2974e850737d40004215807e208c41b87b1042a0a341419588851b00fc411883720ee00fc41180cd01861ec410482150a0225340688081002a009cbe287df12ea150429083ad1de60a34ba7824b1e110eb646680cf002a021401383ad0626) (ReplayFast.packedGroup 6 0x7147648599000e3aec1768eb50d8a1ca43c593fb12ba3b0429f8ebc816b03741708eb300be3b143838ebf1ac63aac08180b51bb23adc6f682e905c6051c7648eb50df6166412941c585c23acc6b18eab16e2040c17a82ef1d763ad40e28357274d01fe1708eb300be3b140078ead1ac63aac5b881030a223b0403f852b0d463b2417a8ebb038a4e22351c00f1d5a017c76285111d8214041708eb30e0e3afc2cc93928a57037402f8ec51ac63aac08180b51bb23adc6f681470dea1e3c29542e19ac63aac1708eaf02ae5ce41358dd08a57003c75687071d7e140428887ef1d810b860068dd105c2358c06e80c900be3b140078ead03b64ddc5a7855702fe14f2170c05f1d8a358c755801f004a076c37684891d5e35b406f40e1803e00940ed80e1135906fe2c7825e80bf017c7598d631d56071c3838ebf16e22fa475b8eb91bb209ac1318dd11d6200e403886df1bd228ec3c5858f23bd017e02f852b1d5d017e0df8eb70e0e3afc3518ec90b321b0c6b18eab03b60b8402f86e506ae2e6475d46c39ac63aac08182e305ce3ad475d83570df251b2170c6a31d9206fc75b800f1d5a358c755810306d605f436182e71d760d5c170876528d91b0e0df8eb701fa1c1c75f86a31d9216646b18eab03b6017c37283571d763ae41df82028d4706fc75b8d631d56071c0078ead16e2040c0ed82e91bbe1a8c97e852b06ae3abc75d83c301fa0e9c0be82028d4701f403f8de11d6914ae0df8eb71ac63aac0ab973904e63742109c599001506fe6ec805f9ac63aac0e387071d7e2dc4580800a801f017c0078ec9003e00940ed82e92736003c2458ec880bf003c764848b1d6e37646b18eab037e2dc403d805f10161bcc3da86c31d661bc41ab8ebb0426003c7648167005a005c00f802503b625dc76286a30fd6358c755800f1d9206fc66f869f0a56140c7608ba18b8a1a72351cd631d56076c0b3800f1d923adc10986f10d863acc1ab8ebb12ee3b146ec81bf16e201ec02f880b0de61ed49b692f102061a8c34f852b0a063782351c1db076217441b586a292ef009400f802d002e1ac41d8958117420e02405cd631d561b0c75986f106ae3aec75b8213001e3b240b387071d7e00b400b801f004a076c23f84791d8a3b0435885d10fd70ec4ac0943e8de33adc10987071d7e358c755801f004a076c3788ebb0fd611dc4bb8de501bd1fae75b8dd91c0d1bc61098dd90d863acc6b18eab0fd6358c755801f004a076c70842139bb2003c76486c31d66358c75581bf0e0e3afc5b8810303b6037417a82ef1d763ad41ab836d0426381c0ba847f0a023b1430d8544801f1b0c7598d631d5606fc3838ebf16e21664240800f0de23adc6ec880b06ae37ec75d46f1801e1c1c75f86c31d6616646b18eab05c62eec75a400f8e0e3afc3618eb30b32358c7558103003e00940ed800f01c2376437280df1d6e0d5c24484851d763ae47628ec1077e4b9c6ee400f8e0e3afc24086c31d6616646b18eab037e01ec02f8b710de21bcc972878b21fa003c20d480b8e0e3afc2408d631d5606fc5b8807b0d863acc2cc880a8dcb1c1c75f8d631d56040c00f802503b6038406f8489090a3b143728ec08d8700ac6ff86c31bb23adc709c2e504bd1b0e6ff8e131ac63aac0df807b0e0e3afc5b88e151d923ae41358ec71ba2164c3614e159bfe00acb4a4e138e0e3afc01584812d2a3b226b6c0fb1ad9381e6b18eab00f606fc0818b7125f937fe0b387071ac63aac00f802503b637fc1798e071c2311dc6ed4e079ac61c1c0b38dff05e6377c2c78d631d5606fc03d87071d7e2dc475c826b0d8637426ffd6dd2a5216a432b811a9bf70b9c1768eb71d6a376450940e581ca3aca6f6cd631d56007c01281db2216040475d938f06ae3aca6f4cb7108223ad403e8a3a8e0f358c215842d26ee374237cc6f920d5093e5f48eb284271c1c99a821306ae093a6efc01f004a076c07093449ac7076c987459f8b3e169c32e4b718056337c1668b711ac63b2412f8ddf1d56044c08a859c9bcb37440ab80ff1d5d377e01282cd003e076c6b18ec900562dc412f86151bb7037c6eac0ff01f63abc6b6c1571ba1358e5b882d51ac51a8e3518ec08b3b1674b694b71803e2dc47594ba18d622e84263854496e30b7c76481db09162dc2518c6b30ca2175212ac2e92689094e972906a83b7076c75b8253146237420edcec704a637440068eaf1ada3acc0da82d101da10b42198ebf1d7a165c1e9800b26c6076a129cec71ada3acc6ef825501d23abc0e68eab039e3aec6ea83570b2e48fc007825284ab377c6b68eb3036a095475f859700160b7475d81cf03b2376a6f1c56d0ba216aa6efcddf1d8a11fc6eacebf04ab10ac6ea41db817e35b4759859708fe095476281db03ba3aac1ab8eba9bc317447604ddf83b607446edceab02ae3aba6b6c1b51ada3abc00681cd039607440e78dd126ee3ab47628ebb00f63ae413382631d6e3ac407582d31bb535b66b681b502ae37540748eab1d7207640e981db04c6099c75d8ead1d8a3ac475b82d300f6376e01c842b1d7e11fc51d4dd981da03ac757800d1ba12f0e16a8bc29bab3b0c9bb8163039a3aba6e9c42b1d7d35b60728dd09ac73adc5f4c2671d712f0e3128306942b169424a842292e703f491047259d7a0f4c50a400d81ca003212bc2f32f7d)))) (q (q (ReplayFast.packedGroup 6 0x48ca4d6c239135939ce179827c9ce3391c208837a9cdf08bc7fb435d86ba39da736d0d5206a055c7424e6b8a72145c28981d50ca61aea734c0df0a6e186428b85130132194c32b95710d764a642ee4e659cc6037c29c97589cc714dc9f24e618122493c1594e5d8c26147c2ee85e50e55396e25784fe9cb3113409f84c7026e015c02789429cab13c46134e538bb617546ffc2ef0c411c962fa8724920b37fc4828ece9c9f03f41044e4d853e08a2725d0b52012055c72b4e4785e2097a386c16903ce0e1c965870d2e7d391608f95829c73158476f4e079c0e1ada719d2bd06b538be33a8e2b8cbe4d62714c39d1c0e55c22c6c5e10b19389e1c78a2e8aff08bc3e2874b2f5a15fa712c4f32059388633296089c3f1994b064e1da53a0f2a19cd0f122260d5c800422384460ce270bc31d079d38560d786b103ba0bd424b854503020ec26f3c15702b2379a231c57b08c5384634085330c3a1aca703c3c9078e4f6435a4373902a1d7c3d5963306e537fe04489051ffa0aac80b4dfb81120a9c4354df3803200ac09b4ded85e2458a6f4c0c923893796096812725a937861a593709bbf03dc76d4ddb8d021ada323c6470d6d110623d84409bb306bc02781ac9bab015402881b08e131c248b34dd38bd6359a6e8c10b031535b602794ea9ac7042c0e5818a99c703c466fc04f01593056ae2834e97d35a2c58547b78a421eda5ddc5df0bca0c925cccc15183250445914b938a625a825b8c5e322d92c0601782a105de50ea532c44d2795284e2dd83aa935b15a42c549798bca0a6416449778c0e1ad24bac38703ce3f8a4b6c5df2ebe5ae4607917292d35bb4aa4856911ee56ba4aed4ff257652d2494c6050aa11826305860892375a641a946038c064b4248cc1e72565245631e915e901719cc62a48019002048409189909003273c08f8ac08f1f1e3c3f7c4f12f2d1fae2788c208f6b021c24793d48427084c7958f0b054a3c7a3c7cc6309de30923c5c1d72bd51d960eb92468e5339fc3948f5d02c2382a394c15b02aa37ca393c31b078d068667181a08e4b16d42b0971685af0b5c5094715928e24a2383c3292dc91bc620184e88d4717cc7eb45278ca6195434087070d861bc459c86a30b1e314438a8ac902623f442718527047a2942293c4eb205a1ff43bb87f1248204c41a78919122a0d845e39469296a2074b2a84830a4e0b5407682ff0f651c5659c86532b761bc2383c6f116721a8c48b866f0ca21954329891b17160cb41c78707023a04c40978ac91e2613ac27083fb2d1a50cc8b2825b04561d24114932f0dcd1c1e337865309c6139c2758427205a49143f885f30eaa550237cc5e50ba91bc63788c5d28aa08ac59c86a30df22f1c1c5866f048a2b2419492f90e9a1bee0ac90b28df31bc462e8b390cbe19549688ac90deb0ca438a94548de708aca2a46f18cde57e43f9963525591b9607692dc8dbf138c21884e68d87415cb348f292b391a8e3408c648a574c3cb6e441983ba150a20ac5e50532176a182c1332a8a01ba170c44d27e10a260e594bb2d5a042cab0425585ea4f7a129c139120d093e03284352d19066e0cd97688427084c8bc82a92221084e15582a72205076e0ea96c0838b0ba48d441b98c4212442ed414788d202c2072c44700ff178c28f40079ac63aac6ea800680df0cbc1a9400d89da2ee2003c00d1ba2358c9bb8dd3000e076c03780bd02960392037c00d1ba201fc6ec806f1d660b44580841481cb01fc0378eb305a237640728ec90902084a072c07f00de3acc168800d1ba23b1c2cb88011d82174475a86c525e61b542fb937708623af2002c05d0009038601c80710daa4ce4144406f81c20bac75a82f31d9201fc6ec8ec70c4a25b40378eb081c301a40ed93031d8203940708ebe81cb01a40ed848701c9038603481db01c23b1424480e592f2037a070c0691d8e01fc0068dd103b6007406f848b1d92164c16a8969100102d6167830480ff3adc763824f00fe00740ed85950b2e3b2475f82e9276501fe0068dd1016a019c034806b00fe3acc75f8eb904da3ac4107803900e21b543c092f3277202fc20c40b5849e0384764800d1ba2076c16f80e527223ad405a86c525e61b540a38ebf090210520a3c00d1ba201c401d8d631d7a109c9bb40e585be00740068dd103b6037423b80e5082a1f5c75f40e5801a02d2070c01d03b6002a006ca6512ea3b1c0a38ec9003a019407d81db01c2121c06f8eb101ca3b1c31282cd1bb200347578595041e4ee48c99335054a1d0475a87f705da3aea0a3cec7003a019407d81db01c2121c06f8dd905f2003475782ef05ea3aec1da89750e4d038607d8ec7003a0034757806503b63afc07081471d92122c06f82f305de0bd47598eb51d761b1499a874128962e4a0a3cebf1d8e18944ba84330e49038607d8ec7003a01940ed85970b263acc76482f3268902d66e88d6300ff03a47578dd91d6e076c75c83c5265a4dda02fc5e50595003e50a82788017040412a400799be00b43838ebf001e3ab408b8119000e11dc240847f08f23b247628ec10a22115c2e6865d0d56128ca1e40079ac63aac00f802503b6017c762800700163b2424b8dda80171c1c75f82e11d66166402f8ec5000e03846b18eab16e2007c012800b03721bb4757400785c23acc3838ebf1ac63aac5b8807f016a) (q (ReplayFast.packedGroup 6 0xebc032815b1d1e3a0449a47cd80d601a403380651d3a056c80647cb81aa034c1d7858f01ae1884469806b0b6a25bc43c88a70cee0ca41c58e330b2a210a3bac43d1f6603542c780d70c4201ac034806700ca18b481b900d02c638642cb8e048c5b05640ab8e5e887b242c41d88d301aa0314033806512aa10f43e581f1122e12bc19288e11c1110f6032806b099610e41f785610b1e01a421e8279047a0da221ec2f9062e25ac3ba843d0c591f2e4aa856100ca234c03487cb04f20be474283bc8f972554428806500d6132c21c83ef11a6034c062802104565c9c1a585810f961f343de8777283a25ac25789170412154c824c06700ca243470081551bdd242e41d890b125d40de035806900ce404481b90489217242c495806500d610e420280c501ae12dca8486511f66234c26580d500d20d94bba832504f208ac430893525622242485c06b00ca10e4203883b095e3b5c06980c50412245c469806b00d2242c0f884ef21713b5e76b92a29f0b48348ab88438b2e47fa41dcf97123a3e14495806b00ca10e420388d30ce616e434487f90d9a48d406a80c500d259ec192884304f213c411582451de620ea7c2c8d301a6031403584af122e082427981f121ba3e1285cd0b921bb43742cb90ea9f4b0e1cb5d92329cbf01a40328fa51cbd4b463a98ee0a59701ac034942ea5831584a1a494f8b72253a3bac5bb0b6a258a1ddc77507754ac62fa895ca53b08ac0374947848a09ea42bc5570f81132e94e92c1128e24bc03380650026007c265813b0e5213ac958952f10ad4ac603380650026007c265813b0e5213ac91d87f30e96585c430494791f64b04033806525861ca44a3811d11222184469806900ca4ac2961c4f709793d9e7b3902ea58319b434e80d5018a01a40328bbb04f94afe27888faa57b04c427392bb8cb60d3a475c06700ca23aa958d34329314a8627e84bca53b234c06a80d3018a01a4033806511de0ebc34b8917112208240f88e4b06ba0d5c7f6414d80d601a433f814ca52701ac03493c0a5130e1403480672f1d49862038f08a4bf16e4715525996e2195c83852558ac216d42be524f83f659f2921c65b230648fe14f8380a46f015cae4521b8bca421c84d4e29873a562c71452038cea22428f3d6e31c0d477e7ad931128e14716202955e82330464ad84fa18ca613ec7d051b581065212862d59b15913c061528f00a11f1acc1d8450d8a1a123c1f44f2ba18a3cac0cb908ea35b19843318c40a35313dc2745053a472139a825c41f2a51411e829904708f6412a829c47f08f2414a022c4cf008a0fda8c5c65d2307131c2628030a2f31ad42a2516d8d6e3a242ae5167882a124479f516385f221c28afc0c7019214bc1d386b8a2a748f463a5131994a32ec579948b189944962f28575052e175a888c15b21d9443e20885d6a20701c47988037000d440614c91609c7f061c08dc4c70235289e0429152841f083c51349b381d638fc2fb49ab81c6518a4cbc997135626ca87ec39d06f543d691d924329694356032804b2f013ede2ef86349f5f001c7d782a71f6d43365368a7714f61f0c53945c98cae172428c50a7964e13c45a05099897e131c09b47e38fc6001a841ccb9197616d46594ca7989e13bc6535073875256048e3506d94e629dc2da8a6ca0d71ad49ec86b6a0730f1cb7483cea0530a647eb50178cb61304261962f1fa13ffe1f894e91dbd3ff699093e89fc3195432c85aa9fbf032c06d82029fbb0a5c1144fc1898604d27dec3871c6738cc1dc4fab82d21d761c3875d1ef51e9609187a49f47197c92a4f978cbe543a488c6130a3d15363dc876f03e24b04488854c9f27124422b4f7d82d23df27c8c1cf0c8d37ae0ac8dea958b0204161438987124aca4e9c3b926b64afa43ac87513a6047c5624f8d85025ae27c5c3292e09265e4d589969f0f08d411f8030935726ac4e0838f13313e0ebab82030ab93e060f096ce8f4b1e94a154e8d89763a3254dd7a70242047c5614a7d87160e2453e4a8f951e2a6a3e9d1550fa646327bed29326953dee1c3973e93570e241c389aa9ef3047c7468645256d3dd619595c09ee33e4cb818ff89edf07b4b214f6b95ba26340f68aa09ec7328ca3789fe95fb2bf419f493f832a5a9249dc93b127d3d861c4970a822f045c0c74f5f8cea19c45a14e5d8ada3972744c0ff1d113af60f88ebc8c07091430142d985b202327aec1d127e53ba677488fe9bbf01946ef41c5820207127acc1cd26593d5ebce97aa9e6b0334bca4f31806a5d6a78fc48523153c2e2ef8fa29d9b00a47664ce38352338a6b1c1a31ac53c262f091309df7177cbaf419183a60642354d2590d513bd62ef969c9de7199491b47cf8cca1f3a774d0e91f553b46075871c95ef0b3c57b4ecf802e3f7a71ec1551c793b3600a95a49d9314e4a904ec7925a09f2762c65f0cca2b6a3c5c5110f153b0e09a813900ae466a760c05500624dc412584012e213afe097812925a93af6b52935b1c493aeeb8a86869d731d641ad4eb7863a3ad60fd83ce9d6717c41bc94d12b013ac63398f6c9d5f07c47bd46a183a21a82756c4f31ed93aae0f884ef0a993a86084811509c53a6e92f90809d3316ecae84e978bea0eaa3edc6a70fb618aa749c5f52c813a3633196f49d13122c12a4e8789f2475a742d5f90edd39f63b097010fa6) (ReplayFast.packedGroup 6 0x4c11b962f0ae6462a19cc78b0ba90b06ae195f90fb905be1d1861b0d690536a0e87732b8505162b9971e82870a0435140d78bbe3f2206ad5710ca651d428940d38a5e1572062cf5b25c2510a047c013135901ae3098f9c80d35b1c0d940678396068c101406587fe1382011cce3035204d409c810f0eb5007e009812d2d35004e0a68013003e004c0a691d72542004a00fc3632e4605340098367002608ac00f92a1004650c449a4023829a004c47389252e0e5c94495891d004316d4300401f8026475c0a6401380d6004c0698023003e103c01092b908d9007e0a6801301a6007c010813b06c201a403289468043053404782c10626031400980672b1e019c010806b011e06cc239869c80cf0084069814d011e07fc03390a509fe1f12033c14d00ce023a010c08f029a19b4010806783fe12f2010c0130cda0b040a68313004219a4125806900ca019c1df827a80cf019403380d5122e33dc69b835711190356034806502dd01ae069814d011e0b0418f80d700d601a4032801f002603541b083c504da04ec21c84eb028656642f681b3105a4cdc34e8067028a0d5c0b7cd2f02ae331a0a2c14d058203541e283bf0026034c00f8361027601940a1808f0366035c99b869d1a6e340c0ae8ccc80cf019c0328d1119ea057466041438582035400980d3003e05341b0813b011e0c4c06284a3015e5b4206ac06b00d2019c032881f1d4a0ce421c80d520564024819859702865bec0358067205601a480490330b2e019470580d3011e053427f81ff282e15547f685c70b8a1eec82380e9203206f416b4143858216144b140d580d6019440f843909d60534301806908ce3a0c73c8e7b1cae165c1e9882d00ca01a472b806b1cf6023c0c982c1029a0c4c06a802106ae050c0a284171cee1e0c3c492f125ca1b1473382a125160dac0b78e2288cf01ac03282c1103e0534336808f063e01a40338153108a392c8a291431f3e07fc7cd803b0d3a5664787846701c61c248a34845829a207c301806500d60b0421c84eb02ae20b40a1866d011e0c7c4229081270a5662422c2c1103e19b4047814d0626031401083c311d645ec869803b07a6165c20b878300c242f4945938512c120b6160814d063e0be4456889d114e16eca294339829a023c160831307660354034806700ca00841aa86bd200243c472482a102ae43dc85783c30346444c19c93db20f1207e00980d3003e04ec04782c1029a0c4c18f806900ca008413d824b120207fc45c40d3829a023c160831301ae034c062881f105a4af496184bd09c2466c0ff97b70a8a128c4b0957b210920b640f814d00d601941b092c30871207e203892f05820be4901881f271616ec48e408f85820534189808f1089207e0a682c1063e24aa047c89110c201a40a682c10026007c047813500ca031418980ab103e001c41688e910ba09ea416c0911059224603388610026007c047813500ca4b0c39448898b765dea430c92f029a480c16083c50026007c04781351122019c032882d10c21c1c08f890490bb0b040a6831300260084125885d28ed023e49782c1029a0d84047835500d201ac1a7823104564294901858512020f0c8ea9289113a4ef4451487385be26aa047c92f003e004c09b814d06c221cc27582c1029a0c7c034806700ca1c54448892b0786023c48e85bb2f1d21ce9018f6c90db0f4c51447c580d6019421c846d2ce51616122814d063e1f142c2894f0f8b16dc2dd895e8b0b053418f824512a10b06497806500d209e44b58585258612f447d92030946004c4b5801f258604ec275814d018a21b4b6880af05821a7432487c490db4ab43f9879f103e134c32288612dca20b23e2c4eb24064ab43f987c5094612bc4b5822b00d601a434e864b0cd216bc44490b310da21ccbde92309113222444e8f251145161625e806b00ca10e403482790046004c2518e05081e19a42c24e0580d6019421c806904f2008433584072cf25c9a4b7c5e3282d25ae0a6806900ca0d8413e48d391a60d3a4b3c1231e25256641d8352908704c4421495591a60d4a48bc15702a232fa485c11f2591023e0358065011d0ace04882b2920b24346f5904891c30cbc87e48d38cb6138a43cc13109cd21467188feb02b6430a1c8c3911e0e056c482462daeaa13e4a0944cb8cd2178434e443d8a02115a0a6c14d087a24920a6c14d10a2053431684ca90a313ac75848439fa220ee32d84e68f9b19944044775815e06aa316c92f06ca4a8221ec4cb0c5a12f41b2843d125d18b621e814d09fa24ba313c23d1fa110f60a684eb087a43a43ba443d89d6234c313868122ea10f448e462780d201ac2d685f3112243d449a443d89d601a403585ad0be624ac2dd868d0ff21b342dd8626829b10f43169059029a24bc495806900d616b42f980650eea24d47408439257e284c203891c8eeb1dd449a47cb848a51523bac06900d616b42f988d321ea224221ec43d124918b621e862d21d22492316c43d099618b43ba92cb12cd1dd62578917087a4b2c469896309e607c4a118e248c5b12bc1b284bc887b10f431684af1dad18b621e8fb31216163c46980d701aa034c310877512b2254444e83af07163ff4316900a8eeb1dd421e8fb301aa163c06b862109961f341b287ca8f9b3ecc034806725261f3441d90150b32418241dc0d501a6))) (q (ReplayFast.packedGroup 6 0x4a4e1c59292a77f048400353b5a31605ec2978646a76704e400353b1a6be5b423aac7490eaa304a9d5c3ef104d4ea600e895ea1eb03fc83c46e5a4761ff43bb90f5090652f4b2a81bd0dc94e9e33a8716a74b39e403753a3a07216aa9cdd731272b03bc0d9539381960c929c8d2b32ce94e3e7eb81490c32115a9c4d681026d4dee27b8ee326ba1304261936c8b63048c27885b0a6ef56dc622536d848e08e40185365879228a42ae5363821e5b0a9aec58b0cae13829adc0c901ba12da9a8c2ff24a11ea69fe87a9096d2fee2768bfa801b00345e349eb83ce27aa9a5d4f5058d1c9eb7f8e890e4d4d2632f92b2a68b13c460f4175820a05d29a1c3170d7d4cde1fd8eb0a647005c057532183ea05ec4b0413f897e04fa98fc9630cb94c6e33584bf0cb94c6624f84b301bd399e98a8e66a5d704cc97553178a86075c28c4ebf8cae3afc2715315aeca138a983c4f1156d4c0e2798c64a4ff12fc93f53018242245297ec3fb00614be6085818ea5ef13cc63052eb825600c2973d35124f24d9a972c55d0a6a25aa96cc967296e2e521add2af24ba20541ad411b82fe046a377c4970ddd4b5e0948030a4ff19acaa2927ea5ab04a482952cba05a1ff43bb92450c4a0eda530d39714c14b0e17f96cc9c2f080470b52bf821604da2a9c1e90aa523c60f394f28f131e244784373871e5b84290816906e54ae630290a8a5635e34b2d92a1839e4b641025293a566078494950178682405a93bc131068249da949d6150ab9259e2788966842b08543ae851d02ce510a93bd01709c53c5e189935286e30cb433881231e2d0d6e31286a685af0e3c196867121ea48ec9bc87f30fe21ff493b81bd0ebe1d543bb848306e20d6c9b380ed05ad0a3617f828c9d3707fc21f8e9b2f6d436630a861701bd147e7af8f6c891b1854872848d0a3d40ee81d8e8b02ae4362475d2e128a1068604881a0828b181c2ef814512ed0ce630385df12ee4f9c32a865106720df20a2c8eb028942fe1f7811d2ad5238647090be9f073b242978f82a513258c2715061a0c21aca924c4bf21c65cb429794bea4875d84761424989ce256426184c1049208ec018523986120c5406f520da7ee1ae2901c1790615479e1e19058a36b0a1c7ea518bad56491c29a86b680d301a40d8518388e25b428bdc535248e45d689081aea2db14cc29a839f1d0143de39e90f6a2af04c4b5651278cd659e2889ce092185442e97097349ce70ba473950ff8b7657d287bca652756037a874c1d52b21437624486b8a1830404ab650bf873a0d84144977d2af6225418e8204a02b0c7480a50bd8402037a85cd7b70a6a26aa470c28901ab14bc06a4289873a5144470832f06c25df4abd91cf061a0a22857c0f30161004e0099242a0a7004c8294a278026289a83cc013236941ce00991e6a0d7004c8c550698026460a714c0131c514186009916ca02f004c80b5059802641aa7c3c0131f0d412600990729d7f004c75f4e8980263a2274dc0131d3539960098e649c0f004c7034eb380263aca760c0131d810c3e009830e9237004c48d47b580261ed281cc01325a937960098de49c3b004c70e46098026182281bc01326052cd60098b34a033004cada400b8026002a12ac01304a91bbe00986ee8ad3004c2b4501580264ec2806c0132eb1402e009973ca003004cb884fed80265d727f5c0132b450c2e009830a9fab004cb714fc980265ba27cdc0132dd53c96009930092d3004c4b44f1380265afa76dc0132d253b5e00990fe9d6b004c8934eb180265a32752c0132d3112ae00984aa9d3b004cb484e81802641a273dc013297139e6009962e9cd7004cac04e6980265102733c0132789397e00994ca91ef004c47b4e4980263b6a718c0132721388e00993489c17004c9d44e0580264f8a669c01319a529960098fd48ddb004c37646c180261b02518c013218128a6009910a935b004c9e349ab80264ed206fc01301bd25ae00992488063004c0184963802648e24afc5eb1dd125462ef8ee88bd337d429786a2895b161479f42278026181c796844d14ca089c7358293095a39a2113c5e90c0e11345328b71044e19441768976929f181c9f386b30ca6194428a92991e15251e336918e8c07181c29784670c064f9c3298f0b25325cb2397c2ff0e5d026604c8516926b004c05492732dee4c040d8492fa0c65882413c827281124ae00986811c225d62492d0bf28f9247632a8659066225dc3968f0a922f17a4a0b49058bc65e12480c5f101520b2247dd0631c5523ae176822711225d0a0a2d3cb028a3c2a474c0130bbe181c06b8f2d14621754885865112ed22e618b80d6915b004c70383a123ce0c2c75a48a7823a078404481aa9147211cbbf889d981e3972448c65307d214349f2488d8b961a72430c01323ce0c7481c485d8ada184c2ee48578b8e1a72422c68125d520b61f897ae86ef004cb979071089a177c1bb85d9095a430240fc2992a9610523e2c7c506ee5cba3e2c5e3089a0b842ec856d06dd1dce83897730cae1dca3c4c85721c51a8e00981810d46415c09692428ee7113417097470a2d1cfe00991832e1e00c2351c06f065e0604bb98dd5213656c2301c52f0cae194428985cd08cd18062e386b88bdb19742c2c0130e7d12f6009852f1de245b423344738c261542233c52f0d65105e009965687ff) (q (ReplayFast.packedGroup 6 0x327aadac361069a1954962836104f60c347ec86bd069a0cc418982a10cb25b8427f95b5087210842d296e3a6764ff2b70c361061a3f641a683310666196432d87912b024f6c20f952907da122c22593fcadb7196432a86190d66123c2ee56d78fba57e46355587ab0e0d8a7bec9f5190e2e7c7be8b5aab0f4eb4b224fd9869a09ec198825e9ee34ca494696449d4f3f64ac38ea69ed33dc40ae8f689bcf3b646f38ef88c6718cc13f56d3ae063862b67cd6328a15b3632d84c125d60d4ab5dd5a50b8a16b2b4ad7490bb94c2698483c6ad0747ac81791dd23de4794b5d9092a02707e41e747278e4e404a95dd695079940d694683cea0573a94b4144e5a5761392769c269046121ceb6396cd02b640ac769887320695b3679991dd10e647bab63d14902b64022b60d6c10b2a165c8f156c1a28a164c8a74e6d9cda51e472556bf84ba037c1e384511cba4ca2b5dc5991bb95aa60dc85d691d74c4447556a785de0a82b4ec5d70bb2021c2c2436386c60f3a818d0eb1d4e055c82d472791161c9a1abd1d320620d5c8a5569b805a006c09b5699a0460d52b4ac0c901b20812b49c27d2d23391c1e352a1879e4a841e3568d89121572b00d60118c15a2632c83ecad074bac1a7567da6223d6c35b5601ac0231da994c0dd26514ebe0ee93af083159ce07f84b684170d341a78055041547ce8f1914f0b2e47caadad5b506a959a60908fff8b6a15847ff537b880e4deab33c9f302d232127b0c403216d18de31b8ef6927f3d8449f9164acb70bcc35a552d84560a12596d52d1659595e7af86888afb15f427456538c821352990c5652641412678990490061246e06180cf064908ee11d891aac9b0e0443f8dd0a5df14440eb92eeac8746a4aaf823b12a911262248518855b1af4a33822b055926860f389a0ac83079ca634bb3977e24945d94569825e04a42b4504982fa43a48245635aa9a3bdab19c1291f0d334e6f48cd28eeb4c3c9708739018e07343ba4879a02e21e2b17c723261e044cb5456159372433a4d0c9a11331531e4de81f113d926e64dc81e7298e2f6aa87d3c71ded4fee1a093faa36b0e748da46a391e61a8a9efc34127bd4d8e26e93629ebb03fc7ae51ad8cbe46b2995c6652a1d0706a0681c0922b017499546378c6e2452127c04d049d583601d87088e0f19d43834dfb85f237ea3a1c0ed0e8558262f297c2abd71fac638546385be518aa8fc6652a3d3faeac58feaaba71ce488549b9937207c44f449a183e22682ae4c11f134557064eb84ed139156d602b9022ab5f1ce43918333069d56a62788b80ab4b0fb432985ae9bb7376caba896aaa7f21fca9f55a380ae103a98fca6503593a76340931e9cd310241fd89030cda4f6c74e84dd1cd1567632d84c3098239e41a8559baabe3b8aaccd0bb2b231a14ac7ce2f214d0296052805aa63f40e498f558d846e090c1a59288ab0f054c82d5581a5d639e41aa4e0b874a0e8c7054ddb874a3ca46ed4f919f221adaab6ce2f281555ae342878f2175105e1b0865b0986130420b55658ca63b8aab0d0bb1c5613ccab9457d87de15f2aafc40907f64bac4b1882a8afb197c4048e2b0f8e18ec33a857d1675552e7af8e2aaa8307fcb68810b035d046632e968102314bf65d185b71739210e20f82308c4f189c42189030662102497e552f8d0a429a980c65f26021c5a4bed41d12f94c86340906a996f031c9904cb1996216dc65b55238302471aa90c4f724ed4a1e32c8331066623dcae942bd857a4a1aa8ac4312f6d21861b08860a9eb40e498d54ed97ca16dc5f54ea19d421c8a9e4d063279153ae97b8f6c90c31a047088860a7933ab45aa49f1a79216e44f854e989e2308aa68c39d1bb5502ea0584ed164d532e1cb93b6993b325c2db8c9ca79327e42db89f29577554c52b477f8efe4f2455d477f89da2ada008c0110efe0fdaa5fcb590b6e2d7aa5dd4ff16614dde2db9376925712742588fd5125614d4b77896aa1a316ec86850618912122c847461f89ee007434090610a6a25ac30f96ef05e251b42d68657084a3b8a637cc6f0b6e31a2a5cc4f318b952663ad84c11e7547ee2dc8c688d2b47ec745920922463d0490080390b261a52a44c01d0ca615c44b1548586d209f273bd02702b639daa3ecb310b762cb2a3dc43704f951be51486b2a8db16b4a3985ab084a599aa2bc40900aa13a2829c13500620fec82954538b6e24daa27d55718b9511ea28946702f20a7406f54418cea50f63398b56a10f421c1bd5439ab5213b46325433885a55926eec1071bb925260c289490a2e196c7944949830a146249bc937129150be1b48ec6a84b07d498c463d9eda18f433a86732b56509458f5429a78e3db2a12d53516ad4f1e33993c6a81713c4595540998aa148462f53fb86c24f7a9fbcb5d0b6e2d8a9f9cb530b6e2d429f2c7eb0b6e255a597cb5309da2cba71fc3371c7d4f8e18f93e184fe09f4a1c82f1078d4f7e09892bd069e4f6e20483fb1d494f569ec8243046e4f529ecc34d06aa04b475253d5803e3a941a7460f863e54741e781cf0762183c12e9720a79b032406380cb03f60ec470e53c5865219d492bc65f0d321d4c19e8579278a495a9e5c4210a794f262768ac8a78f19d459e53bf81224efa9e2c4b92b754d2e9a582c48a93200c92094690716152495953c3aca63db29e0c1d70a85) (ReplayFast.packedGroup 6 0x2cd6b00837518c11b0661c8c0919323ffc64f46a1886a09f2306c79107f2146c360812727f60d5c1a4824306c219b4473903909fe1e3c306844f0bda194c361853b0d4239d40f08b3518ea1a1c8e492270c4a48a259ac66f20aa149a350c59d2d964362306c3f9048608dc3c8851b024e0d5c1b086a10c191f5eaf285148d430f1c9d7873e8c1b146c9fd836111ce19b41fc8243046e0d243c881270d8213fc81c8357047a17b41e393290e5a141c80c930901b25aacb4a45078ca6107c59a83ed00ea141a2f6c41f262656e228dc3570f220fe41a4823704860d8433685ed026e043c085860d0fae1a0c6bc906b25420e042e9851b0d4239d226bc4d72c6935e629d85ed0c1a0fe41a48357048604dc08587d70f1e13fc1b08c8b0f1e50a23ebc3f9046e0d841b183c725425a4c9468ddf070118361fc82430bda04dc08583570f2209141b0866d11ce13fc30692a10f56042c087856d2e5e5a0447687d68c1b17b41b088e70f1e13fc29d860d19171a1c8f547d78fae2cd613e85a708711f5e03a90d928651bdeb0091ea8c1b17b41fc824506c2239c3c784ff23da43449e145ed8f220fe411b8361082e04acac083fb09c2183427d868302561e441fc84170692090c33685ec8c1b04ac3c883f9046e0d84ac083fb082e0d5c1219039083e0fb4950860d08aa0e6c1fc83490cda374444683808c1b0f3430686a10e7d1836b6783cc88a71b4c4fd8c471d1a322a20ec3f118950d5e3c883f9069208dc121866d04de0c3418e826108a6049c36083570b0a113c06f841d0c1a475c21c8b350016533a306c41d08a24fec1b084ff258a194c21883ec89af16ec2dc8c3d0d9e320a227c1790f550d5e3c883f908a61b0418e830d04de0d8415a95af06ae0f8438a4449898a05ec2248cb687c307d406f841d087240dc1f0800b0bb90d5e3c883f908a61b049fd831d061a0d8427f92c50ca60d5c26b958701be08cc227851889af07d4b5081dd2c890d5e1b083f908a64fec27f92c5048a239cad7826124fa135c30693ad0c5237341ab8b3d0b6a2cea314d60106ae2cfa306c3f927f613fc11e831d2e32183226bc36107f2114c9fd84ff258a49f4328865309d656bc15a87910d82049c130831d061a09bc08e8245047a08ac31480df083a135a314c36103ea1a9226bc2f92e3218349d680df248e11441f685dd07de17cc37b96010c5251143ee879f09ae307a37bd20b20be45ac85686f7234918360fa964503aa25822cdcc8b2856311a229c3f9061a1e443068e790216114c2cd87ab0fad1a9674190d302ae40ca2cdc4530c1a0d842cd88e71ee2108a2cdc3f9056a114c3c8860d1cf2042c0878361048a08dc121902b063a09bc08e822b0cda166c3528e591a5235e428d4e598842396425b46a58f1e13fc4028f3b07de1a92402c4210ada0d7a3dbcb7b0f6e39b43548a6d1cc227d2354c8050d5139b62da85bb13f6398453947b7ad2e27fc7308a768f570e6ca2846a98b7248ec5ab445387f21e443068361048a08dc121902b04de19b4229843908db11b4207445387f21e4422986a114525652229c3f9046e0d8412187910c1a40ac27f8e790216043c11e82451d9e098418e830d04de1eac1b5945107860e6c75a86a908a6146a354c8e70d521edc3dd8dcd9b9a37742da955718d93776a048c729b9b37342da8c5c9b9b502465047b7ac021eea354c00b206e1aa23d5c36107f208dc12187910c1a40ac27f92c50ca2239c7b89263056a5b8a354c7bb212e47848f48e6d1bba40ca352d1ad100a1a94354908322b25e8c7be46a9aa9a4ab2352d63522b24a14620460d87f209bc3c88349048619b40168137082e0fec30691d70c7318ac21c460d87f2090c016813709f61e4420b866d06921834315c41f07ce2daa306c02d026e0fec130831d0c1a1a0c83a857307d9183e63a96d70c55183601690390b5a56942458507889612da1fcc3610cda1af41aa834d0f22195432c833107f24354283831f2f1a09dc723860f0c1a412a283c36106aa0d3432a83310f220fe403a86bd0a0e18e47039073079e40d40d4805f0e5a5b6a343d55118f118e61b0850704ee18e41a683f906625a441b086bd04ee19b41aa834d0caa1964198879121aa01d4b5f81f5079d18e61b085070d7a4a822f3c21314b23d7c34387f30bce1a94aff8a508bcf57e4537450786c20d3432a83310f220fe403a86bd061a0c4c15086390a0e4fec1b0834d07f219b41aa86550cb20cc43c890d50bce1af41868313054209a403a92c5250e196cb5485e32b5e13fc3c786a90bba17cc93180db26520f247b381e10f5608cc28c47ab8f1e13fc99887ab27762d049e393f70f6e4fca3d5d1692342416c85586f7240d1aa622884b68a0f0d8435e834d06620c3418982a10caa1e441fc80750a0e18e6b6d90728a0f0d843c883f900e60d341aa902327b6196c2708361069a1954962879107f201cc1aa902327b60c4c9a0866d0cb20cc486a85e70d7a0c3415092870cb613ac21783ed08765aa422a85c50a763b4ca14908318ea591caa88507070a0f240f095fb1b9a483c89a857b1ef9141e3549327102a198431c87ab0a0e321a769d50f2d7a29622f3c41f1da50fe61b085e706c209fc1b0834d0f220c34ada93fb27b23f6432a92c5083e54a427f843907f25b8624593fcabf755442fa8cab2bf6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x248237cca25162e0bfc5b246c381b20f8476346c190665a1c58446a98d522712356c2450b191506a0680d1019a081c2a0835d0f76221c46088bf119d1aa65be8b23180a1c345da460fa3aa0a0c8e9460d8ac2155a2c1c5e5282d114e1978ea51602114a2abc6612649146e7678722882f177c77a85d4831f00b40c743e181b2031c19243618316471a144d2e126ea0df2010c02106c21e4414483e10a3642021f0c02106c21e4414483e1082e146e1cf83a112d5113ea9d917e882f155c29986190d710f861f0802106c21e4414488610cda0d5460686550cb20cc470390d5073e3f621f0c02106c21e441448e17005e00b400d860f026e0d3c32a83e087f316d453943e18ae600bc83984170c32114437c42898f220084a18836107f208dc11e83e127be4f5475b84ff0512105e7148e0720e61cb42c143e187f2090c1228791004250c41b0866d07c21954340834f082e13fc09b802d089e11b479d444f80ea09bc81a8fd5078d105e1fc823d00420d8412183e111c208dc3368791231e40ac44d84170d5a1cb441a84510f51105e1e4928d0f510f8601088e107f2090c122823d046e19b41b08791231e50c4703844f0e5a0f8427f841727120d3cb6d84530f51105e70383a1073e15cc2b68f3b1cf6103a1f0c23d046e0d8401087911c0e1cb41cf82430cda40ac20b83fb0ae60f3432e83492db642dc7ea88a3063a3b1a144c3e11c760a221f0ceb707c21ab4396851b1fa90f8675b83c9078e0c3413782b507c1160e30c851b88a220d226bc6610fce1f249188c7088a719641e68ea4889f01d4137903520e50ec665885b90b7632b21abcc190562280a055d601015616ec63642839b9a5802130d0d90b5902aeb0085bb289d008601084af050500861b083b102d60a0c70b8355048619b4b56834f06ae02ac32a92c5214a08dc3c8860f235a56bc75283330cb608ac4b784d7031e0084130844f070a1cb4866872918ea09bc8bb90a72bd631e433c85f525a5113e24e855684c308ac3068582831f1154b6c402189d6063c2c18021070a114ca0c8906804313ac11583c72b2a09840f0844f078e0be48d687b72f1e146c5b0802116b5160e7af91ad0b06078477b86ff0b761aa22c1d1ad04560f3c17c86c08aaf385c1e39595061a07e406f44d78cb2195470b841f0b5208c486c82612025113e62589ff191e1c3c5d443b185060ec41b0871f061a1e443368357089e25aa1d8c2830b061e441b083b104de0f1c1e781cf09ae0e644b544d78d860a0c1b08583076209bc1e38791079e08dc30782450d2e46b41c28243026e043c085811d09ae156428a8c7518f2200c3f692410f464fa4af5859a88a746b4275855718f214542298c7489af160c1158245050608dc3c8860f06c20ec413786c3079e1a5c1218137021e042c2ac85150c1a55342c18245050608dc3c8860f06c20ec413783cf03c2047426b86ffa1ae2eac5008c910e1e3132361c28306c2160c1d8826f078e0f3c70b879126520954a1943b18b06090c14182370f22183c09b810b06920ec41c087ab0d430a744b543b18b06090c14182370f22183c09b810b047a0d841a483b1078e0f3c39681cf287e0bc413e460dabd653a472a802126890ec6141879106c20c341d8860d26c90ec62c18283046e1e443078245047a0d841d882f90692082c2ad869709d646b411584a30d411b063db96348d431edc35243b18b060a0c1b0826105f209142758697076251ca307d55f082e3b8a2c1c28306c219b460686bd0cb6195432c83310a0a566c1ab938900e6160c1b0827e8b070a0c1b086bd0a0a160c30783c326c9183e1868505079218360fc896a8b070d8414186bd0a0a19b460686590cb60cc4acd865506ae4e24039830d05f23f641b086bd181a14149438655258a10ac2759529076317cc28f860e86af385c38f831321021c7c0ff869d275a07540d7847112c10a0e1b08357069e5ab432c8283203a547495881f5104a0ec2141c36107f2090c1ab96ad069e196411e82831d4a08dc2c1872d26520f343d4458386c20d5cad7834f0caa4b141fc858327be13fc35083c68b070d841ab834f07f208f414182431d4a1964b5682370b060a8430646a184de1ca2306c3cd078e565418e928d096d160e18692ba8a37324c60c8cb30b06313a224c53b19150f3622593f086c71b0465143578cda463c1fc823d05060d2412182370a360f341ab90690d850d5e1fc823d050608dc28d801f079a15cc30683491ce20d84ad7813106ae0914336844923ae4b141b196930d42194c0d1869d085e0fb437bc5cb070111263418f110f1e13fc29d811d0dee0f3c0f081a303521a741c085c723d61e3c27f88730dfd0f361fc823d050608dc28d801f0c1a0d5c1a4824306c219b43e1844920d21f5c11983cd06c64ebc34194fd0a251bfe3438dcd2cba1bfc3fd47c38cda0d841fc82370692146c1ab860d047a0a0c00f87c323ae1a0ca7e83c70e5a4ca46df88358ae6177237bc53b0ded1f0e1b0851b02620fe411e8283046e007c3068357023a091411584eb09fe4b141b19693078e194c328866f03c210d4217838526520fb46df843b28762cd43e1883518da513c40c4835993630cc63d944f10691f0e33087c306ea19849418ddc8f871f0c61d8c0b1ffe32823e1c7c318fa30d4a048834966b2cd43308663187d) (ReplayFast.packedGroup 6 0x9da1f2c28b005e4d841f28495083e498c13e842f24cd0f9614583e70382150424a83e50bca27121f2c28b005e4d841f2801b005a07042a084950cda107c341860f180a498c78880af04ee0d240344541810e0f8c9ea44758bc611d4b7b93d50ae6141e58083cc851725bc283854105164b1432a8651239e0d3411b84168c1f144c28c849727810a2e2a080210a0e07041458c0d047a1d9c307843524cd3036b9185408517571414595e30cda0fb432e816d27a9301606480cb0c412cd632d865907da022c9ea45418b06150245fc573082d18be2b795a48a831504336862e8a83150445f84330c5122fe01081c10cda10e4307935f0916071425b8b0904fe030c07f85a327aa4c4c1a481b28c53122c602460f9ce618849c98ec68a8307049ef84fe8a0f160c0e0808727aa0f7495e84910b9a00843368541069a0914a7e860f24ce1a0c0e286050a0d183e00d8775045600bc27f867f0c52183a417cb35105d18a6305825f038a51ea307c4910752188406c82f308aa150c30783a9127624dc45f86288a83070404393d507ba12443368541180a18be317869c980b12dc03a84388a8319540e0808727aa0f7495e854097d308248864be18cf21a9c75c8816966b2fa41c7968b16d92c8e7948542961316b4524c1c504f9280e0808324938b107c7294997a24647dc2bd920691c32e7c6578be7196659fc655470faf36312a352c27f1c2609ea2e7c651082d0d5e2f193f12d4e1752172d427031e56020e0c0210382173c172832f0d7a5ab41448243257e1c3c1be83811e5212bc010832f239e1af412196ad026e538c14081cf070a091408e88e109461a5c8d6822b06ae1a9438a8265085a31d44cb971d272e59d24cbd1ad132d1a9634b91ad18ea13ac11583570d4a233c4198265085e53da1abc35714f5265e46794f710651a9652c8357119e494431286a491c31af41c2832f239e091434b80211ebe3db4b8e9675116b53a487f934490c3321461f949513e50b962e786970b06173c25782e48df35c74af0967485cb0b94122851b004207041158873235a0ea445a886104de099437c9675204e056495946f987523d9c8db851f0df122d60e0802105ca08ac1228873235a13ac45a851f04ca10bc957881518f2233c2f985ad18ea4fa463848b580420b9411582450382173c43983a90ab622d2469cc79119f591c96948739276248443988cbacea429c1c58e5490e7588cba943b18762420a430ce7723a120ee49d8921269a24da172c02103825a6403980150b9e09fc13d83e105ca25aa361c5bb2ea518ce10388608b9f20ec2e78633048608f401081c10cda21cc387918f0d86499a141d1ed050647aa361c0210d8523066228a49245e2ef2439c5cf182a20ec2e78633038219b48c78243026e043c95f8021048a08f44399266917f15842da855690e70ea411586c310e61f5c29d860e8d8710dc3614873927624dc2b085570b6a5d4a41dc7670b9d174e21782308b9f20ec19781c10c66090cb5692bf10e60e04010870f1e52036c1448df506d608dc103866d117e39c427f878f040e1c5495f969b0d06108c86a85cf0ba65a0c8a448bf8c0a13fca198714916b0d7410583491f7120ee319823d00420ea41228207038220ec28d87150f1e09bc13296851ece2c2a439c873065e18cc12181c12d5a04dc010870f03060df41c2823d25b609143c784ff235a081c8f688b518ea433c45e89bf272e260245ec1e903ce2f8245ac207116a16ecb0a48b5840e433c7999093032e531a439c8730c660994137823d00420ea4122822b040e070441d851b0f1e3d9cb428b15162e588c5884873804218cc122823d040e20ec28d87148c6707041aa834d0c665a62430c661137234d241dc1c109fd20ce9578809102a4a9c9f4859a8c6701cc01082070e721c5432a8541a58a13fa0e0c633046e090c0e087bb284e034406684f711a600842a080750f87080cb6a47bb92c6566a2a0c697069213dc2a080c3019a0074a0682030d491c7e8c691b9054e3d0a31cd0c702b2409a315c93b28a624822a0c66d25d6258c1fd863889cb16143028b6a8383251c01082070c66090c12282370c56150403a826503820d3c09584e51bea4bac4b1806507f6466caea836089cb00843198243046e0ea42728963003a475444388bc89cb00841d48633047a0914103862b0a8209940e0834f04de4d0411b84e5010600748ea89971266221c79588cb05fe22d2272d2eb07f613820e0c22b065e0d241d484e507de4f6c00e92850381150631586330042150438f834e8f6f031caea471f8256081c39187148a830cbc1a4854127b61392315c4370c551bfe2b9826116d518ae38f834f09be136c095802109f618cc11b866d0dfe37d497593850c5615cc3d5c3ed090a115425b80c706c11bfe38f834f09b6008427d84eb0c66091411b866d0a824bac9c283a90e72081c9ff818f06ba081c49086ff01561eea38fc021065e1c7c9ed84350a811c7e3198349107518ce1a6871f0c664f6c2f287de8c670d3432d863309c11c7e1a683310cb6008438f8ee32b36030c06784af064a10cc13f471f869a18cc35e80210caa581c1d4966d27b6007438f91d48f2316ec97b471faac224822a0c3a9284e1502319c5830cda10dc319827f0202008413d827f05ca0c92387c32f2d5a4afc8e346ffa176)) (q (ReplayFast.packedGroup 6 0x9748d6969b12d6232c938865d0cde3db463c87ab2a762c22465c1850dee252244ac5a700520d1c144883b1bea0d2c1b280210cda107c192842b04f2096c12e859f07ce25ac93891ad112a0e140e78c1911965c74b3a95e1166b4d142dd94e89197147c59a88ca983340c4b8e96752bea3056a748c74977746b492e8bcc966b46b408e84b9161345fc3d5c9d1166623c45e045a7907637d40148347069615b41b280210cda0c9413c825b0b4e10e427f812b09b64bac9c287aa8e3f3a3c0ab903e8b4f0c9410382891bea15b4336841f0856169c975878f235a4e24027851f0e3d29862c28b6a9427079c7fe444d8c2e1854532966086af0ccc19886590e7a0d5c226859a916f15b412d8fdc864b040484695bf064920d653688b71069232e53d8cbb17ea0bfc88948b7a9b62f9a443c25b1c9920ee1978df50ada08f435f8f3f05320c5443f90d8906b32bc9cb8be69067168c407c80f04f1168e2b6825b0e56168c76b85dc901f07142d644819ea243ac8e59217226648ac0dd83b505a6120440747e5aba231b23e9c66125662f323b3c66129e51c7e7288de722260aac5128981147223c453d45ed9ed25b4c6fe459b8ade014c034458d9bea4bac9d2454180321a9223acbdb14c2325a229c82f235a147c46943e782661eea1edd6b506490d767b68920837306e412c82288507567427342318e3e1f4a0e0c9f5195e29b45f381e705fe1f92067c6632c7900a6336918f0051022e1ae8068805300a4197866d038237d49ea82830d2e08c434194fd00421af4b5696650486473c251808b06fa0dec0bc86a08117598c1ed80af138900a614186970382022c1a78131069a091411591cf00420ea4118828300524f5404280810186033c00e84a3064a20ec3b383e68053049c3418131069a09148d68021023a090c115866d00524c4ca7e83ff08ea1d9c3f688030fce1e8c92087c911c2114caf5946b18e9114e63a946b0b35022e0e082310cb2022c9ea801b0b1a17b419883330e7e08c432c808b03824f5400d823d08a60d2414185410ab206ca2a0c2bd015e03bc2a0458d8caa4b142c646f98ab645d22c6c1c10462196404593d50df216342f083dd0f5b17542458e528df30704118865901164f5419886a50df21154219842d16691be60e082830462128cb47802106aa19b4b3c91ad0ece248437c8921235a04741d48c7523aa20cc1d847678c7a105c31cd5eb29d239542fa885e8bdb0d2411e856f866601a422995b106bb02bc0639246846300840e0828304620cbcb5696650d7a090c8e78df527aa0d74a1d841f0b5a0a2c12e851a8a1358dc28487ad254e134c612435d80420a0c0e082310d7a0cbc8e796ad2cca37d49ea82430ade128c1ae841f05150d7639c835c8adf185c1c2851b86fa05e44b5435d86fa0d740bc807521b10a2eb319629015e52c2118c02105061d9c0e083a90462473c1a78fad02620a2c9ea80850102030c067801d09460c9428d89210e3e214a28dc01d075247547af801d110e1b0449d88cb124a22da1f3c71f14b10a2e20f8029038208c41a78131239e0d347d6851b00420ea41418767051609942d686150c2e299421b83e6851708c41a691cf004219b41458b090e5615bc2f684390b4618e2145c2830ab60a2a31cc3dd10690a2e1188fad239e0d3428d8021075220bc1ae423186620a0c3b381c1004208c49ea808301020d0439e81af06920a2c06780c30ea21ebc9b0832504ed0a2e00e80d1019e030c0438081010a0ea4a948fd30f5e2eec10989332e3a156c9034231883e0a2c14181c106aa08c4132952905e600a419987230c2a2994483428b883e54a411882f3038204c401483330e4600841d482830ece1854532828b07cf0f9c20b863890bf53a49a28a131ca9105e465892087cf0ea441791d0851754a4145866d086a2e8420b428b804208c41a482832a520bcc336827f09622eec34e4283928e07041458df527aa1af4122915710be0f9c5f4853b05063036933878e97d3060426284550a310f9e0e0828b1bea4f541f3943b00422fa40e0828b065e217c6fa93d507ce1af4b56828906fa068c20f85ad04ca1c525f4c4e52cc612da4e2c835253206ba42fc28b038237d49ea857307ce455c27f885f065e37d49ea943b086e473c01089c490bf107ca4d44e581ba53121f3c4e510fa0f9a272c28b065e1af40e08df507ce5ab401086050c162fa43048179070217449ea8127023a090c8ab866d10be0f7c272485f8c1617cc2b986311d8e10b41f684b90f1e30348bf885e981b553481e939f164d217e61c8bc1189e217c5994be980ea0c8476343e785160cbc010866d07ce0f6c01096630cda4e1430a84b687cf215c1bd43db9b7e0bd4a62428b838200841f3828b03820f6c259801b005a00bc010943b0bbe15cc2ea969d08aa2fa48e7823d062e0a4c825825f04ed2fa605782a101b22fa21edc28b28760f6a580c62518e9280e2ca859322a127169ad8a031d8d15060648ec688a3194c32883ec882f196cb4443db803600b4014802f05160704010857307b6175441a85e50542032406c80dd015e2fa42a1873e87cb38bc59643db8382114422a802d1e3e12dc06380ff22190a2e01081c1051615041f2958927aa0f6c23a43e5838200841f283e7ab124f521f2c1c10516150401783e726c20f9420b823d062e) (q (ReplayFast.packedGroup 6 0x20bc8d693910752481c90491b70a3e2c02052c01f00fe1cf41a980a527b621e2052c07f003e0d4c39e802906ae029413585d2814b007c03f873d06ae0d4c32a856d015602940148365031a3a9420f904b21ca185c27f8a652cbd063600f807f0e7a0d5c2758353015600840148365031a006c32a873d0ada16aca9484ff04ba1cac2108427263e201402d817b0136037a1abc01f06a600a41ab807304d6210c752435780fe007c1a9856d0156029419986550cb60d5c752841f2096448487284390c2e0f742cd81b314ca183a1abc353066200841ab86170c2a0d7402983db246e06cc0bd80ff14ca08221edc3330b350d7621c9361038a09e21abc01b0caa196c2b685ab2a52097439584210bba2014212805b01ea3c7c0edcb9301bd02961a983330662141c39e8357006201cc05240ab80fe007c0108df500de08dc12180ab2a42060e43c83fb1db502ae336802100520d9400f807f1bea01bc11b8243270a098c05584ff209256c420f817909620982055c01f00de01fc336802100520d946fa9385065e23ac13897670306185ca9f81db06fa05e44b58fed0155076e0ed83ae830719b40108029003e01fc6fa806f046e090c9c288eb04c616b40c1841f084212dcb318f12846326c448c8b7480ff160c00f802906ca008403f835d046213ac1ed82370486098c0c6835f8ea216b44b1835e87b701fc11884eb005200841ae801f06ca0f6c0c6c5f303190f6e3a8835327b625621afc42709cd08c6014807f00420d741d4896f0b1e5134417835f04da098c1ed861727a608c400e958c87b71d44ac6435f804200a41b2801f00fe0d74417835f0be611b4353435f8ada1d441af825b2d9a138a1afd4130b550d7600f807f00de08dc6fa824312c61b7a144c56d26761cac2d5418d905e147c353407f80fe0084144802906ca17cc22991ad082e169a03fc02900fe0a2c03f801f06a610aca94407f8ada1d44144801f005201fca26835d031a54a48258fe11d4a09ac212805a86bb00841d4802906ca08ac136826310e616ac337835d240e46dc9048f6d16010d768d688b4831b007c1a9407f8ea20a2400f856d0a0e2dc403f933b0e56378c2d6835d27a639e406c818d0a550d7601085e3085a129c1ed82788517098ca394289804200a41b2801f00de09c41978df511d60a2413184b10306436443f802100520d9400f806f04e219b4475828904c6215c0c1c49d00de37d42b685ad0b56107c73c8e3f2dba060c350835e8513081c09fc4ff01571e3c6fc401f8b0602ac21b801e80bf20bc7b686a6803f02ac4b7805f00520d94010801f09d604c48d6811d0a3e24845e68c75272e28fc526882114d9007e02f813f04b6007c12e8029015625bc1b28131025a0d1c0108df509fe5994145851a827f017c0148347069604fa055c96f00be04c4014834706960d9401080ab051209cc13580ef085a10cc2d685f306ba105c42f86a686bb0ea44178f41224646dc4cb82ab14a50a26093812d026219b409f825b003e10e420785a32625007e20f93610ea2007a09fc02104f2203c0e28101083e1d4438f801e815725bc02f812d026200a41a3834b023a0d94010866d1bea0a2441d801f083e2fa409f826704d6097421c976d224214fc1ef93130b3a118c1be8167034605e44b5878f06ba120405595550d0e1422055c66f0a4e02ac94a4463ac52073c4e2435d8d2a481a09fc05f1bea00a41a583471076007c20f812d0cda15b4098802106ca16b42d78653101e01d421986ff0c5e05e42e8976a80bf00a41a3834b0ada0d94336835d04e609ac231812b12de0e5c02f862909d613dc21a842f0b5a1a742f996bb0b8a171c114858d25d604fc00e85e68c5300a41ae846312de09ac2b6842d086616b42d795650c511a9e3538cb314f632ec361d61b17e91a9e46784dd8cc231aa236cf5f0cbe4b4c7158c6d0b762f3c48c8a0088c700a41ae826b04e601d40398347069604742b68365004219b46f99389026e4afc337802512de0e5c02f84dd085a16b413085f30c2e118c1d482a108da105cb8e96751e06217caef917088db3c1c499846c88c746b41be8463070a169e42f88d289bb009408e84eb085e16b413085f308c611b4490893b0d8642ea236d1ad1eda4b4c63c4463a35a0df4794838529c63db463c88cb0d4e54ec911435d80520d1c1a5856d004219b42d38463025604cc9c2835d08da0fec26e84250cba20cc3d788b725d50d76010802906ca118c2b683470b4e0d2c27584f72dfa19bc1ae8f6d18d6318c5e681f10fa511b601084392336107c210846d09621db497588b70e3d1db606687c28e3f15b412d8229053657b2236d3fd096e09e4061825b25d5118e336969b08c6015c236446380521ce41b291ad0042169c1d4846309d6147c4908c79179a4acc467925d18ea189438f44638cda008401483650b4e4e146b6834b08c61794164805f05020be444a90a72cea1db4ad48b90912b22544908bba88c746b42318417116b5c74b3a88b52bc1118e8d683a90a3e248463c91f71e823a2c9039123119e118c3128bba96134bdca5c89498b765582465c7ab189d22568d68f5f1d29169e0148347069619b46fa85a700ae20ec443969b08d9221e1fd92ea907715b444345a7907637d40148347069604742b6802106ca19b42d388950872203c27584f70d3a) (ReplayFast.packedGroup 6 0x4d4453485b90bd90c2608e816725da3b840ce877712f90b5e0108bcb00424b8416b8207003e16ec184806f04e217b2184c2d706120cbc6fa866d021604cc1efce9d07b74f1c1ab4309801a528a16bcbdb1eee2c42145c0210516197c16b83092c824aca184c65f0b764acc71789a085af197c4dc92b285170084145428d93722f6c58884f32bb90a2e1458b15161e2c4427994a28517197c95787f324b619d423a886517bd08f6131977e846307c40f389ee842b05641dc41ef8cbe15220f2c1f1269107666408bd08373161498d418d917a26fa00fc947003d053633192d280bf29cc02f89fa803f1f2c00f4119aa721dba02fc1e70299007e00f802100520d9402f83a90232076449081e5047a17943ef8627037218cc11883db031a0a2a0dcc5e50fbe08f448181b8831b07bc10a828d0cc24abc0c6881527d22d82146ccab142627d210acb05173e26c433088f083df2fb45f38b1716ea17d4330979283cb07946578cbb0cc20b5a0f2c92103ca32cc3618a7a83cb0b5c33088e1173e29b45f3828d1035076608c805f003e00a41b2802103b208f42f287df0c4e07920dcc4f72c860d1c09983e70b0a449414b81b883cb0c240f283b117562fcc5b389751401079615183df03de523c10a85b729ba0eac40889d30fe61ff42fd85fd03ca06f43af8777076e53c407688a511524b7210acb9d16b227cc0f382152cce1d721efc9f917462d7c5f581e7042a1d740b48c888613553432f83df2a9a197cab383091d32197c5ab818d17350c264328be283cb079c4d741d9803e553402f802100520d940f2835f03b231a42db95d083df53b4a418be483cb00840148365003e017c0ec954d24bd076649b954d0cbe079418481d917462d7c5f595f92566435c196875725550796aa6835e83b3197c74c83088233017c00f802100520d948d681d9047a179408c81e503de2eb41edcbf5031a2da20f7c9210bca46b40f78bf116ca06345d441efa35a1b4a0f2c5e5235a2fb45b08ba5031b4abc34c876f0ec253c208cc02906ca007caa6835f003e55340ec805f004200a41b2818d0bca08f41b291ad004204641ed81e50b6e1c3c1ff90a083cb523c34487f30ffa1d7c3bb85e5047a0a8c1d585fb0bfa105ca7893672d4a229445481ef03ca4b7220bc3ab0bfa20441518b851606232446384f10dc90ffe3fe87770fe61d7c5ce94f116b10f6ea768b1516e62efc5f286891dce0e3c19684f10ac21fc42f988110d8e2ecc28e84bb24b22f5a08ccc4517462d7c08c8bea831b06342dc85f5075624ec36084f12945063649b818d2ba107660148365235a017c00f802103b22484b2491ad05ad0d7653695c317cd0b5e4908835082e4abc40486990cee1d5c3b788150f8e1d8496993e914ee2fc45b28ba92e023e942ca923083b300a41b2801f004255341ae835e831b063438794bf29da046497e418d8b762f8c61e84f12595046627882d680bf00846fa832f031a017c08c952110f23f441fd8409046e3b6a08cc01f00520d941ed81d9076232e46278cb30ac2155c08c929c83b3063401083db00520d948d6801f07fe076420b85b518e9105e5f68cb516c258ec53941d9804200a41b2818d07b60ffc8d6832f03b2007c20b811900de08ac13885ed03c218345f694f316c10466010802906ca06341ed83ff235a007c336811d0231105e5268c4b166658ec5e043ffa35a20d21edc01f2a9a00a41b291ad07b60f7e1d8935887b70634010802906ca007c1aed5d107b616ec1ae870e87b746b418483618b7231ba1aed3a7297d0c265348ca917c658ec5ab418d865e008411e82990d7e0c24a9f405f804200a419781d91bea007c1b2805f06c206341ae806f046e090c13887bb040e17b41d883db0cc20a2c2da83de87b726e46558caf16b63a4c5f3436180420cbc0ec8df506c201bc85b8e3f07f639e21b0c4bf060a0cbc6fa802906ca19b40958a6086bb017c01483650042007c0c6806f048637d411b87bb2a9a0d5e5848f6c831b0cbc6fa866d025604cc1b0858510fe0a7c0c6405f804200a419781d9003e0d9433691ad00be01bc115827106ba0d5c46583db076232e43068cb287b720d41ed83df0b6a27fc5f888f116c90f7e5f689fb11e22d821edc8350bda07841ed812102334e1408c43db935253cc4df435f876238aa1aec06f04860084014832f03b237d41b2866d1c7e1a0c1ff4357aa9a38ac1ab934d0b761c5c622435790c216e4633428b97e22d947b194f283b34b848e381d906f9017e197801f00520d94010834b12de017c1ab828b18f10d5e03992bf238e3ca409b94e3023a46b414587ab106a54ec08c87a116f5017e6f98e7100bd0a2eaa68073257e0df41c286391ed906364b18b6a8233202408c87c7196a38e460b41199006202492087c7254e04645cc83f12ca63b7a08ccbed176a0fc4a4e40ab83ce2602052c121149901fe03f816302b2383203fce3502b63fba02fc32504f1007e2c1801f00fe15b40148365004219b405580a5046e090c13183450232405c93b865d09d60d7c33785f300bd04660528029003e01fc39e8365023213fc4b7844d00520294145811980520294131824300fe007c4b79767023216b430b86152b6243d40d9411992de029412180292ece01fc3368345003e1cf413680ab0ada00841b2841f1cf204640d985a103c2)))) (q (q (ReplayFast.packedGroup 6 0x45e3e581168c5f17b4306cc75038331ac2da8c70822f00841b2800d0162045c63a802106ca003426e81c10b6a2fb43178a7283832f9c3178a6c822f081c08b860d182e29dc4ff8f6301223bf208bc2070cc226e46a240b3816613dc87140b38166007427b958d12a902ce1b2800d18ea1f2c05880b31bea01bc475958d04e21ab2059c01f03821984006836500421a8c1a98655022e1a82058d507215e4d0405880b304f2032400c825e8d5b156c2f646a384e2007c01086a32cfa17b4353d19f1f211a8e329882a8d431a840b4ca39137e2ed45ec8b7502d2024477746a181564abc2f383850fba0ed477f46958cc2349a0e0c02106ca00340e046838ca65cb2339c4eb25c918f611892b3070a0df40b392c729c227ba31cc535074d18ce0f08d6320f64aca317c2312c0918a64fa81e7190e27d45cf8fab16b504fe09f8627a1de49b47c8413f8e4604fa30bc6532dbe194434e852f0a261cfc2e58228831b063451c45a182ce1e3c27f8df903c2069410480c905423c1c2d08bcc8c1f4ed4b96435d947e29cc5268fff14d9017e63a811d0bf646b495787dd01560e141be810b03163ca435c85f300be0d743f097af147e0fc452640aba72e02ac959460d979a4abc3ee923514b1100620086ac8b8f0a8439680d901ba186c2e3456f8e7a15ba300c2310bcd171e8bc86ba8b6727fc5d485b317e1166e2e3859a8bfb46b42f385fb97ce59d45f68bb51ffe2f022f3c69925661ddca0e8a2f070e28922e9c837119a22bc471870d128106364df8bb5031a06822e7ca39145e28944c0870d14bd16ce5b2870d191d169e20490b68b47175c2ec857308ad1686517875d1449167629c96a08a9358240278978801b160c3e5800c8a0f1f8c7ca44758c0e3cb4187c9770d6628a406b400d928e00320a2c4a7046e007c336814508ea0c3a0f2cf2d03c911d632888bf0a0e3c2a187c1451fea173a146cdf517d24f520dcd42703710a2631d8556801b0a34342866d003e0a246fa832f0d7a08ac006915727aa0c242a4801f0cda0a241978df5051a00349ea830922ae25bc31e400d851a0a2435e82372d5a37d400683e708ea0a24197801f051a1af411b800d1bea090c22696ad04561a14336969b061e15269a295eb166a4f1c9de447585120a3435e8237001a37d4b5683e7003e0a2414686bd046e00346fa8243089a5ab44b7832f0cda5a6c187863c85130a3414493df08e914262978ef115224f54017801b0e7d12f600f80210a5e034c25e97571bd23f7c32990792e590a26010801f0a92067634086130ada0a22006c00d003e1a0401086130ada1a140ce82898b56184c340806b1bda1ad2006c0210d0a0674144800c88db2d642dc8b56801b4f1c7b68957001a502c91e8a4508da56a21edc6730cea2cba144c685033a007c1448685033a0f6c284801e87b70a349ef83da8b375d0c35a43db8d0a06741ed84bf031e509c00f86810ada4c6c19892eb27b642da146c947051916362ef8607028a194478585d50a0f035cb59802f1fe9129e00f8f2d004207964a785390a6e0792146c4a70042007c4b7828d09d649dc283851b0b1a37d4197958d12aa593414f83e68b1b13ac28d88a30a934f1c2a48b8d1c5627c45e4865f12320e1c59d4549a78e38ac295c5bb18dd146e7c192488a0f1a14253828d12de007c0ce85070a13228c1ed450789d6007ca13919b2b1a4bdca5c8e690b76118e9e39782851b129c00f828d10f20d04a14823d1cd1114e029808a85db0d0443c813107f64f6c73c8352851b008434282ed033a25bc253801f051a509c1ed86810ada08f498d83471cd242da146c8a308a626e41468ee10eee118c9bc943d1ed9114e32f84531d290bb625382ed28520cbc6fa801f0cda1a042b6823d10765b3432e42ed894e007c01082ed097713dc92442eda8521a04309856d00d6576429a83a71bda0bb42d9933d10b90a2614483da894f007c34284750bbe3cb477484a709761e3c31e41458c0e051435944bb922e11d2253c4af08eb11d4240d345273111d6b2894e90d0a16ecac7446d870e1b2a231cb6f173a2e5cad98a2c88a719cc33a94a316bd0a2634086130511113629794e30e7d105e300837a861f1a04145c56d0f390676336918f0339079618780d6833b06740f2828a861315cc34086131e2216a2145d1570f1e5ab435e822b10461e3cb11828a83cb0674184806f03ca060e12182371bea00840c141e5803e0c24037823d04e2090c1158021065e06746fa81e5247a18f4ac9910b02fa39e42c283cd287613fc94c86191bf203fca2341e5882e07949a687eb2c4507964ab81e5070a0df41bd92e1053a13fc6fc90ef21e9105e0069623273e2c421efce3b0302004c32e4309833a008418483df026248f449743df826248f408e8be516b2325c61f8675201e3aac367851d0d463212184c19d12920a2a16bc65f272d0a2e098811d12ae0a2c9cf8b5085173fcc60f41e58cbe079423a419d803e067414586bd04860cbc1c2837d2d5a042c1bd829f1bea19b41ef92be833b0cbc145838506fa4b84010820706f60a7c00f82d7061206740378271047a17b4a5f8f7719390676197838506fa059c08e964125da06744ed4309865e0a2c1c2837d06f60a7c140894906110ffe0f3819c86130b5c9708021040e197c00f89b9061201bc1158271047a) (ReplayFast.packedGroup 6 0x8aca1891ad0fce02cc3e488db18d6107491840b3a35a02cc635413f869e0d54121856e8157029402f93de814b04fc02f88ef0cda029402f86bd065e473cb56918f028a090c122800d004246b408e92bf02d20df463a838501550516006805f014a0cbc35e824500425ab411b811d048637d43dd8963110e138427584dd0c7a2f3209fc05f0051029602f80a50051046e3309380818b017c47740b38fda1f9c3d187c90b0219042b084d5188d02c624886b2814b029402f80b306920cc419980b1018903369c783dd029102ce02f816b016202cc47781448167017c1aa40b1814a0ccc198865b00be0b9402f88ef0cda59e40588021001a029408e85d3066202ca058c00d014a0cc432a805f02d624742e380b106aa08ac6358c750382135a058c401271d029602f88ef0162008406687cb014a079408e805f239e0034010816918ea046c1219099257e082cb9682070f1e13fc118835d0e2a0bfc13790c28237003402f811d02361e3c1a2411b9be614bcbb080c5826e012c35240a5a86203342538021001a017c8e783512a0e02c428d87cb235a090c11b80cd014a13ac27f811b1de241a43f688032e5a1c44997816713ba3dec1ff8121166502960068021097a081c3c780a48163033402f91cf001a0084062811d2eee04ac09981b90cfa12ec103818d14b227740588c00818b1f2c066805f06a223bc85b90e3097e063c121843500425dbc103800d094e031431740cd827e03343e5805f023a003401088ef235a31ac61286a90fda54ec1f8949e819b04fc099812b00be473c336828324ca19f426d84f90cba161406682872bdd0a0e09f805f239e0a0c11b8021001a04742e980b38b9e5ddc1f380b28507017c1a640b38166063209fc05f06a2091411591cf001a19b4477858d028a31d40e0813e828b541c1228021001a051428d8c7513ba079c2f3413f80be0034635819f0aae0fbc2b089650505046e5d28b7d170e2e7c4d896691751022e5268bf90122274202fc01f00be022c1a3811b2c7237d4093812d0b0a04fc06b88e9104a0c8481b413f80be04fc045800d06ca0d2ca2a81310f1e0474010816906c607c41b191ad258d04fe336869d0bca007c02f811b0bd219b48c7800d06ca017c0458131027e46b400f811b1bea0d1c08e802102d2060c63a971d272e18cc1c28673053a519a08dc58300be022c098834b023a0d94006811b0f1e51541a2cc6b1802208461242eda35a1e3c0b4951b06c5046e02f808b024e04b41a3834b003e0084336811b05da034c37c817b276a3bc4297873f12d6096430b42ed8a5e068c3418f90823712bc08d4183889e309208dc00d06ca017c0458131003e049c096811d004204fc0b48c75235a17f40f0811b06ba113c9cb97a1166504fe285808a823713ac8bd855c8117160c02f8021011604fc08d832f295d046e02f808b004204fc8858365001a060c115824504e20d1408d82ed128e16ca0c1c05f0116008409f910b003e0d9400683530cb60cc4199859d05da55e49cd84ff0f1e37e472785a0827f022c02f801f0042060c037813f06a5060e02f808b003e14bc548873d046e090c39f413f8a5e2a4432d86550c1d022e02f801f06ca0084045813f048609c41a28775082e58e40c1878f09fe4fac6fc441780be04fc1218775001a0d9412282710456022c00f866d082e16342d9c4ff0f1e31ac0cf8ea7083b2dec0e0841c882f00341b2805f003e19b443c83ef0b1a067e635860d250904fe0108365003e017c045806f06a6195419982ed027e189c9ca408b8116017c00f832f2c721cf40cf832f2c7219b434e9467082e0a7429990f68117017c39e85b3046e091412182712b62022c01687bb081e59842ad8f3a8b67017c00f802106a61954199918b0d4e06b2226c57b18d5068612f8e472cb5017e2c1805e81671aa410389dd016308c40d040a58a3630044ee82311df23e3c04880a480bf251c0108365001a02cc226811d068e18048d681690162017c3c7863c80bf017c010800d06ca02cc226811d0c0205a40588df5068e007c336852f0d3a3b2420b819f874625aa02fc021001a0d94059844d023a18040b480b118ea0d1c00f805f0d42067a0b4c5fb17e102c6010800d06ca02c4226860102d202cc8d6811d0b6631d425e84eb06ba0bfc351913a8c031134285c34b28a911361b2800d016602c401087cb235a146c226878f0b6613fc103806f11d609c46fc444d8f9602cc058802106ca003400f851b18ea18046fa806f11d608dc121827104da11340cf81e71be20bfc4c0419fa35a02ac95788090d320e143b787c70e265144a0e8167147e29cc4c08a5f14da2934b8e850b033e116c92a4601804200341b280b10166146c3e58c75003e18049708723022a5cb43144601804200341b280b10166146c3e586010d47179c350c1e713f616d44fa45e7a35a179a300c021001a0d9428d91ad0d4217b431484370979146e51c89bf176a4efc5e040b381660d2c08e80b100420d9400694550a3613740c68c750462587a2d9c60118e90636103818c8a37008400f85b309ee146a2d9c0b306965154099834701620d94006802102d237d4b26829f0f7505a608e92f90b6605a435685b50d462fb2356c9f517ce2d6c643870d173d05a60b486298c521a8e33085e7022f079c4ee40b38166045a350c1e10bcd)) (q (ReplayFast.packedGroup 6 0x47432196032351142e2dd80c50b1e26445458aa510f621dc0f181eb8c3e2bca0f1c65f29e60e2c92e81e303d60bdc96682d509061eca284c5bb20c6197c56784dd2b6e51f46268329108a5dfc1c2824d268d13762dd865f21ae202494f92a709ba2efca3e94a9139d13761f894370f6213344d394350af253fa26dc24900bd132600684d707de13248d4811d1f46105a264c4c909af197cbc1863b11c913261f88e2b0cea2c9a25ed59f2f05118e00694550d0a118c2dd94bf2f7627c48318f8b0e1e0ffe1949256832b2ad45928bb7138e2dfc33a8329070e3f8c40381952591090e2ef8f1a818b51540628243001a52e432f92af1eda1ee431f86750992572495b428da97204b6a208f6c818b12f41ff828d09b6135c121812d0f220312096c31302ce0e74a68958b0dda0f2a062c24309ae1374062812d065613ccab9890a851b090c25e84d707fe14243c8828c80df01bcbbd95968a13059c47f839d07420a1c98c43ff8a1217941ff4509897a0034a2a828d0b7616dc18894bf14e2554c575428d89ae13cc28482432ef60a32284c4d704861376006959689b7222c4af44d7897a090ca2a90bb0b760c441abd06306ad13562db85bb2f7652fca8b8a70897b515425e8c6d21ae090ca2a84bd297113264c6855313d2213456e44bd848612f426485bb09aa129c97b44d58b6e197c404929f04865154279800d13ae4fcc42d8ade8993574425e8243260512f685d85bb0b6e435c25d84bd16ce1c1c50044bda8aa177c95c93f70e0e27f225dc00d15e62bbc253c5df2571128632f92c6891f16ec86b8a792a2e2d9a229d4411c55090e00684af28aa090c2298457091e16e427b8c6715962cec335801d0cbe202494f878d2b76047426184e90812414c12d91170d39123ea2a8c6888af10042dd89db1c8a2cfa229c4af28aa090c59a84571052114c5654457895e090ca2a8b350b762004229840082672114423977f02660e7444e4453a45a5364a3e44018b762b3a121d45506a210042578243083a51547d1811d294613ac2be4243801a449c121444f801a2b3a121d063159e52943a5857f0485107eb8a868c88030034a2a8401083e5644a51441f90523e8c55e84f10c6d10760068417ab3e38aa200c4af11f50ffe189948d29960b1216cc31d061a0b6406f43e7acde4d14bbd930687cb13ac25085df2152182c00e84b501be07e41f28a310ab90f9618f84a10bbe42a430582ed811a0bb41e5420b8d02082a047c019011d0f362b983cc80cb130403243df9f421a421edc00d2ee10e561d989ea86ef10fc85c4023809e008a1b9c8f30e7d0d961bb87c50ee5023e013808e86c7020c759424f87f6093a070c0eb01c10d1eafc834686bb490c87143558bca524c34e90670c9239921a9c0f522420c2400b96aa8647509cb38431b87ca42ea188c8e901ae181c18d8311064640dc1d086b527ce195432489ad0a7230442c64351ac4a38aa1a7c299285a535a0edc43f0a5a076a124c2992c1209242a48017003642dc1a6865929a6426a1a6c41522ce115a1a4c299103e0dfcb7c849124050a261448e2a868f1fcc1a2c6892ef64df2196c3091d6a0cb21a0c2f507950cce00d8f3a865f0cbc2c540c7818e07dc0bc9403035d0cc644885d4865f195c2b484e680d3005c0978068865b5aac190d32306090c260ff8960860b07fcaa0910c85ef197c44242ed83f242f2145c28b15150b9620583fd1e250af614f8eda855b384430986811222119c84a428d9c5e287a145c78d067e52ac59842839c5e2c6a13ac40709ee4d72124d60900a625e2122c1d701bd090e507897f10b6288a11dc4f1260108de1f88a52846331e44ee8b9106e62d02105c56d120a15b40e0865c83cb01bc52c41c180d6143442e41b98c263f5a0cfc48b21b9063e1d1829d05ed06366ea95b08313186c30c80de83070d04098824908120fec11d803082d7014415e412b8d02184c03586b502560e520b4c6811f3a1ad42d481dd279505160a290ba82cf0e7cb77414587b638aa09fc32d1c6504ce778892a825b13cc5c5412b8c2615b4210848f1cba529a093c41f1009031627989d681672d0433d8c7080df13cc52840298742062200fc4a31fe9003600f94310019008661c83f118110036014801f00420cbc6fa866d00de00346f2812d07be19b40108029003e1a04197806f1bea00346f2865d024e04c42648021065e00a43368308801b1f2c0068029003e1a0403780b3018a04ac3c78021065e19b42b686130cba2dc425c8c2518d654d4600412b80521a04010832f1bea376a062c021065e37d40148305025653d2059c021065e01bc05980290cda007c340969b051502ce3368029004237d4197801f00de04cc0958e9d053e5932037c029003e0084b56823d00dd02ae39686b4814b01a422995ca80bf184cbc8806b2bb20a4c31c4021803e00a4010819c805325bc02f8029018a0294055832f00be473c35e96ad001a091408e915700420a344a38169030646b4b8e8c7505fe1f9c36c960b055902ae02f80290cda463c3e580b301560034010813f023a50c4176413f8f9602ac02f800d06aa08aca188c6b180230941f8819e8167017c01480a500be1424336869d0bca04fc093812d023a17848c780ab004202cc1a686550662462c0d08145035e3d747c8414581de0afc13a40b3801a) (q (ReplayFast.packedGroup 6 0x6abd80010bc60f2494d809e868740541e542238446197216cc34311360b62058c7b501610d0e0f182d906860f9c28485f120ce1494925864f0a164a6c92680a924e606bc085850d09920f2a286d6ab16e21ac4838450b873a58e4aba95710dde1ad21f3c57707ce107a26dc5370c3a3e7204fc39d0742136c04f84012369136e26d81b28993149435b86b503ae0ba44d5434383c60b641a184c90a1359c426ec1fb03ea0c4c47c82930932037a264c1e305b20d0c05485f109910d261a49100868f50ec99d829f00610d0e1a18685083e0d1c47e44db835e042cb618943248d135e08495e6899b07fc264d6c529190d0e25182d98686107c0f184eb05b213ccab9978285b30b641a9c31303fe10fcbdb935301a6461c8b642d983fe5edc06985330a6a0b649a9918706a60c1225ed1652b7a5c2a009c18120ae3764009445d84923c4a22bc78903022fa4832812f1cd61bda190c3090642491a223c5eb279a0a64b3b441d863e0234a1283ca8803178c0c497c087ff4ca412a8e4926750f968fe859922a90d960f795a6814f16ec117845c8143178c14c8979014e02841e680811cd63fac43f8e0b0312111c2ec4343abf21fccb2b42279e5a181c1138b710cae19441b2897684930a7c7f541e383c616ec0ca8249094a418a124c19503c6128c25285bb29d505a6309856d02d1078e00681e2845b3c3434441e383c6105c0ca85f10d3a3e8cbcc90ba83df0e1442241e383c6092425e41eba70a19243278c112aea55c40eb84aa83c7105cbbd88f5261656dc50c41958aee00340ca81e307fe16ec5ff80c5032a078c0f583ff0b6e07bc5fe41eb832a07ac2dd84af17fd07ae1ff81e3955606560f1819503d6031411582850b76197c22b81ef84563bec77984eb0cbe549c3f386990f921d4c19e83430c8604742c083ef2816438c87c8ff483d70314115934d2a4e2cf20cac0c5032a078c257822b03d60a141d9865f0a121f9c34c87c90ea614320f5c2850b764d3432f83e483c706541d9822d03c607bc20041e3832a0ecc11685bb018a08ac9a684af2cd62644545887b10ee078c0f5850887cb439c5af4195832a0f94062822b0839117632f845790124a7ca7f8b3e883b4b4408f834287cb08b42dd83e5154a12bc0f743e5845a16ec1f28311159d0f96116819507ca16dc2dd84bb159e129c56f8e2503d213cca1143e5a6fa08b422b83e51ed90a263c28134832b0654144841d003a16ec2db845d138226f44a889ba88bb0314115845d062227c4340823d0abe38a44d7445d93fa129c500441d85120ffea9680c4851306544c28995051216ec1888990851338bc4c1422d818a08ac1444195a90616ec062822b269a197c0ca90e71332269425389a6832b26144c784a7132103160069455032a0ffc062865f18ba276459d81ed29e631b495a96b7070e0be45c686bf01ae294c3858c68818b0ffc20e822d08ba51540ca9625018a197c6368b3b099231a426685b918ce017c422960b14a51336a2a819506a1132619486030bbe181c1988f192b065c14275811d09c6307a22ed455032a2b2a116d455032a0ffc1168b3a883b0654a2a89d88663195c19843ff818a51540ca8bc8850710ec14085da849342ec26b90bf1f45017e239805e845b19d47b684eb0cbe4a4a0cac195001a08b412482830b76301c5908ab1138619d4b844283850609260ca822d001a0924200841d08ba4f1406294550b7610041ff83290cea1a1426e955309923e2c0f691310e1e292cbbf8473049a3ef45c244c9aa0a273a1ffc6750b7627b47c583ff186d11762dd93c8883b03142dd8bca849338bc062819509ae0fc41f795d11616118cbbd8fa3023a2d0c995899d049207b459e856d0c26107485b8168883b502c2504249943e2cac5a98249216e228a116c195045a177c20e801d0b6e117426484cd1dd22ff2266c6751d5a302a264cb1f1dd22c9222ec0c5001a1a1432f8b1b175e2aac1949553147a0c5c1ed824d0ed2304a116c41d0b6e0074062819528aa07bc264822d099a08b42db865f10121fb4aa9929f0f3653fc2bd845d0a16136a22ec45d11d1136e342865f194227f453a92b5268618aa266c0c50bbe554c2668ee9179d13365f788b9146908b6194865f21ae4abc40495532b061d5c3b78815253e0474a7f8579045a1f3c26684db0716595460994b5256603b48c944db8cbe202494f94ff0af61fb43cd84eb2aa619d42db84db0a173bec22ec43b08b9136e34f86850cbe2ef45ee8a3521c64d0c5ea862b2ab913260628195083a07bc2db801d0bbe132426d8ee91685136e0628b6316262d4c4d280d703da0be4b5b44c98cbe4abc40488030d321dbc94f932f0e762c2c26d96b90502267449f8af92686132450d44db8b6e2cf2264c0911fc907be2db801d0bbe003454181ef09923ba456644c9801a2b4a0f7c62321ae2a740f7898b10ce21a40f1441d883a5744bbd8e2f1686035c18b8a1a88c700345414195895e13240ca85bb17fd06562648463001a142c28d977b1c5e031450b824909b657440ca451b8992142c7d18e2f1336049458c450b899200347178a8089b7031426d44c988c6003426494550b76418c06285090a16146c1ff85bb0c3e2d9a28dc5bb20c6031432f92af1012200c1ff876f253e1f1c9978b15134e24fc5818249144608bc286c343067a) (ReplayFast.packedGroup 6 0x2a945608c1307164acc322962706b104fe00685f115a204fc2fd808f003a141c27d841104ea0cbc145832d1ce10cbe12c82212a7d09d627d826b001a09d4103832f003200ac09a87230a110cbe27d825f2546194c793935a84eb104427d95090c5a194c32a9315026a00ac08581e99c8e0e0a09fc5fb011e17c4283826704d6098c126800d065e09d427d83df082204fca84862d1d42194c25884a3262a0ccc09a82c300560e446f4825e827f180409f8a8915462b8c1ca8766827f19dc2018a8b154a2a5c0f4838b027d100e2da8aa11ed624ec7fe4275801a2a9c5768af507822bc454c89930cee09d42fa8f6f15c10cbe2fd801d0be2098c00684030782101c197440384d613ec2fe8403293117f6135801d011e141c1d484fb0bfa18b424e8ea1025e0a2c12c8a650c0517f604785070752104427d826704d6098c2fe82c32ba64a8c32984e30352180e417807e8bfb023c2fd801d0a0e099c13582630bf918065778af30b6a2ba22fec41109f64a8c329865109c60fa439c828b04b213542ee9121090a59cc1c8c3a9072201fa2fdc87d0bf5111e330844686671d8c19980ac8343098ca2a408f8a0e00341b485fd1f6619f40d0802b0862023a2fec00d0bfa2b2c56685b5159d17f613380d68bf7141c2b945f1801a1a1428383688bcf2a84543941115c9141e13185e7000251542ec43c187821762206c40d0a0d17ae00c974c8bd3003456845e7801a0d9c56845d9801a2b2a2e9c68500020da22e7cd531c29107e20f8a108b8f44748d882ab1e7116ce70e81fb01bd169e8488c0f2891168632f86992a6238aa2cfd04d22c91676194838b2be5166609184ef0a9a16363a5879f067e1914a9b4583ab8227722c0c38f2b5225322bfd439194d15f67138a248a4f209498c4427836606bc085973283d3531c0f4964117bd02965f289f303da325a01fc03f003a15b4b5c8efb0c0a029444185a9043e0f8c213806f12d9109e25f83e9051600c421395a0814b19bc01f857f2c41019687184e309d2130c052403f8bbe15b401f8ee900ca3d7c75d406589d615b401f86051df65ae4032857d1cbe087c44184af09e6149a2bfc4eb003a3afcb5c8efb0c0a01bc2be8e5f043e51b22bec12f262a438c329896c80cb019400c802b043e4e8c329875a8af3513c6364573801a0da22b7c15902b6390215ac21905420ad43058fb68ad30864006824a85c7181c79688e901ae040424282e30ad23c2c328946f12ed15a67188539129d0b8e47485df090a035c08086071fea168c01782e31c620a841d2833886930e741a4834e882b426c32c84148a9308bc2a44557845e46722a9c66528fd15260068a8c8a5b13dc378451b806e1c720c6d2e3031914360e781d128e1142e8778c0529221882284cdf9121a142471e815f1c0114264868deb1bdd1376a91854480ff01fc81d4391872224ca26ac48b0c4113361679290899300ac25ec017049512ee8a2847f229512862758e9b0f1d123e27684a08897147454890c4888f198c3328abc883f29340928980883b08bc710440d800e1f8c1558fa687f30fe453b43ff825e48dc27343e9825e102427343e7825e169a1ebc661105901960328eb1081a04bc27443c195e216d457643b195c213bc561437397f62fda1abc05504950d5686c933a80d3028c0344343af22176c30a83e8865b196c98a42d9810a2b12145d3372001088e3ad8fc10de101be25284a300dd0706125821907ad01be006806f0b7615dc1ab406f83c600040379589083e13acab6806508061d6c37881c1025e240414b8962838308d411f92d51f0d02a69b58f3080df01bc20f4001801a000204fca9106e500060e084af05b200048938577166a078c0e0800105b216ec1899353070a179489384cd013a088c831852503fe00741aa848d1d6a2b3c95687f30e961d7c25e8b8e80030704257857703c60b640e0800103fe007404f84eb2f6e1224258830903ae25ac1a18e2305ea0e64196908502fe144459a85dd262a161204fc0010446070416c85bb20c6078c0ff801d015215b404f96f3091212c418481d70a8a0d0c86c8e2328b9027e2dd8acf0b7615dc95687f30e961e7c04f947d02460a2a111c2d90aee070400085bb026631ba0e0c00105b216dc2dd801d03c6070411183111ba65bfc22385f30c0a1824aa681f52be20e141cd87eb248a12ec6248967174d088e16c85bb25ee0b640e081e304460f021aac6850aee435c1d842238bca00746b38355044659aa1aac68102ce05a4bbf8e6306aa098c45642238b764dda0e0c00105b216dc2dd801d03c6070418885df2152129c6b385f30c161fac2ef8d67094e4c6420e8cb7070a0e6c9228ba7097631243d28c8c83830b642dd92f705b216ec0f1801d000202a41f3856d0d02059c309884702d25dfc35a8e6504b60e740fd872d0bae070434d859f2212088a1f3c48f159d02a62bb84d48003128c16c801d03c6000405485e30626523447c829307ce100cb7b8935089658ca1f3c0a90bc6523426e96c48003129416c85bb25ee0b6400083c18b7637da04fc5bb2a2e48b40918a4a80030b642f181e3003a1494000809f03ea07ec1e081890d69027e2f185252536359c2dd801d0aee027c35a861318dd00062f185251ace000471491e703ea07ec1f385e325360ffc1e343e78bc64a6c292840120e5))))) (q (q (q (ReplayFast.packedGroup 6 0x83639a8fd7050248ba101c6f32a79080619494b528d2549c6098483037a44da0fec32f0659076e33f888f0bbe53e20e1ce852839050e2dc81058d121fcc3fc87350d9a034e91781432b8502c6309868128b20e5a04cc2b105061182014c0290a5e01aa014c029013213f40694029801a00a41b480990162034c21b8105120d02c604c80d3016213dc2fd40b18132034c21b852f0162194c324867d1c76144c5c98525001a00a4297894f0b8a59e435c915f074e4234178948481633bc40e180b1172625aa058c52f0d6e00a405881d50302191a058c64d0a5e145c5d0846681333bc4297809903b607f40d1972d0a2e194c0e180b10445076e04c800d0a5e5d842ad8ec2834b038c9aa9102833f28440918a4c81333bc429780990d6e1ae4329972d039603fc0c440d59536078c414409981fe026204fc00d285d02660e780291de214bc04c825505ea12440d283a68133073c01484670ca65cb494c80d501ba0bc41d18203033e119c329972d032614bca89800d00520da497085131a5202642ad8ee50e5201cc219809f02e20834af591d9230246ac799804115ed035629784670ca65cb40148ef101aa037a04cc0291de203f404c93d1039e38140ed84671c76080a0edc1cf005214bc24881a5a8c2080a04cc0fd0a5e1adc35c865305d2144c2488098833f069466940d581ba3f7c0c0920c81333bc4297907904aa4f5cb964029813214bc01481f91de23f2435c82010c36037a014c099005214bc0cf80d50d71067e258819f013200a48da83ca833f02642978ef10202403432986491742144a06ac4b123690266014852f01aa037406580db090a126c0cf848b03b60262014c52f01aa180c18580290a263bc4b3c86490386119c73285d1063203d48b0430b9de2180c0bd830b073e25aa014c653098e00a435b4603ae5a1934b3c430ba6a6067c185433d90e20cf2256c1890959141e2838a248c0319943f645fd8cfe5d522f8c4fd23ad179e20383ad09ee0154024447d88fa11ec241921488fb484c23e921c8b135abc2c44549878a15ca29fc39b0795141e2a48b5a89eb1e3c7df44bb8e72576c27344418e72576cb1743c195364eca0edd08f0642194c0ed43b181de109a1cbc167072d0ab62f082ad1e110e5e2b285e103724f4c2c442bf804e021400a8087049617942ed42b7805e006c125426faf760f02130c38b113104169708f5b0209088e53281c38a5e119c17a86b6836b13fc0c6c78f1b8d05c6001947923e504de06482e92f71041e98b853a820b576c28a40fb8a0214fa02ec139026e015435e40458efe0ec2021c109009617c2008c3290eaa1e32001c26f216a004472b82b700063c3c0088e5704de42d407d8043169e10ac21891450976179c8a14043832609bc85a855b00063c3c0088e57006a038c6af8431228641bc2158f31229a09f48a286d50dae0f4c3c086e325fe02548a784592dc1004621b843300860044274804b001a0122008c04304de42d40088559229645242199143085a12bc34b914d228a0f4c75187830ef6003409c8f9f100201142dd8a9a80874524219914300ba3e7c267801109d209bc85a81f70ab2452c2a380fb085a12bc8a69145003a0f4c75187830f0e1dec3d38043008a13d49a685bb04c2311202ec19304de42d40088559229610cc8a1804b034610b4251800d20fe45348a281c3003a3a8c02e87832e6652cc97881032ec23fd42fe8170802310cc0088f9f009610b4006914d228a0074024805d181a452202ec26f216a068c83f914307a6018c0018f0f008201e4145919b041a467c9c3914b20123a8c08392a8809304e409a810f09c1004608e826f216a45240aa900924d6000c97081b08007000c2388d5f0d39000e008800302d609ea001c26f216a01740d48f9f0022395c0b0914908564514218914307a645340a990091eb612ec0d2907f0c02073401b807b020a020489e80eb122a28ec00182cd1f365b02008c18d04de42d402e81a520fe01ec0d48f9f020a03ec024843301de10dc216914309d245248a69145099e055403183d320120044b9a913d0e4e12dc283848b0c4a453a0c6c26f216a01740d48f9f034a357c2ad936f0d3a45240c681611cae012415f827680bb09bc85a80fb0446395c02e82050ab645240b08f9f0946338a02ec2231cae01743b1914304de42d40da81cb03a2073c0e6907f22964504804807b02a63e7c7a28ce3227a116423480eb05a6451c1ea847b273a1102111c26f216a01241cb8437001a128c8a48223027249ac7cf8155201118060e18f5b229517f628191468a0f48f49338c74856f4524b638161270e3e7a137c5071cae180480481590bf9004613782b721e244e4023857b04220042300c5071cae1ce47cf815f0bfb10dc8a445fb801a04e22f8c00d0275179e1e987930825141e03681e102ba3e7c39c8e4a81f703ec080827c8807343434e43cd8cf60e2c2fa8898872b060490d43918c962dc21b1c50d04110d6e17f953c8667388c5139178865f3bac14c96f9103e50b41e6865506fe4c14248900d24c60d8a196c5e505325be440f942d28ea12446029263269509d6414806f1535068617984112d5104fe26f96c2811f141c04785fb027e06840068601088e09d45448aa315d619e41c5835a84eb0034300824d088e1fb495787a30eae20542f385b51516) (ReplayFast.packedGroup 6 0x2354000891f001a19a40c142c38d92065215ec00d10790ad603c807d2b590a5e37494fe852b00344404195832a24c2072c12901c90a1e17f83cc84eb048c2ce425982463072110c4692241084e84d8299066e0dfc1d284ac83cb04743164195801a199c0c1c8410d3901ee00688bb10c601ec03e8f0480d3195c26184bf0982043c1a680690061029e00080a72afa3ab45e34173801a2a72053c1e3000200fc34280a7032a05cc50d8b390ae64f7c27981f115065adc8b18ef282e706540f181e502fa084c00080a702e601bc01f8a510bca0a640c18ac92a2256ec62f86570685079633a800103c6029c0ca81732b1201bc11081e5021e553c14541e5807e1a140f28f6c844304bc1f4865b2b2505ceac48172842719d4053803f042620c44328a56842719d40f18001014e19ac342857327be08849bf8212844316ec34487fb0f7a13cc7f34213a5ee3c645674195814e00fc0ca91271455065601f819514362ce4afc87f309e63af47bf868d255a528c5a18b3d2752418a0cac03f0cbe19d4afc86992a221d5c73e40a780de00fcab5801d0b6e16ec0538373147a17945fb8bfd16362ffc0068ee912522aac601837116ed029e2dd85b7014e00fc0ca8b8118462c9c52085df070e00341808ab6832b029c342865f07e2065434c88270ec2502c276915324663e3462f419587e256a441340a7814e0fc43428195104e13b48a9892918bd065601f8a45104d029e01f8c21184624a4520403f80de065410980a71f2e00fc639417387ce2fa40c082bd1cd60e0201fc21302e6029c0069715068a00fc2dd8c768427078c00694830b6e16ec1108173049e00fc109424faaa62cf2110d4830b7616dc0b98acf007e2b320b9c00d014e05cca1c9533014e2b4c0b9c68502e6011486b4173aaa6502c86b40a782e60004bbd82a300de0b8c0534213aaa62cfa0b9c001001a0a8c0b985bb00de0b8c5674173a17613cc000800d1592197c0b9977b0b7655645aa4173854601bc171403d807a54741cd839910724c6201ec4af042605cc253831f0e4e4f8c21993411e1210dc01e8627056a04e406a8fb11f52001c7df82a711f9084e75b901d03ea0c7c79086091f6d05ce473817327c5068e57e8ac8821f00bc087419f8d3238ac3a9852b29fe5eea087c5e50aea0a5c04640e5806239ac14a408d8bae3e4c2ed405da06201362b78614807b09dc01e827e809707d41e5403d84d600f40258269079e03dc1e382f1039e40dc77d404b807a012c134826b001a09948eb804d04ba10cca9284e900ba3a6c1e780d51f8607e400e8e7a80bb0f3c274952523ae017407b873d03ea039406f405d81aa13d2026c03d009609a4135800d04ca475c12d805d01de02340c98e9b009a0f1c0d8928b021e0ecc000945512ae46ac88c8f33099a4602026c73d0099043e077878f1f7e5ac40cf410d9a021a72046c26504d209ac006804b007a096c02e91d7078e0f3c07b81cf011a10cca92408d818a03bc046801d2e9e446a046c04d21b203541e08fc51f863ec47cc82ab2ea1017602e82d9009a3a6c8eb85e50f1e366434e405d8bca539201ec26904ca10449d0808d009609ac0068265007a000408680c51d360174a5c836123d9043625286f10002475c086827506c23a6c4ab91ec821b3f0c7df93e509e214b201ec08d0822012c134826b001a09948eb803d094a1bc40868fc31f623ea47cc82a520d904362a6819f223646bc1529184807b0234208804b04d209ac0068265049a475c1d980ef021a00f42a6805d80ba547201ec2131e6e46bc8c2803d14220b3c08f881280bb017412c802704d640740e79318821b31c42068fc308ce29b4508867b07f254741c283a6811b0994a2a405d84d209acb48404d89d20134944404b84d209ac1e7810d00960474134826b001a09948eb80f70046017425c8653021e4d8c09d813523364d7426081a303ea0234018825b04b2087c06f83810586122c98c822108ce467c359828714b1088605994c1042609bc1b08b9118e2171c8b2832b0b221df202ec26904d6003407b810d00960994046822120460174b9981f50056093cb484287800229a45378a2d2e3629aa127ce9b23ae097425080df049e5df43408223078d093e8eb87d70a761124a2a80010af247aa110c43309c10236046916f05b20a1a086c04b04d2003413291d70cb60884086813b026a43ec12781a90516101c042801d05b2084c230424f8096043409d813520ee093a313c4e900960cba147c28f262a530c271461d829e3d6c2ae4617abb60c2c32e46159c32058c7fc460f891637fa306c8c51e75182e70290588c07584c93d45fb801a2b222a6c3610c1914aea5f85bb08d90d86295836118cd14be387979f2f4914b6296870f2f4a01bc2dc8c3c8a1b16ec63842338a1a4cb202ec10b0466068c02e45179c8644447fd44c79fe238dc0a98f888937198434c811b0ea65eb2248c12329dd119e510800114491186425800110a50846167821126d10e9e19492fb0f190e8e32f86f4872f515494f94e6865f012427443018cca1c6c2af869905f208ac3b086e70589080695788150ede20243ac838b2a860ee41808200865b3b742ab4319a80215320edc60503b5088e06d8222828f03d40a3430b82261c8a059d3c70165039630a80e4857b021415e42838cd24c82111c0dd20c1)) (q (ReplayFast.packedGroup 6 0x13fa05fcced1aea0a9c6c340bd8ba2469c151917d088a0a9415d9114816f10ac39181091f96053c0ae90da80a3579c09c404f82ba3f2a007c47b001e470c23b82a300a202140278f4d055644b410c809521c200340ae8fcf02123b0204ac1cd1fd9013e177808501ea4d7c91090e102ba3f3c027800d021212ec09d4051854605248cc82a7054a3d3489680512ece178c00681c0801f17342e8847f08f60b0c03684770a3a003c05e8095016d02f62e685d1010e03fc0e680bf21b2303c9fc92e10a2902de7839177218605747d7926f25c206ba007c3e305460aec0074095817a14748bb8095016e11947a385f70daa02fc77c811125c23bb2088cf1d1e0e05747d7937524de3d040c9915a817f021c07f81cd06aa34a205bcf1d1e0e0a8c60792e1288610947a38f090bee0ad436a8faf0e0605d408a8514812b02dc05e8095181e10940884091854211ec23f848308ee0a8c28e8343055a024405f9219239a052c0cc8f53054e22348d14199828e5edc7db8f1e8297021c0cc90ed01fe073416792212d92052c1f18a91003d0666391810902ba3f6a05fc47f090610ac8e08fb708ee02fc241842b08fe478c86f92e1054605747e697631e960aac89581af24dd02fe2ad80ff22ba12da048c48308fe0a841a2921901220c7c7ac82bc81230a84241847f068a478c90c81010a3a11ec1a182ad033202dc05e80bf08ee0a8c18083c5077e437c8ae91ff27fa10c42a384fd0d3a487c78492e10616172c85183090706465c1b6814716f23d2c048870503e50c06241847f24320f8499690df0602052a1a2c48308fe147423d8343055a11dc21591ef068a0d221a6c3c522ba15749fe434988560f8c34e85e30fb24ff42a4855c868b10ac1f184770bbe1f64854857286873594215847c855b37242158db8854311fc24182a1055a4172150c47b0a3a401423f82a11a3e2e82150cd29016e163c2d282a1006e10ac80880710daa4bcc362834285430a84215902e85430a8c2158f652ec63b641509025054e0d0e2e8901e854309b42e885c505410ad66f0834b2c250a8634e89091a2d066615082b50686120c23f921908f648941f1819923dd0d0e1d9847f09063d6421582bda1be1ce415e430188fe120c08482bd82ba3f3215ac2a10906417423f8483055b10ac82742a188f611fc151851d056a0ab4150902520a2174480f82a7054a3b6415d900685430a8415e842b208d0af621582bd0ba2406a15ec2a3054e0a9476a82bb20050ab615a847b08fe0ab41808317057a10ac8d342bd8ba20af218bc42b23b50af615e842b08890af604383b31eb203d4128842b057a432a180c2a323ca17448bb969f0577014411042ad856a11ec23b82bb055a470c1809199010a0bbc18b80ff21c20ed40ae920126ea3f3a18bc251244255fc90043019b760a8c15382a51e9a44b49b79766859f03fc93a42ad88fe11ec16183e303330ecc23b82ac82eb1404970933f1dda3d041b681748223022478382a72322466c2fb86d50e0604447d781091bc10446280908b25c2422204ac0891e0e0a9c01a845908ca0b848c885f70dae1b8c04a8193022249bc84481991f5d0b0e90891bf05863d2415385d123290b0e151822100a2174489482a523290aee15a83b308f611fc7ac82bb08564c442e691bd23f20ed486d42bd876a0af48fc42bb87660aec3478572857b0ed415182bd1e7a088402885d1223e0a948c442bd854e17448c442bb8fd2185a15ac3b305460712156c7d90ae50a862159020852f0a5c21b91d6852f239c18993e0852b0aec2b442778cbe067a005c00b0d71059e0b384db01bd0916614832b06d60004617836728b630ac7fb8e6f0456290c189978923ea073c47792f504ed08562448244832b4d146354183873605e429f81ad035e507c9f6837e81770e7435c800b230d02e633294fa80fb1a6c150859b003200ac84295cc80f70e741a4829929ae5be404e837f03ae062203ccab31326024450840778a2e05640b18e1a80130b0c3f9819500f6002403b867524761a242dc892700f201f405c847324c252b41568a44817302e403e80792cf6215205cc195030601dc16187f30cea1a2403e9455045601e4004807b102a0e2ca5a85f30c4a40a47da82bc80fb01e40048195030601dc16187f30cea1a242dc89270b7601ec40a884908e61544a81895a80f300240ca818300ee0b0c3f986750d1216e449385bb0ede0bfcb2a83b7070a01e4422895a80f306540c182c30ede01dc00482ff076e0e143f9965500f201f47e387370cea1a242dc8927072e211414a40778012060c006885900ee227cb3d90b1107d01de006885900120b0c3f9819503060ecc05394dd0b763dcc493977b1162017c41f400991260b0c40a87f3032a060c1d986850cea1a2403b838b296a17cc004858f0b2a0a5c7eb84110ae6000a004c2c30fe6060c0ca923b0ede1d5c00480bb017217fc3ea9335277208541ac4297832a0b0c3f986750d121d5ca6e85952b4e0b3a03bc19503060b0c3f983b300ee249ca6e82972ad2256c25280d781ae12bc18b82e2852f065416187f300ee249ca6e800d12a62b3cb3d9455109e08ac14b4077832a0b0c3ab807712e20034bbf8acf049a0d9203bc07b00ee177c4948ee910aa0a5415a956912b50b6624585d4859f0034437429780f201f414b4183832a) (q (ReplayFast.packedGroup 6 0x44432891c481a71a243f987f90e6a1b342d08a0501a62b3a099c1110ca25dd2088c0bb0052003433e94870d0219bc0888c712d462b0c59994a1188104463378e2b01761a0433e84af0a5d02ee08880bb0257003433e94871d3d04460958111026619f45a04133824e19f405d8c2502660ca4a02412b824e19f405d96a30256309409984d10f461802099cc0107de0fc47848c6a825719f4b5181270d0231c43378b4125824dcc63541278cfa17a2088c6510ca62dc435590708193194432a86bf053221fc8b3923881870adc30640bb8cfa1e3a04dc3731801013e435804f1e023c8a005c00b0bc251dc005c00b00022cea005c6750002002c150407d92ae3db2025caff152a2e545c18675296d002e061800b00960d4c0ff843f00fa155405d813501361adc111900c8137002c324967880970e8478b400b8186000400580d90742012c1bb96252a9d002e06180c900fa002c1ce832101ea0c12005c1ff087e4d4c04d85330015032606181ff0192044435c85330135044621f839f095503260ff80b1087e12aa061c0c3095e000406480c5045604ccb12800d04ed032625180c3801a000406180c9094e5104a5c8acb171a5b9c4ec40c9818601f40958001001a510432f88091c564a7cbdd846d10b627c2061c39d108a030c1ce958b00fa0034000944101925df4714957b063a0c3432a86512f16037c87e8c1108020a7c0c584bd0189032606480c3073a562c03e800d03d60314264826d04c604440c7818b05da14cca6f40c980020a82061c39d069d02c6174834080fb01f418880b080fb02c403e82268163030c03e80b10d0a0034064912701a90326061811d00fa02c4342800d01923d8406a40c9818602c403e80012c4a0314115800d0d0a035413b868124fd030e03e828d0a3a0a0c0588029001a0004b1294b9255a1fcc3fd874b0f7a068ca6692cf131901f6146802900fa14e4058800d06460004a5c81672851026e1e583c9071a405203ec28d024e147414180b10052003406180c903f60c741e586b10002589415486af0d361794a5c92ad0fe61d2c3cb82ad00fa143c0bf82250bba161404d81b3023a4a540d1407d8bca003428c85c9097e01f42ee42ad88761e2c0d781ad01120474a66845f155d0aa614681fb001a0c741e586b1050600a46b3869d0c9617542eb878b249e584439641278a7214dc0148127270a186c0a58f352182037a146c001016200a4035828c854352e47b64283816200041a880b100520e7419c82830c260d82141c39d000202c40148339001a1ad409386811c760314bdd846d045652e485940b1a8aa090493080b100521fba058c0b12851093e059822d845a3e12122c1cf2cb102ce0068acd048a46ec59e8329048a31c40598f19256e5e64b3c41c5a96a51a4241838b06521ddc3a986d1076e0ee4a7f8c1301da06f40e24245848a319c0068acd049e2952122c00d048a2b3213dcc5f124631540148c7328d20e2c40e94b509060edc07681bd05aa07f201ec3670079091633286f5167908b650183e48417067419b828284034adc322917e801300241004005801200120fec0090a5107be0048a3a838b002489b419980124b7a0a5c4970d62106208bc1171799050e7048850824f0e449c240d7af0e1a6c10540bf8d3e01ee62d807b017e035c647950b0cfa1a4c63f867d001a2b645eb96190b3230b206bcc5b00f602fcab480d718b10446bc5918681af19f4349867d0d2254245e28c51001a111c75740bf98ae02fc2528310817f02fc06b8c56817f4dcc252806f190902de25782e280f702fcb3d8c5b017e02dc03d80bd0222316c09385bb2c6208b209ac0c901963a02093c05f024d04460538c5280f701ec05e91272cf60444b18800125b20912088c001172901ee311839d2b160e7403d847303f902de62d80b718b102fe62d80b7017e3162080c5671e12471484a40bf98b602fc05e8a4f022204044448bd3168e184c09a85b919050406a2a822b0ace3c2430991c5019a0a040804111911204445e98b4705fe04d42dc8c832efe09340f793ef2b4d04d633a82ff27150446a2a856721223f5c11591c5181e0a04423810182022c345a4880b028504061cb94070e6e16e49178bd4817f316c05e80b70996316c0808c8718b604442dc80bf1905049e64185b9022338bc5a3410180022d341948a5f045e3fdc63880bf8d02184cbbf88470d6a049c1ce872a817b003456340b7ac3219f43498bc5001a2b1c33e9509183619f42cc8c508123048c2c6405580aa0aa41558d6e80ab35241538d4a809f21ac6fd82a9220d003e23d847f08ee0a8c28e82a10122003c02780b7062e040415182e9001a021c215903712e6074c865815d1f760424bb18f2f035e04d402a91150ba20aa48be40b782020ba4006806d23ba4794043903707c625cc0e990cf02ba28547df827b02125d8c02a81af0269013e31882a3038a0f141df838d04da099c1b3804f016e36ec6ab855d0ba23c7c6bd82a919e102de0e28631077e0e341338367009e0f141a690e102ba1ce47e7404fa5c20f14080863105d210ac05b86530e461ce40168111009e436a05bd00d2085003e007847f0a3a11ec05b842b017a17442e6814b017e1c8a0bac3cb0fd102fe15180170226045411080bf0cb9052e329868f25c21c8c39c802d02234f7428a84e7003e) (ReplayFast.packedGroup 6 0x142019c2f3042e04941f780130cd2199c335869b0cda04cc09a824b0ba20d5c0198d81199633ac6b8810d054e069421c819309d6107c02f851e826b004c34d85d1058d04ce12f858f002636046658d931b2e00ec7684125802619a434d866d04fa169410b812519d636046658d9d0bee3d5c36b842b0dc63664267810d06ae0a8c8b084290ba2365a092c2170cd219b4a32823526c103f66c8846f19d5039e01d80391a9d004e00980850d36192c06bc0870bb5034e4ab8c6a80a3035c07e40138cd2199c335866d01a6039c133826d04e60144009813901aa33e467d8cf7197e00e4074815702c601c40798d0b0daa4c449798d0305ba083c2158d068027034c073827300a2099c333866b0026330c09992e1024904ce073827304ce004c0698cc300a2199c33581ad01f20496660815919ae13fc66386690c961924333842b095e04cc668401381a6039c139805104ce19a432586490cce19ac0098d2f024a03e4688815b1a8213fc21584af1a7604ce2d7859706c231c2092ccf7035a054c9708d108027034c0ab815d002606b49708cf48027034c073816302ae03a40c9827300a209b4333866b0cda52cc07c8d231a2613fc01c8d3d0a8e1b5c36d86e30e32049408581a7027e04ec6708d1d0032024c2bd9045054624246908d170aaa007c00996b2824b03a40c986671a1e06dc0f98111876615ca07cc66b0cda4b8426b40518cd61a6c3368d4719b604940ae8d2508064b8402840e781a6039c07c80d7999634cc335869b0cda035c0ae81d3021a0146084805081f33674325864904d2000c2168d930b2e16bc05940e78cce3674069811101fa03e41348003026631c409a80e68267034c6ce811101fa19a4325869b2d6a2e2424f83608223034c07e81110c961924134962d171103f6699869b1996035c0ae92e90219034e09980d301f904de33486670a9904d62cb85951b2612546cf40e781ce037a069c6490c9a036c0e881cb0c16366c28a80d303ee049a07ec64b0d365ad433381331b3a03f4334864901be127c246854c8267199c2a4412d8cce19ac0da412b845e2b9a093c6690cce1a1c053857881af035c68d412582ae09cc66d4115997e055c67b40d38cd2199c335869b0cda04e406941118c96192406e813681ef035467b40f38cd2199c335866d01aa33d2073c64b0d365ad206bcccb02ae34ca069c0d5021902ee9578699102a0712055c6610d321d4c95787570f1a0e2c84f8151256502860918200813b17d416040098cca58f4004409981ce0aac181405f80fa026404e805f017600340f180a1128a03cc303830e81430264005805f00fa078c04e94410156003406b80d301ee2cb408884ed129630fc4e68abd292e501c17f822b0142291a080c1e3134627c4a03898c81ef026403e81e3013a04b206bc00d0016026403e809d00be02ec23a81e301ae2af47b5848e81af0314115868501ae1682079c1e3159230745a88c9713d2325409285b92615035e4f8948b0a5d0266a2a822b01ae026409940d7813a035cad58f6c81af4eac784409981320a7c03e80bb0ace15ac1708239018902662b380bb0bc25f1433480991fae052430c858907d639ac8358100813302749e3807d05321a1402f85e10ace197ca2a822b0b0e47141f78f6d148a026c04c8582813b02ec06b81b90bc2184c3a8800b23e252b448982190b4e102c10588f680fb017c053807d01e615b48e2809c81e7027402f80d3001a4dcc09380a70a565eec0889562819b3754125409f866a48fa04ec0d7001a02ac04e812b002a178404f802d12d1027e05d805f0156003404e812b002a033410d80d70cd2159c123813502de178400586851e264db473583a52d02197408a8891066224440c480f701de03cc04f40f7835603dc2b984ff0f1e39fa09acbe91cd641aa095d45501af017c053807c819b033406b824728a9035e05581790302017c069865f017604ac95787f301ae01ac29e84210e41035e053944102224ab2066c0ab02fa020c02f80a701a6197c0068585028a08ac06683470c264e143349441033d03360a28083015605f40c080bb01ae4db4784866926260de406640d780be029c06980ab013a00342b4824b02560cd406b8134828b02ac0c0805f014e034ca2a812b02d204d6a2081111ed9027614c85e5013a0b248808315047e04d420a8087042504d614c85e5013a0b2411f9101062a020c09a409d810202740518213026b05f40bc84ac8157017c05380ab00fb589403e40ab817659eca2a8239026a0514b5380aa828b06e4a144135845604ce02f800d2b52157c3bf41118d0a044488285b9192d04ae02f8127814e0c6a088c68509da14bc0a240d3817611d202fc00b01a6044402f96790d0a15cc6ce405f8016017cb3d83608223034c0068111024e219433a959f1112286a093c00d159e2aec59f411189961202069c0bb0c2200a430385df09521acc2d18535096a0cca00ac027002a5f1412540bb8222034c00686810cde02ecab48acf24be02ca05dc1110176034c340866f1c56003425797ba8223049c069c11101a613c409581118222178429241118cfa02ec01496a30d0231c43378b41258231aa069c67d184a04cc05d81112ad200a4006867d290e1a04337800b177204d4a2a822b01a63c24066828110121f9c94f86d9118216e4a5d8ace826b)))) (q (q (ReplayFast.packedGroup 6 0x3a468f871d1a41035e33486670cd619b466f80d5022a03ca00fc42b0082013402e80630b1e00cc21880470c92193400f9173108e144c05681270082007c395805d05e6009c00e80330026156c4b5853f0fd209fa056c01319b236d46c68ed11b79007e020805d05e6122c2f984eb004e0074019869b015a3f4c06b805501ea051c78f822101be156c00d8dd902f6007a06bc0270cd21a6c06b8109248a038c1c29086821329bc2dd8a7881c719a4333924512660004233838f1459035e333824d0c9e19b453d8a11144a0ca45f0838506f615f2056c027003a017402686490cce122c019801304fe02b407a900d0ae502b602a86670cd6017c52c4055802601546748ce5054a339a031c2f3004e00cc00986690c96199c335869b09aa017c208825f058a176c00c906d0442015467480d719c9017621580410c92192c2d4869b221d0166325869b05d6175a026c5550cce19ac27f40418066018a013c02719b600cc21880470026363c2b186d50f02199c33580410aaa13fa020c42b1b6e10c46d683d31b9611fc20940278c961a6c02c8dc719b6010401980270026363c6ac80eb007201c436a86d725e61b8cbda8d6b021a0bc46ac80131b1e1a6c10f804d01fe03d46a382cb19e64a2c9e781971a55013604293f51c920172013ccdb008200cc009869b0b1e009c21297b11b1e011c07580710dae1dec69484231b82006c1e8804d0806133c1f9845908b633cc07a80ad224243a471182c4809b19ac33694b2804f00cc2c780410872004c13c8e4705e2009c01588c31cf64cfc0e7804c80c3192c34d8059890a0b62020ccdb008201642c780130c961924071842b086216bc6db952b1b5a363c17983d301d634f436a86dd0f021d1420d974108fe37046e580870dda01846a340e380663562020c0331ab2336c0718db700720164071858f0026192c324812d1b1e369c2d7952b01d60b4c02082f300e2042407f86d51b961e043da97411b8104b60718438821307240844111802619b40388163013234c40b0802319fd038e0198cdb1b8e5ec40968d590072004c6c780eb00e21b5c37184a30d365e6420180e319c6058c6a340e39ab2004c6c786690cd61a6c1658cf30556025c11b8a4080b3016401986490d6e336c6ac80131b1e038c307810d81c235f2084c47f03dd039e00980eb0132338cbcc8cfe81c7004c66d8d8f1ab2369c6e58dcf01d600e416981c9090607ba054c0a9012d035e65e80e119cd026600980eb01c633a2031c01304f10166325869b00b2021406b4059891200cc0098059008e36b466d8d8f1ab203ac03180ff0ab212dc22c80710dae1b8c3bd809719e63c7c6e083d507e60264215960d1b6d026634d866d1b8e133c011840280c7004c6c78cdb006635640758059008e351c03886dd0e8a09e4030c0131b1e369c1da82d30c9e512c89780991afa0a8c67982eb0e5603d410a837c808f039c66780471989016621280330026336c6c78d591b4e36dc075803900821bb42ac935b00e2116423786d719e61b8c04b404199b600e40098d8f05a619a4335869b1a8e06ec02084791b8211ac1ee846519e6568c0cd84028083336c0098d8f01d607ba019c0130cd2192c32486670d3619b4019804100b2109402882630b5e0184638809309160afc0e085db1ca60a8c14981091b6e370466d8d8f1ad6018c23c80eb05a2043435b8da70dda351c0dd83b503310436019804104c619243258059084a16bc030866718e2024c3368669057e014434d81c10bb6042466d82b919e600d46b580131b1e0b440758db71b8211e41b78e891b96351c0de81ee82130fbc7ab866d0cd2199c248826e812722ac46c40618066010413186490c96016421285af00a219ac02f864b0d361eb2020c03300c2010404940fd8b2e31c2049c0fd026d01060208033002619a4333866b0856335c6c58da901d617dc36e87450212342c13182b51ad20a8c1688092821319a4333866b0cda035422081531a450106019810d199e010465f815502be33040a78cc28083004c66486690cce19ac33682631bc20ad409c8cc702120a8c0c982d11982056466181a9197a01040888812821b004c334866b02b604d41318de1056a04241518d191a2a0b44086413582c605840ad8cf5029e33da099c5d326890496009816119fd04360868741266617dc0ad8d1c821b03ac333809382220c0a030c0330cd61a6c030842b19b6371c04984031bc20424081c15b1a49024e030842b1b8e058466d40618066004c34d8cdb1b1e36b46db803b07a6024c20181531a4a098c03086d70ac501860098d8f01d636dc33486670cd619b46b594631b9e04346be806102061a2c97095e701a9043604a815d1a8d024e0098d8f01d619a4335866d04c60ad409c8d6b1bc20a8c0c9856302061b5c03086e31afa024c15c8cf281fb192c32495c680a319a433583dd08ca103a019c033199636440288d9d084a364c07e858f0b265ca46cf40fd9b2210946c980131b0203ac334866b0d3619b407e88c507ba365c28d94b3021903f60098d8101d6364423280fd2836365a028c01304f900ce01980130cd21a6c3368d811996367c16a803b04fa367410b86250bee5cac36a82a30f020d5c46e810d1b2610ac0b08d988067004c13e81250cd2192c34d866d042e00cca3282b90bb60fbc78f84390ab6) (q (ReplayFast.packedGroup 6 0xdc00780210206371a010c01b094a12bc00986690cce19ac0108d8b01a6026c1f880a71849008601b803b003600840e486490d6e1934009869b0c6a129425786230cd219ac33680eb05a626cc0f782a308f618140618d291aaa144c2bd8578804300cc6e2400f8036004c34d8635084a12bc25980370c4600840078d8d1b56369407582d30bee1b743a283070fee0eccb9b8d4280435034128400f8036188c01b84b3095e004c34d8635008e109424f86490d6e003c6d08d831a6e369c07585f7039a49a400e86dd041216cc3a283b3059a0c1a007c01b0c4600dc01c84b3095e004c34d8635008e05040e4804b007600846c580eb05a65cac00781ee8043006c009869b0c6a12bc2598039006e188c32786670cd619b40108d471b1e073493480950afe0824b38907d1afa16041d982570ffe35aa010c0370076006c009869b0c6a129425784b30072193c333866b003a008469881cd012a095c2bf8125041241f46b78d5d0b02338c04c8f4e804300ec0e4862301d60b4c2fb81ef0dba1f4430286690cce19ac2bf93e50a4600842e1404b884a004c32786670cd65ec46c28da91a7200740e6809504ae08242bf907d1ae635841d985810ffd011e212804702c636a2023c01302c6362c6e3801d0bee094436e8f551b4500e600d80330036199c3358e5b1b3100de00d86670cd600d472d8cd6806b006c019c6670cd612bc3c740278c4a0bda00fc66b0cda04e200dc0130cd200cc013801f006a006c66480f304f200dcb868cdd0c4a31a201bc0330026009c01a801b199203cc13c86690cce0134657862500c6337200dc01f004e00d421c8033008e004c01b8d8b1a9636142bd81110dba1f4413c80390026352c2bd84870cd2199c335869b1a52108c0698d890036128c258904519d2104416280ae807319a4335858f00a100de019801304f200dc0198035008e03ac01380710dba1f4400f84390cd219ac01c858f2e1a012c3128d5b1b5e15ec028d3450b7d012e2c7801d0c9619ac34d864d0b8216f491e825d00de078c4b585d51726303a01cc037006600d402380270cd2199c336826f1eae013401c862505aa32bcb95822f00950136325866b0d36017c0d0910e8073009c01986670cd23d5c336826f006e00d401c804b9a9e133c2a940418b6a143201cc0270cce19a47ab866d04de00dc01a8039082201040708d728083133ca0a4039806600d402380eb00e21b5499c82110822018c6bf4037806600d402380eb004e01c436e87d10e8a007c6ab8da90af600dc6dd8041009601343128dc90ba200e2026c0b5082235ea025c58f2e1a16f43128dc8806f00cc00f8d57004e00d46d4857b008e03ac03886d70ef610e42438013208a0f5467883f507ee03d422c84b71b3200dc13c82eb007303846bd4037803a037c01b855d03f21fa201bc6690dda14c46a094d502ba45fa01ac01f004e00cc212804100b200d466b8039006e36ea01cc0131b16355c334866b0d360f742358465009a568c1658cf1018a018201bc01f006a335c0098d8b0066355c01c85630daa1e042128db30082009c1ec8ed125fe163c0318dc8806b1094009804b00a200d4461803700a603a40738d30806f00cc212801f0cd219ac01a88ed00a2012c075803700721c24459866b0cda5b0a01bc0eb084a19ac3368d510e1200dcb618cf880a700cc02080590026361c6a58039037e1c7201ac051009600cc0138425002619a4333866b08b2128c2378099006a361c6a580390e3a454c2da80d2806b02640298d5119ca00d438440538072158c36a86d70ef21b8c04b8ced08f20f642214051809600cc009805108b211942378d551b1202a46774051809600cc01384250082016400f801d002619a4335805101ea5ecc23580531b6235546c4840f0072158c1e886d50f024bfc6e1848b096e29940b18d3e80a319a433588ed009600cc212804100b2004c333869b0cda0b2c028813d018a01740518d4b19d233fc04580790256107a051c033018a1a6c00982cb0cce19ac33683c1004e00cc062801f11be018633486490cce19ac33680e10556107c836917319f9017634d80130596199c335866d1aaa36246778d090556107a028c0990026064c0268d551b1233bc69e936b279d0136334866b07ba0144ad1805c809700cc02080590cd219ac0258cd507ba11ac23280512b46013402ed2371e4a06ca02cc2f300b1012e02580270026332400f842500c2007402e80f52f664d7c25b80df03260a8c2a38a65198615743a181dd199901760198cc500263324333866b0d360b2c65e82ab2e3901366628013199232f4155869b059619a433588ed0cce19b409e80c5083e32fa025c42519a20f6423c8033198a004c664845908de32f404b86e10ef2110a00fc4eb004e007401980130cd2192c333866b0d3619b4326842b0862011c020804d00ba122c17980630b1e007c16582c501ea087c06f88470ba20a6428983ed015a049c251855b00960f2c051819101ae031466f811701ed035e07c81ac81471a6c00982cb003a035c0ef80a302ee00c2025c0130d3600cc162804105e61744013801d09160b2c07a80df0be609440ea80d7035a04741c280130d3600cc16282990502009c33486670cd619b40718c6b248a012c2cf8ae881c7011c07980e31a7215ec69640f3998a15ec66740e382ae) (ReplayFast.packedGroup 6 0x27842da8694809300340108043095e58fc03d8049153e2b5c56c81e71ffa0e2c542404b89fa17bc12090f28093010ca84811f282a154cac18afb0456225c064404780f6003401089e717b22b6ca548b4c808b3ff456b4043801a010cab48045008e26245648ad503da198405f8c5b29e62a12023c0bf13aa2cdc62d94a9008b008458689b7001a391454f404398ae00845e2800d158e010c02289d500f619940f6800907122bea022c043001a2b244ef8665023e4a040d140438086011472280bc808b010c5a2800d150a00845868b4b03da19940228b47256a202439795f9070a4a7c50e876f1dd60ef419382f906790116332967b0e5e2872021c99f001a262401089b713ca00ee004807a806b000c9254029823e048c4e54021806a008401b802904820312014d373006d008601d8037001a00a476288090fce4a7c3cc8f0928aa17842b383ef080a0ff4115808d05020084a7f898907262ab201dc00d0076282450e897b1f16290a01dd261006d00e600683ad080e13dca2a9457009100de0f18c52806b00a462c4033966e57a460d4029a3ae13ec05e8c1b09d63de44ea402398a655a462b4021933e28741588b1c800b001400fc1e31791004e0068aa0800b19d400980051c56163c2dc84a518dd0016002805f003e374c00981e30cea197c8fd9358803f03141158685001a004c2c7865f003e040401090e704dd0086062822b001a078c33a8689280e1fcc5058aaf159e1cd417f82b2803f02dc002c00503c6197c00f80050026163c33a84a50d0a0d7a009c00503c6004c636401f818a08ac00690e715d1006e0068ae8802738bc059801d001a017c34086132efe211c00985e30bca01ac35a80c5033a124c1d284c9042e49fc80583571d9613a2009c0b31222211c0f1801313b2003433a8acb2e123172009c0290946303a002c6750cbe4d6400680050d0a004c2ef801f05f20084011824d1f6e17cc00d895c80470ca417c838b29022f82010c1e3000a0034009801f05f2090c571401f8c460e2c0f1867511a20984b2a87710eb2007c16f95a71595007e24185ff0faa1efc2de40138cbe550c1c5802703c6003400f4005802600341c5800503c612bc00fc9f329522b3a009c67503c6004a00dc22b07b5004e00980c50456006c40e876f0e9653fc75685fa80370034a938f6a80270e2c00294b9297a1294052400f94422c4417f865f001e00345438013070a0df41bf832705021c2c95b88a7055d004e58882d71441003e510800f001a2a1a007c69f0fca06045a382ff0c4619c4450865f06761c2c86b838503c213ac0078281053e0abc0448013296e51f2009c28b025e06ca007c37b064e1c2c95b815f21ad00162dc8e9680070014001842d2a56004c34d8635001e199c3358c152bd6024c1358d9f1b0218946ce400f8006004c34d863500060014334864b0c92199c0078dc71b3209ac2d5854c801f001400d8271001d006e0018005085e54ac33486670a9a3672007c005085e10d4001801b001e373a00dc003000a10bca958136801f00146db8dad1ab209ac4368d6a800f006c0b24003800a000c1388005086e001cbcc8dc7001e000c0028021004609ac00f40238042000c002864b0c920b6c334866700661532010c42d0009001e0078003000a001c1358021085a007e6b48dc70c9619243338db30b5e03f200dc0910df9001e00280130cce19ac34d866d00360b2c0038139084e1e3cb8e81f71fda0152003c69b0026006c16586670cd6001cb8e401b8cce003c3348035003e00dc00d844d19f1006e27586670cd619b409c8023003615743c74037800a13ac335869b0cda100c01180431a8e056469240358866001200fc00509d619ac3368d050046010c69c81591a39001e0098cf919fe0aac003400f8006003c0f0801f0cd6017c002806d0cd219b42e9803718862ba45ae812302ca1c04aad401fa1ae00dc001400f8cd6017c2f9866d001e147400f80350fea006c43a4035801e000c0028013003a01d45188174803f00840018035003e342c01bc6690cd619b409940358036003a010c4370009006e00180050026173c0ba400f8cce19ac00d8021006a13fc335805f000a199c336864d084e003c0d385150f1e049c6e24035803619ac33384ff004204740d6801b0cd219ac05392e112ae348c0a88d408043006c002801f086e003c33586690cce19b406a400f801e342a00dc005086e1572007c6670cd61e3a001c0050c9619243338437085a36746cc8d93001e000c2d785972f5231c2007c0051b3a10cc6c884371b3219a4333866b04ca35342bd8194800b006c324800512ee003a002c005003612bc009869b029618d2007c01b095e001424480130c9e199c3358b231aee10641e5800f0042396c6d140218cd619a4333866d2f32034c02280a7282a2e42007c6690cce2484053893a800b006c333866b1cb6006c0198021001e00dc0098dc51b16368c6d980eb05a6072423f8004804319ac00d84af0cce063400d849f096600dc009869b003a18d41288255006a00e2007c037003610940078021007634740ad8da880770e14009869b0c6a17cc25284af0cd2199c335803b1b8e034c04d83f1184a017c1d594388077004c34d8635093e12cc00e8255006600e669181571a81008600d80210066368a010c01b084a00840198da88043))) (q (ReplayFast.packedGroup 6 0x8cae89527296a0ca4004880d1825003e00580010052197c02e8051255e1dbc27b96b70e3607841c28c69008a31b4b2a800e808b4b940b7829d28bd002e0058029a4c20172005c05d1062017c000802900ba197c44d80c50456202494f800b29fe2cea005c65f00ba226c0008029008a003400580c50456018c27580610fce1b6495788150fca00445648acf1416006c557898d2366189415940638002435c779801a80c3017444d80c52a8a003414490e2808b0034014805d1136031426482b700c613dc01b9457052a092c7f5809f07360a3c1ae818a8053018c005805d00c213dc014804480c7017c005805d1136141403184f700de07fcbdb8065025212c4097806912c101be02e806300163d7c44d850500be4dec00684f7018a08aca2b824b042e0a24197821d09c6194c006865f095e10942d7819e80d316141458765042a144414d80b10bb9018e02e926100c3002c7af8f6d000252e202fd12700bb017c03083a300b9018602f945504560174a978ef280bf0004240405d8996003456580018076000202ac51300210006000805480b3510c0084055814e014402c85bb001a2b3c02e80552c562cfc0559553146d0176028868500b216ec02f8c1527850166acc954b00ab15dc00680370bbe015420b82851c5e010a02ac5770b76187c637404d870a117449d404b8f82004201cc43f201a03d4b68401f80960152001c04b1796007c0018a32803f007cb1f8039179202cc2b08b0b2a021d3c3a487c92a3e155c25c83ef07e20132029c22f0659012e0258baf09462f1c0258baf11362ee40068e1f1539012e00f804b178e00e45e4963f09fa02cc2da8fb325462f3c329872507ae0fbc026cee31771012e0258bcf00722f240068a9d003e3ecc27d804c809705cc01c8bc9009601365dc83f10921012e01c8bc92bf21ee400f84fb00a62c2cac1811d21c600440af854e807349845dc800d153a048c01c401f979a007c5e4800d00b22a7200fd57d0d0a01bc0268baf003e2ee4b3a8924803f1a1400f804a80b355f4a2a822b24c216c45dc404b809601560288bca80972f342dd868d00961fca00fc01f11ae13ac2798bc726f62f240068a9d00b201a4001931517960a2c02a810f072a2db202cca3311ae13cc5e3937b179201349298889179e02dc5e5405586d613ac02a803b1465015600f82a311122a74098806480a713ec332854b1f662c2c5e795832a8e57da026c5bb014e12bc5e5404b801a500454e4049ac7e02ca01ccf0907de53ba00fc9b50d0a007cb3a805f179e40b43f9874b177204843cf84d30c8a0cfc0b9401f936a007c01c8bc709e600344268a9c8007000c9bf4047875220bc1274043aa1a2cea01fd4b9273100de001869c80672b4408f89dc8053509c22b8d668047000c007918f16b100862fa87da80230034563802100220f7c0194011801a2b1c010801123ae13ec6298c1b083a293c1b3829680232f140068ac700f61a7c02382a30046151c01b803f002200a4026403f806e00841ef8c52806f008c0f8804700f61074117803f165220c40e18b4a804700840218023006e0f7c5a340378046010c023807b0042012402584f9006e07943c6404b98f631f4ab4828718fd012603d80470046010c0248c7b2ad231fc379835a809317f401040238086008cab48c5280470084024963f008e01ec0118c2d18560a1c594404980f600445a24023966e010c03d96170e921d2c920876f296a09ec2fa80228087011c03d80210086014402984fd00960122029d63f00410146001918e809700dca8040498aee011c03d8b4b277602745a44043808e08bc03d804318fe0d6c5a24043808e08bc7108831183900fe194838b0e990046008838b0cca5872008c38b12723074b0b81230e921d2c00892410ede52d4a3483b707720b7c0de848301da07f2014c6650766316c01493971862387c0ec4029943a290c13a8a5a8043000c8c78020804f000c9c24021808631640068021004e2f5c642893d15b200ec52e803f045e151c5a5807b2a7a2574ab795fd05f60bf40e3848303f9009e0138c59001a010c0148a9f0076282417f9631271500a662c8029004e5dec023ca4f0077000cb3c40298042314a013cc59004216ec5a3800d15aa010c01d8bd2804300340218c590cbe00840148a9e8043011c5a58c590042009c930807c804f51541158c59008e0124b3d8c5b0ce2012c17f810525ce009c57d404bacf62872024c00d1509011e03d8c59001a0e2c0238ad9072e1dc41dc86f30df655ba023c38b18b219d4b3d800d008e080c504957704c251543b785f304560832023cc592cf6003417f8a09072e515440b822b296a1894a0340438996314c0008c58804f1784be28c5918b6197c0108f0928aa5524115937305ca010c1c288090502009c1cb9251143901160ff97b703064e32021c5670bc2052404683dd1e1100de1c587490e9649043b794691f020ee2014c6f516190086021800d004200a425180c50bce00da014c0210cbe011401480472a320312023c4a300850116010800d131208ec55c402180422f1459b804913aa079c02180472c7e01ec00694a907160112024c9d500f6012ca548049009b2d1cab48b4a8097010c00684af15b1012603d89d52952275408f804901722872024c0470092010c25789e500f658fc4f185f50096) (q (ReplayFast.packedGroup 6 0x25e3998000812b4a5c000408fa54a0002045c4fd000102269518000810f19fc00040858cfa000203cc4fb000101de0028bb880eb00141d44071800a0eba037c005040d01a60028aa280cb00145544063a58a0002030c005161d017e27c800080930124000405d8dd6000202ac0050e61013e0028a7d14fd010600283a909ca1372014c0db019603742448028804f5864000401f800a007a010c62d000100160008367000201048eb84eb0142008401389c9000200840028c1d008219948eb84eb299100fe4778000807b0cac1948b06806b508461340278002013c0fa81ff007a475c473842b11de4b142fc8653006a009c3d4935b090a122c02a803f014600ac030403f8002013c8eb843711ce00f40ff802726b63b1c1e192c50f52122c32a842b06f6104402240358002475c962804f03fe10dc473803d001a149402e87a9006a4dcc23881b1007e0334352405d8002475c96285250caa10ac47380dd0916017c1be805d036200fc030c25f0089017e00080dd23ae23bc21b88e7009e0214763405d800212648eb88ef086e239c99483c7261a05ac2a0404f809e47d40138eb712c1013e1e783130002013c0be802125c2239c013800d0762241c01f93710d49013e1e483cf05ce0004477934e808b05c4059403d807a0002020c001007a00340108ab7004e2aac02083ef07e23c24565404180020034567945b01660004006836711de2b4c39284cb159500fe00680212b9d00e612c8ac88067239c0004029a06e029a010c00109f6475a00ec09706f9001e09180068013287c0048a668027499c000400b81060072000c4cb00c60004010800b045e004ca7f401d810e0042007c097001e0ffc04b801d013e4b5cad84021807600a200ec0950136004200dc10b2e89004eb278000800b17c4006800500c6560c02f400b801a017a002c00d001600142f8806880170474b6881ff007600dc238976701de06b4970800b03aa241c21f83bf2e9625aa005c11d00765b4407781ff035a4b84bb3935f21020f2c1b382670bda002c328858b0002004c00d81511c6e15ec716401b9c0615ec7074013823a05740a984c70af63fa2005c1ff00161274bdb842b023a17b418696d100764d7c0288039208651cc784854c801704740ff81ad25c200ecb68800b01de1554284400b823a460c01b4005823a46a40448e87001a00ca001c013000610c437540038812132c01d842500260fbc001800129121b7c08e800d1136006c000866100ba01d4ac1800b121e0012001c42507f610c400184b1113610cc009801d1d62096c2d6802103fe022ca8a80b100f900862b98a4880071094204801329120144203800108621094010889b096e03d49fe83fb081210cc3308013003a0fbc0308045001a017c020803f00060a2c271812904b6018c13c95531f0e00a2001c003121e00a4423910100f100fe01f84e280830fbc947403f803a0154008810702161a042b8803080430fec06d804f25d2137c02b84330026121c24585ad0196163c00e825b1d621d8c102804100421c541d98267028618946eb8bc3007e1dac3a3404f8866004c243848b0b5a036c00e843108124c3c284928d04b60a2a020c2070ae61c5426f8906803719843f3849b0f32013c00583930009004e00983ef080e006c03880010ac20104006805100de046a00dc013080e00040208dd300c9004e02880ab0036004c219889b0862475c7d987b726b60ebc98795d700fe007c1c58c768037004c59f9569167602cc1f784d90862374c271811d08c6014c50d4013816a004c2038b3a802702ac21284330862102420383fb016a3ecc31191d711361edc9ad83af0026006c00f402180ee145c82e81571d51006e3328fb3003602ec656401b91363ecc311935b09aa1edc8eb83af0652006c64d801d0042391402689f6804319ec194822d049a07c4719401b8bea0e2c5f0824d0459004e31184d50026003400d8ae3071602b4010808f05f224b2056c22d0716006a055c407015602b405785d9016b16d405940af895e113a056c4af0a9a1994316811d219102ae20384af01662cec2da8b3e8153121421e40a7801e0152052c5010a89028e280924680231464008409d830a004204dc455002102660c38010812f06040084095898a0042010c6770041024e1a58602811b542c1b1408b80760c22044c03b276102161e18244807b003401e407d8106085202ec04f045e017203dc17f002100060008c6a80f300041184033800200ca03ac0010a0d01c60008c7080df0004b25406980022a6a032c00118e9018e0008b4080c30004631405f80022b4202ec001147d013e0008ab2808b0004600403f80021702014c00114b1002e0008a10800b00044c9400393ba0006001800b0002132c0028b3a804742749058503240900565488010801f12fc0084003807600a4000803f095e003c02e800b00020034014889b0d0a000c00a8a95159e008c00d819d04de114a011c001001a282c32f92c2802b017444d80290002003c27b865f10124a7ca66811d00c9000e005800d00022a840018bb0801f002c0148051002a003c00f4015801600340008685010a0204425801512360da4027400f805200040068acb0052017402880010cbe20249578759102a003c011804505fe28845378e2f0c3e0d82022c029000231a2011c00b0002) (ReplayFast.packedGroup 6 0x51001a000c0058005024600046138003000a002c0918c2300060024002800b024601dc0078151000e427c3ac8771076e0bfc001803b1481003e001800b000a048c03b95850013000c002800b024601dc1c5800302462c9a002ca8300022b4c002838b003d0016004800503c2000400f8ad3159e3ff40244009800a002400580011592004c02780d7159e007c007801115a600940594011829e41040a984371d21003e9038011241100160018a83001600040028ac90026003c4c340138006008c55b400f8006047400f81f115a62adc33c866310321484025940f15250016005811d0116003c002861d0a11003e0018986800b01cc00b80050162194432a84b1011602bc000800b023a15740d6968d08664bbc0eb807d085a020c0528451008201ec018822905220bbc116800f15d50046312802a801700ec005400f815e2bbc03480131511002e006801f00162a0c0018011001e002c1c58ab70f2a281a009c00300260bfc50280cf1419004e001838b079a0edc08c8abe8023002c0008ad2801f113c005c03b2b0600dc2a985e10085001e0018b268003028c27580070002002c001820100ed002e001804d0016005460e4001803e000c006804d156e198c0008ac8800f000c007804d001a00e400f8003001a001c55b400f8006048c03b804d001a00e405184eb0017021418c40078cc60002001c097001602f432a802f00be4c5427080032d1a1574026802d095e0fec0078011000e026c6ff80a1001a117414783828023002c00184af017a195402f968d0aba013401680b91e5248e4069400f80be00bc27083fb11364c54010802d010235b40d380e52241001e93080030016017c01784e1086602f432a809500421574016800d1e7e003c14785eb000e09e49db81e8801f02f4050805f005e13841fd889b262a02540268003005a06bc22e80c70026003a005c01d005e01e427083fb09c64c54051800b005a004406880db01aa117400d80790146022406d8655015a00b2008c01100a201e404486550146226c01687b701590046017807909c20fec27193150146226c0168083021600c400c8079005e4c5427083fb09c6042c04180310112002c07d8651005a0a7c060400b805e00b4005801100b2029c04c809d1a5201e444d84390812028c73385850052149c00cc4b7016e0062008c029005a004404e80270a8500460168037005e004401384190b960dfa017c65300f20222016c027000601e403a8ea1019a01fc00ec07908660072001c0790006007600e84e0805707c41dd8fe6804b00942fa8051167d009600f8025001a0e2c2fa85f3159e55a42ef863505f20edc7428aca804b007c3e6929f004a427c194866507164d5c95940258cca1da2011c4ef0071000e00184e3003b194c0444003884a000a003c093000d005e1358006800b09c40034003800603fc05d806700b1000e1fd889b01520fec930805707de03fc00180bb0112019c32a80a1001a00140648016800b028c08e800900763ac404f80750046030c002802f00a602fa00bc00d00ce028c00480c500de17ac25780e30c42097c1be804680130174070805d0ab6002200ad5e91671002601d8015007e129402e800d00f200d422384eb03c2002200ac05d007a037c0168017004a00ac006803500ba01e422380b509d607840278d771e26005400e803306e900fe06f805c803b003400e8ac91eea2e2a01ec05d0862001c01e807300ba003401a8079088e13ac0f080e7007e0234bbf861300d608f4078824d011e147402d8385023a0dd400684eb003a2b2478a83a7167100fe0068079088e13ac004d2c7001a002400e403d80ba003403c813b2b62072c0554035aad2159405791c501b900ce290844b007a00d2004cac9001257a403040099592198c019803f0012298a01fc03f194a585c93c881c807f50743b7874b2c2d00ce5aa9605143d007604580791839004e06a80711b2a0bd499d843d0bb9001e02880070e46044c016802b261e036c06c814f26221ce406592e10026018c043825f0c42108c1be817101863ee2009c0330026001c01f872300564c3c06d80d9085e097c3108044800f007c01980b3007e004c006800715a62d0c03c95e9184d001e003956900aa004c2758079003a019460e8c611672024440a941080cb001c00980792ad201945938c2303e23a4a032ce1f003b0034003801300f219dcab48acf08c62adc2fa838b0299001e00f8065001a015400e8007159200e4ac14007800e0194006801d088e583a032c00d1506007402a8b391c3e2c9a00ec0790025001e006803f15a6007c02a801300f2003401f84eb1686309c63283290246508403181f12be619540038385019a0074036806f04a501560458012809f02dc02a402f809e2a3c0324019805e006412440019d5e0002026d50b00010016002804c808f001402340e783b60002071c005227d0386002931c81bf00141198000811b0004002808c81bb0014aeb40d7800a142a06ac00509c9034e0028324819b001441740cba3be0002064c0051fbd019e0028066818b00146f440c3800a24da05fc005126502f6baa8000817700147ae40b9800a3b3205bc0052cc502d600290ee8163542400040afac7e0002056c005238d02ae002932c81473ecc00040a182da000204dc0052705)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37955 : (runProg 6 (evenMask 217) (s37955,get4 s37955 0) p37955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h61 h64 h76 h84 h91 h94 h100 h104 h107 h110 h116 h117 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37955 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R Z7205 u28 28),(R u1 Z5 1)⟩,⟨Z804,Z5055,Z7783,Z804⟩,⟨Z1746,(R (R Z5723 u43 43) u107 107),Z1746,Z1746⟩,⟨Z2850,Z6749,Z2850,Z2850⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4311,Z7326,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,(R Z5316 u91 91),Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z5822,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3055 121),(R Z6845 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4562,Z7509,(R u104 (R u71 Z370 71) 104)⟩,⟨Z1202,(R Z5426 u91 91),Z1202,Z1202⟩,⟨Z2295,(R Z6130 u28 28),Z2295,Z2295⟩,⟨Z3439,(R Z6949 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z635,Z4935,(R Z7648 u28 28),Z635⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5542 u43 43) u107 107),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2585 u54 54),(R Z6494 u28 28),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3642,Z7069,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4060,Z7241,(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R Z5216 u91 91),Z7837,(R u65 Z851 65)⟩,⟨(R u100 Z1797 100),(R (R Z5756 u43 43) u107 107),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2876,Z6768,Z2876,Z2876⟩⟩,⟨⟨Z289,(R Z4348 u91 91),Z7377,Z289⟩,⟨Z1070,Z5346,Z1070,Z1070⟩,⟨(R u104 Z2064 104),Z5846,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3230,Z6871,Z3230,Z3230⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z4600 u43 43) u107 107),Z7533,(R u12 Z453 12)⟩,⟨(R u84 Z1227 84),(R Z5461 u91 91),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2404,Z6210,Z2404,Z2404⟩,⟨Z3500,Z6981,Z3500,Z3500⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4959 u91 91),(R Z7683 u116 116),(R (R Z678 u30 30) u46 46)⟩,⟨Z1589,Z5576,Z1589,Z1589⟩,⟨Z2656,Z6570,Z2656,Z2656⟩,⟨Z3710,Z7101,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4211,Z7264,(R u1 Z42 1)⟩,⟨(R u84 Z903 84),(R (R Z5268 u43 43) u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1893,Z5777,Z1893,Z1893⟩,⟨(R u57 Z2945 57),(R Z6791 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4396,Z7438,(R u7 Z317 7)⟩,⟨Z1121,Z5379,Z1121,Z1121⟩,⟨(R u121 Z2117 121),Z5962,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3321,Z6895,Z3321,Z3321⟩⟩,⟨⟨Z493,Z4644,(R Z7588 u28 28),Z493⟩,⟨(R Z1312 u28 28),(R (R (R Z5479 u43 43) u91 91) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2451,Z6334,Z2451,Z2451⟩,⟨Z3547,Z7005,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z719 7),Z4990,Z7717,(R u7 Z719 7)⟩,⟨Z1638,Z5615,Z1638,Z1638⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z6666 u116 116),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨Z3764,(R Z7134 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4278 u43 43) u107 107),(R Z7292 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z997 84),Z5292,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5799 u43 43) u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6815,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z334,Z4462,Z7475,Z334⟩,⟨(R u7 Z1149 7),Z5401,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2183 u110 110),Z6034,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3372,Z6920,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z561 12),Z4700,Z7620,(R u12 Z561 12)⟩,⟨(R u84 Z1431 84),(R Z5501 u91 91),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2509 57),Z6418,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3596,Z7046,Z3596,Z3596⟩⟩,⟨⟨Z758,Z5030,(R (R Z7752 u28 28) u116 116),Z758⟩,⟨(R u65 Z1695 65),Z5636,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6722,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,⟨Z3829,(R Z7178 u28 28),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3876,(R Z7217 u28 28),(R u1 Z13 1)⟩,⟨(R Z809 u76 76),Z5200,Z7793,(R Z809 u76 76)⟩,⟨(R u100 Z1753 100),Z5736,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u117 Z2854 117),Z6753,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z247,(R Z4326 u91 91),Z7339,Z247⟩,⟨(R Z1046 u53 53),(R Z5322 u91 91),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5829,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6850,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4580,Z7513,(R u65 Z415 65)⟩,⟨(R u84 Z1209 84),(R Z5433 u91 91),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6146,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3446,Z6956,Z3446,Z3446⟩⟩,⟨⟨Z646,Z4944,Z7653,Z646⟩,⟨Z1557,Z5550,Z1557,Z1557⟩,⟨(R Z2608 u116 116),Z6510,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3649,Z7074,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4082,(R Z7249 u28 28),(R u65 Z30 65)⟩,⟨Z859,Z5222,Z7850,Z859⟩,⟨(R u100 Z1848 100),Z5762,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6773,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z293,(R Z4359 u91 91),(R Z7386 u116 116),Z293⟩,⟨Z1082,Z5351,Z1082,Z1082⟩,⟨(R u104 Z2070 104),Z5854,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6880,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z473,(R (R Z4604 u43 43) u107 107),Z7548,Z473⟩,⟨(R u57 Z1239 57),(R Z5465 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2423 u43 43),Z6270,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3506,Z6988,Z3506,Z3506⟩⟩,⟨⟨Z689,(R Z4964 u91 91),(R Z7691 u28 28),Z689⟩,⟨(R Z1601 u91 91),Z5584,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R Z2660 u116 116),Z6614,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3733,(R Z7108 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4231,Z7274,(R u65 Z62 65)⟩,⟨Z907,Z5272,Z907,Z907⟩,⟨Z1902,Z5782,Z1902,Z1902⟩,⟨(R u121 Z2949 121),(R Z6796 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4411,(R Z7445 u28 28),(R u71 Z321 71)⟩,⟨(R Z1127 u94 94),(R (R Z5383 u43 43) u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2131 u107 107),Z5986,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3331,Z6900,Z3331,Z3331⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4656,(R Z7593 u28 28),(R (R Z540 u76 76) u91 91)⟩,⟨Z1322,(R Z5483 u91 91),Z1322,Z1322⟩,⟨Z2461,Z6354,Z2461,Z2461⟩,⟨Z3563,Z7018,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5012 u43 43) u107 107),Z7727,(R u7 Z725 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5619 u43 43) u107 107),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u117 Z2751 117),Z6698,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3780,Z7141,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4287,Z7296,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1002 84),Z5298,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 Z1954 104),(R (R Z5804 u43 43) u107 107),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6820,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4518 u43 43) u107 107),Z7483,(R u7 Z339 7)⟩,⟨(R u71 Z1165 71),Z5407,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2188 u110 110),Z6058,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3382,Z6925,Z3382,Z3382⟩⟩,⟨⟨Z609,Z4708,(R Z7628 u116 116),Z609⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z5508 u91 91),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R u121 Z2541 121),Z6434,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3611,(R Z7051 u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u12 Z771 12),Z5036,(R (R Z7757 u28 28) u116 116),(R u12 Z771 12)⟩,⟨(R u65 Z1703 65),Z5642,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2812 126),Z6728,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3835,Z7188,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,Z7223,(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z5206,Z7819,(R u1 Z817 1)⟩,⟨Z1777,Z5741,Z1777,Z1777⟩,⟨Z2859,Z6757,Z2859,Z2859⟩⟩,⟨⟨Z267,(R (R (R Z4334 u43 43) u91 91) u107 107),(R Z7356 u28 28),Z267⟩,⟨Z1050,Z5327,Z1050,Z1050⟩,⟨(R u71 Z2019 71),Z5836,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6855,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4590 u43 43) u107 107),(R Z7520 u116 116),(R u65 Z424 65)⟩,⟨Z1217,(R Z5437 u91 91),Z1217,Z1217⟩,⟨Z2336,Z6174,Z2336,Z2336⟩,⟨Z3456,Z6965,Z3456,Z3456⟩⟩,⟨⟨Z651,Z4949,Z7663,Z651⟩,⟨Z1574,(R (R Z5557 u43 43) u107 107),Z1574,Z1574⟩,⟨Z2614,(R Z6538 u28 28),Z2614,Z2614⟩,⟨Z3666,Z7079,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4092,(R Z7254 u28 28),(R u65 Z34 65)⟩,⟨(R Z885 u20 20),Z5234,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5767,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u104 Z2914 104),Z6782,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z297,(R Z4367 u91 91),Z7405,Z297⟩,⟨(R (R Z1101 u30 30) u54 54),Z5370,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5861,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z3257,Z6887,Z3257,Z3257⟩⟩,⟨⟨Z485,(R (R Z4615 u43 43) u107 107),(R Z7555 u116 116),Z485⟩,⟨(R u121 Z1270 121),(R Z5470 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2431,Z6306,Z2431,Z2431⟩,⟨Z3522,(R Z6995 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4977,(R Z7696 u28 28),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1605 u91 91),Z5602,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2664 u116 116),Z6630,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3754,(R Z7118 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4246,Z7279,(R u65 Z67 65)⟩,⟨(R Z940 u20 20),(R (R Z5278 u43 43) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u117 Z1909 117),(R (R Z5789 u43 43) u107 107),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2955 121),Z6802,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4430,(R Z7450 u28 28),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),(R (R Z5388 u43 43) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2157 u46 46),Z6002,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3339,Z6906,Z3339,Z3339⟩⟩,⟨⟨(R u12 Z547 12),Z4682,Z7598,(R u12 Z547 12)⟩,⟨Z1338,(R Z5488 u91 91),Z1338,Z1338⟩,⟨(R (R Z2479 u40 40) u64 64),Z6374,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3569,(R Z7032 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z740 71),Z5019,(R Z7737 u28 28),(R u71 Z740 71)⟩,⟨Z1659,Z5625,Z1659,Z1659⟩,⟨(R u117 Z2761 117),Z6713,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3799,Z7160,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4292,Z7301,(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1010 84),Z5304,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z1966 104),(R (R Z5809 u43 43) u107 107),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z3019 57),Z6832,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4531,(R Z7491 u28 28),(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),Z5415,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u12 Z2258 12),Z6086,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3388,Z6934,Z3388,Z3388⟩⟩,⟨⟨Z621,Z4727,Z7634,Z621⟩,⟨(R (R Z1469 u30 30) u61 61),Z5516,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),(R Z6454 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3616,Z7056,Z3616,Z3616⟩⟩,⟨⟨(R u12 Z777 12),Z5042,(R (R Z7766 u28 28) u116 116),(R u12 Z777 12)⟩,⟨Z1729,Z5650,Z1729,Z1729⟩,⟨(R u126 Z2818 126),Z6737,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3858,Z7194,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R Z7228 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R Z5212 u91 91),Z7829,(R u65 Z843 65)⟩,⟨(R (R Z1790 u36 36) u43 43),Z5752,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R u117 Z2865 117),(R Z6762 u116 116),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z271,(R Z4342 u91 91),Z7364,Z271⟩,⟨(R u117 Z1058 117),Z5338,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 (R u100 Z2057 100) 104),Z5841,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6865,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4595 u43 43) u107 107),(R Z7527 u28 28),(R u65 Z431 65)⟩,⟨Z1222,(R Z5454 u91 91),Z1222,Z1222⟩,⟨(R (R Z2346 u110 110) u125 125),Z6190,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3472,Z6975,Z3472,Z3472⟩⟩,⟨⟨Z657,(R Z4953 u91 91),Z7674,Z657⟩,⟨Z1581,Z5570,Z1581,Z1581⟩,⟨Z2632,(R Z6554 u28 28),Z2632,Z2632⟩,⟨Z3675,(R Z7085 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4120,Z7259,(R u1 Z38 1)⟩,⟨(R u84 Z894 84),Z5245,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5772,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u57 Z2936 57),Z6786,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4386 u43 43) u107 107),Z7419,(R u7 Z309 7)⟩,⟨Z1108,Z5374,Z1108,Z1108⟩,⟨Z2083,Z5868,Z2083,Z2083⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6891 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z489 u76 76),Z4621,(R Z7568 u28 28),(R Z489 u76 76)⟩,⟨(R Z1282 u91 91),(R (R (R Z5474 u43 43) u91 91) u107 107),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2443,Z6318,Z2443,Z2443⟩,⟨Z3531,(R Z7000 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z710 7),Z4985,(R Z7703 u116 116),(R u7 Z710 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5608 u43 43) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2671,Z6650,Z2671,Z2671⟩,⟨Z3759,(R Z7128 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4255 u91 91),Z7287,(R u65 Z71 65)⟩,⟨(R u84 Z944 84),(R (R Z5283 u43 43) u107 107),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1924,(R (R Z5794 u43 43) u107 107),Z1924,Z1924⟩,⟨(R u121 Z2962 121),Z6809,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4448,Z7457,(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),Z5394,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2164,Z6018,Z2164,Z2164⟩,⟨Z3353,Z6913,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z553 12),Z4690,Z7606,(R u12 Z553 12)⟩,⟨(R Z1362 u28 28),(R Z5496 u91 91),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u104 Z2489 104),(R Z6394 u116 116),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3575,Z7041,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5023 u43 43) u107 107),(R Z7744 u28 28),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),Z5630,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6717,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨Z3824,(R Z7168 u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4302,(R Z7310 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5311,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1990 7),(R (R Z5816 u43 43) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3031 57),(R Z6840 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4548,Z7503,(R u71 Z366 71)⟩,⟨Z1182,(R (R (R Z5422 u43 43) u91 91) u107 107),Z1182,Z1182⟩,⟨Z2280,Z6114,Z2280,Z2280⟩,⟨Z3427,Z6942,Z3427,Z3427⟩⟩,⟨⟨Z628,Z4927,(R Z7641 u116 116),Z628⟩,⟨Z1490,Z5536,Z1490,Z1490⟩,⟨Z2564,Z6470,Z2564,Z2564⟩,⟨Z3620,Z7061,Z3620,Z3620⟩⟩,⟨⟨Z794,Z5048,Z7776,Z794⟩,⟨(R u100 Z1739 100),Z5715,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2833,Z6744,Z2833,Z2833⟩,⟨Z3862,(R Z7200 u116 116),Z3862,Z3862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3873,Z7208,(R u1 Z6 1)⟩,⟨(R Z805 u76 76),Z5056,Z7784,(R Z805 u76 76)⟩,⟨(R u100 Z1749 100),(R (R Z5724 u43 43) u107 107),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2851 u53 53),Z6750,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4316 u91 91),Z7332,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1025,(R (R (R Z5318 u43 43) u91 91) u107 107),Z1025,Z1025⟩,⟨(R u7 Z1997 7),Z5823,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3069 u91 91) u107 107),(R (R Z6846 u28 28) u116 116),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z387,Z4564,(R Z7510 u116 116),Z387⟩,⟨(R Z1203 u20 20),(R Z5428 u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2310,Z6134,Z2310,Z2310⟩,⟨Z3441,Z6950,Z3441,Z3441⟩⟩,⟨⟨Z637,(R Z4937 u91 91),(R Z7649 u28 28),Z637⟩,⟨(R Z1499 u125 125),Z5545,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2586 u54 54),Z6498,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3644,Z7070,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4064 u91 91),Z7242,(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R Z5219 u91 91),(R Z7838 u116 116),(R u65 Z853 65)⟩,⟨(R Z1817 u107 107),(R (R Z5758 u43 43) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2878,(R Z6769 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z290,(R Z4350 u91 91),Z7382,Z290⟩,⟨Z1076,Z5347,Z1076,Z1076⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5850,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨Z3231,Z6873,Z3231,Z3231⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z4601 u43 43) u107 107),Z7535,(R u12 Z456 12)⟩,⟨Z1228,(R Z5462 u91 91),Z1228,Z1228⟩,⟨Z2409,Z6218,Z2409,Z2409⟩,⟨Z3501,(R Z6982 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z679,(R Z4960 u91 91),Z7684,Z679⟩,⟨Z1594,Z5578,Z1594,Z1594⟩,⟨Z2657,Z6586,Z2657,Z2657⟩,⟨Z3713,Z7103,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4214,Z7266,(R u1 Z43 1)⟩,⟨(R u84 Z904 84),Z5269,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1894 u53 53),Z5778,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2946 57),Z6792,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4400,Z7440,(R u71 Z318 71)⟩,⟨(R Z1123 u94 94),Z5380,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2119 121),Z5970,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3322,Z6897,Z3322,Z3322⟩⟩,⟨⟨(R u12 Z496 12),Z4648,(R Z7589 u28 28),(R u12 Z496 12)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5480 u43 43) u91 91) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2452 u107 107),Z6338,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3548,(R Z7007 u116 116),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z720 7),Z5009,Z7719,(R u7 Z720 7)⟩,⟨Z1640,Z5616,Z1640,Z1640⟩,⟨(R (R Z2692 u20 20) u36 36),Z6670,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,⟨Z3775,(R (R Z7135 u28 28) u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4279 u43 43) u107 107),Z7293,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z998 84),Z5295,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5800 u43 43) u107 107),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6817,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),Z4464,Z7476,(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),Z5403,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2185 u110 110),Z6041,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3373,Z6921,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z564 12),Z4702,(R Z7621 u116 116),(R u12 Z564 12)⟩,⟨Z1433,(R Z5502 u91 91),Z1433,Z1433⟩,⟨(R u57 Z2521 57),Z6422,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3608,Z7047,Z3608,Z3608⟩⟩,⟨⟨Z761,Z5031,(R Z7753 u28 28),Z761⟩,⟨(R u65 Z1698 65),Z5638,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6724,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,⟨Z3830,Z7179,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3877,Z7218,(R u1 Z14 1)⟩,⟨(R Z810 u76 76),Z5202,(R Z7794 u116 116),(R Z810 u76 76)⟩,⟨(R u100 Z1754 100),Z5737,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u117 Z2855 117),(R Z6754 u28 28),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z261,(R Z4328 u91 91),(R Z7343 u28 28),Z261⟩,⟨(R Z1047 u53 53),(R Z5324 u91 91),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5830,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6852,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4582,Z7516,(R u65 Z418 65)⟩,⟨Z1210,(R (R (R Z5434 u43 43) u91 91) u107 107),Z1210,Z1210⟩,⟨(R (R Z2320 u46 46) u61 61),Z6154,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3447,(R Z6957 u116 116),Z3447,Z3447⟩⟩,⟨⟨Z647,Z4945,Z7654,Z647⟩,⟨Z1560,(R (R Z5552 u43 43) u107 107),Z1560,Z1560⟩,⟨(R Z2610 u116 116),Z6518,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3651,Z7075,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4084,(R Z7250 u28 28),(R u65 Z31 65)⟩,⟨Z864,(R (R Z5226 u43 43) u107 107),(R Z7851 u116 116),Z864⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5763,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z6776,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z294,(R Z4360 u91 91),(R Z7393 u116 116),Z294⟩,⟨Z1088,(R (R Z5364 u43 43) u107 107),Z1088,Z1088⟩,⟨(R u104 Z2071 104),Z5855,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3254,Z6884,Z3254,Z3254⟩⟩,⟨⟨Z476,(R (R Z4610 u43 43) u107 107),Z7551,Z476⟩,⟨(R u57 Z1242 57),(R Z5466 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2427 u43 43),(R Z6286 u116 116),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3517,(R Z6990 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R Z700 u110 110),(R Z4965 u91 91),(R Z7693 u28 28),(R Z700 u110 110)⟩,⟨(R Z1602 u91 91),Z5585,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R Z2661 u116 116),Z6618,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3735,Z7109,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4232,Z7275,(R u65 Z63 65)⟩,⟨Z915,Z5274,Z915,Z915⟩,⟨(R u117 Z1903 117),Z5786,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2951 121),Z6797,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4412,(R Z7446 u28 28),(R u71 Z322 71)⟩,⟨(R Z1128 u94 94),(R (R Z5384 u43 43) u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2136,(R Z5990 u28 28),Z2136,Z2136⟩,⟨Z3333,Z6901,Z3333,Z3333⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4664,(R Z7594 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨Z1328,(R Z5485 u91 91),Z1328,Z1328⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6358,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3564,Z7021,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z733 71),Z5013,(R Z7728 u116 116),(R u71 Z733 71)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5622 u43 43) u107 107),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u117 Z2755 117),(R Z6702 u116 116),(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3782,Z7152,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4288,(R Z7297 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1004 84),Z5300,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1957,(R (R Z5805 u43 43) u107 107),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6822,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4520 u43 43) u107 107),(R Z7484 u116 116),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),Z5409,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2242,(R Z6062 u28 28),Z2242,Z2242⟩,⟨Z3384,Z6926,Z3384,Z3384⟩⟩,⟨⟨Z615,Z4722,(R Z7630 u116 116),Z615⟩,⟨Z1447,Z5511,Z1447,Z1447⟩,⟨(R u121 Z2542 121),(R Z6442 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,Z7053,Z3613,Z3613⟩⟩,⟨⟨Z772,Z5037,(R Z7763 u28 28),Z772⟩,⟨(R u65 Z1704 65),Z5644,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2813 126),Z6731,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3837,Z7191,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,Z7224,(R u65 Z19 65)⟩,⟨(R u1 Z823 1),(R Z5208 u91 91),Z7820,(R u1 Z823 1)⟩,⟨(R (R Z1787 u36 36) u43 43),Z5744,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R u117 Z2862 117),Z6758,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z268,(R (R (R Z4335 u43 43) u91 91) u107 107),(R Z7358 u28 28),Z268⟩,⟨(R u117 Z1053 117),(R (R Z5331 u43 43) u107 107),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2021 71),Z5837,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6856,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4592 u43 43) u107 107),(R Z7522 u28 28),(R u65 Z427 65)⟩,⟨(R u84 Z1219 84),(R Z5438 u91 91),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6178,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3458,Z6971,Z3458,Z3458⟩⟩,⟨⟨Z652,Z4950,Z7667,Z652⟩,⟨Z1577,(R (R Z5558 u43 43) u107 107),Z1577,Z1577⟩,⟨Z2619,(R Z6542 u28 28),Z2619,Z2619⟩,⟨Z3668,(R Z7080 u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z35,Z4100,(R (R Z7255 u28 28) u116 116),Z35⟩,⟨(R Z887 u20 20),(R (R Z5238 u43 43) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5768,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u104 Z2920 104),(R Z6783 u28 28),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z298,(R Z4368 u91 91),Z7407,Z298⟩,⟨(R (R Z1102 u30 30) u54 54),Z5371,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5862,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6888,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z486,(R (R Z4616 u43 43) u107 107),(R Z7562 u116 116),Z486⟩,⟨(R u121 Z1271 121),(R Z5471 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2435,(R Z6310 u28 28),Z2435,Z2435⟩,⟨Z3524,(R Z6997 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4978,Z7697,(R (R Z704 u94 94) u110 110)⟩,⟨Z1606,Z5605,Z1606,Z1606⟩,⟨Z2665,Z6638,Z2665,Z2665⟩,⟨Z3756,Z7119,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4248,Z7280,(R u65 Z68 65)⟩,⟨(R Z941 u20 20),(R (R Z5279 u43 43) u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u117 Z1911 117),(R (R Z5790 u43 43) u107 107),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2956 121),Z6803,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4434 u43 43) u107 107),(R (R Z7451 u28 28) u116 116),(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),(R (R Z5389 u43 43) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2159 u46 46),Z6005,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3341,(R Z6907 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u12 Z548 12),Z4683,Z7599,(R u12 Z548 12)⟩,⟨(R Z1339 u94 94),(R Z5489 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6377,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3570,Z7033,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z742 71),Z5020,(R Z7738 u28 28),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),Z5626,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2764 117),Z6714,(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3800,(R Z7161 u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4294,Z7304,(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1013 84),Z5305,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1969,(R (R Z5810 u43 43) u107 107),Z1969,Z1969⟩,⟨(R u57 Z3020 57),Z6833,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4532,Z7495,(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),Z5416,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u12 Z2261 12),(R Z6094 u116 116),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3390,Z6937,Z3390,Z3390⟩⟩,⟨⟨Z623,Z4728,Z7636,Z623⟩,⟨(R (R Z1470 u30 30) u61 61),Z5518,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6462,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3617,Z7057,Z3617,Z3617⟩⟩,⟨⟨Z782,Z5044,(R (R Z7768 u28 28) u116 116),Z782⟩,⟨(R Z1734 u36 36),Z5651,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2825,(R Z6738 u28 28),Z2825,Z2825⟩,⟨Z3859,Z7196,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,Z7231,(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R (R (R Z5213 u43 43) u91 91) u107 107),(R Z7830 u116 116),(R u65 Z845 65)⟩,⟨(R Z1791 u43 43),(R (R Z5753 u43 43) u107 107),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u117 Z2866 117),Z6763,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z284,(R Z4344 u91 91),Z7367,Z284⟩,⟨(R u117 Z1062 117),Z5339,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u104 Z2058 104),Z5842,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u126 Z3204 126),Z6866,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z436,(R (R Z4596 u43 43) u107 107),(R (R Z7529 u28 28) u116 116),Z436⟩,⟨Z1223,(R (R (R Z5455 u43 43) u91 91) u107 107),Z1223,Z1223⟩,⟨(R Z2347 u125 125),(R Z6194 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3489,Z6976,Z3489,Z3489⟩⟩,⟨⟨Z663,(R Z4955 u91 91),Z7675,Z663⟩,⟨Z1582,Z5572,Z1582,Z1582⟩,⟨Z2651,(R Z6558 u28 28),Z2651,Z2651⟩,⟨Z3677,Z7089,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4190,Z7261,(R u1 Z39 1)⟩,⟨Z895,Z5246,Z895,Z895⟩,⟨Z1871,Z5773,Z1871,Z1871⟩,⟨(R u57 Z2939 57),Z6787,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4387 u43 43) u107 107),Z7420,(R u7 Z310 7)⟩,⟨Z1109,Z5375,Z1109,Z1109⟩,⟨(R u57 Z2089 57),Z5872,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3263 u125 125),Z6892,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z490 u76 76),Z4628,Z7572,(R Z490 u76 76)⟩,⟨Z1288,(R (R (R Z5475 u43 43) u91 91) u107 107),Z1288,Z1288⟩,⟨(R Z2448 u107 107),Z6322,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3534,Z7001,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z713 7),Z4986,Z7706,(R u7 Z713 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5611,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2677,Z6658,Z2677,Z2677⟩,⟨Z3760,(R Z7130 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z87,(R Z4256 u91 91),(R Z7288 u116 116),Z87⟩,⟨(R u84 Z947 84),Z5285,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1931,(R (R Z5795 u43 43) u107 107),Z1931,Z1931⟩,⟨(R u121 Z2963 121),Z6811,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4450,Z7468,(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),Z5395,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2166,(R Z6022 u116 116),Z2166,Z2166⟩,⟨Z3355,Z6917,Z3355,Z3355⟩⟩,⟨⟨(R u12 Z555 12),Z4691,Z7612,(R u12 Z555 12)⟩,⟨(R Z1363 u28 28),(R Z5497 u91 91),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u104 Z2498 104),Z6398,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3579,Z7042,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5026 u43 43) u107 107),(R Z7748 u28 28),(R u71 Z749 71)⟩,⟨(R u65 Z1689 65),Z5632,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6718,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨Z3826,Z7169,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4303,Z7314,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5312,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1992 7),Z5817,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),(R Z6841 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4554 u43 43) u107 107),Z7505,(R u104 (R u71 Z367 71) 104)⟩,⟨Z1184,(R Z5423 u91 91),Z1184,Z1184⟩,⟨(R u100 Z2282 100),Z6118,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3428,Z6943,Z3428,Z3428⟩⟩,⟨⟨Z629,Z4929,Z7642,Z629⟩,⟨(R (R Z1495 u94 94) u125 125),Z5539,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2576,Z6478,Z2576,Z2576⟩,⟨Z3633,Z7062,Z3633,Z3633⟩⟩,⟨⟨Z798,Z5049,Z7778,Z798⟩,⟨(R u100 Z1740 100),(R (R Z5718 u43 43) u107 107),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2842,Z6745,Z2842,Z2842⟩,⟨Z3863,Z7201,Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3874,Z7209,(R u1 Z7 1)⟩,⟨(R Z806 u76 76),Z5198,(R Z7785 u116 116),(R Z806 u76 76)⟩,⟨(R u100 Z1750 100),Z5730,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u117 Z2852 117),Z6751,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4318 u91 91),Z7334,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1028,(R Z5319 u91 91),Z1028,Z1028⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5825,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3071,(R Z6847 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z392 1),Z4568,Z7511,(R u1 Z392 1)⟩,⟨(R Z1205 u20 20),(R Z5429 u91 91),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2313,Z6138,Z2313,Z2313⟩,⟨Z3443,Z6953,Z3443,Z3443⟩⟩,⟨⟨Z641,Z4939,(R (R Z7650 u28 28) u116 116),Z641⟩,⟨Z1553,Z5548,Z1553,Z1553⟩,⟨Z2605,Z6502,Z2605,Z2605⟩,⟨Z3645,(R Z7072 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4068,Z7244,(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R Z5220 u91 91),Z7839,(R u65 Z854 65)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5759 u43 43) u107 107),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2885,Z6770,Z2885,Z2885⟩⟩,⟨⟨Z291,(R Z4357 u91 91),Z7384,Z291⟩,⟨Z1077,Z5349,Z1077,Z1077⟩,⟨(R u104 (R u100 Z2068 100) 104),Z5851,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6878,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z459,(R (R Z4602 u43 43) u107 107),Z7536,Z459⟩,⟨Z1232,(R Z5463 u91 91),Z1232,Z1232⟩,⟨Z2415,(R Z6226 u116 116),Z2415,Z2415⟩,⟨Z3503,Z6983,Z3503,Z3503⟩⟩,⟨⟨Z680,(R Z4961 u91 91),(R Z7685 u116 116),Z680⟩,⟨Z1595,Z5579,Z1595,Z1595⟩,⟨Z2658,Z6590,Z2658,Z2658⟩,⟨Z3715,Z7104,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4218 u43 43) u107 107),Z7269,(R u1 Z44 1)⟩,⟨(R u84 Z905 84),Z5270,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1897 u53 53),Z5780,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2947 57),Z6794,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4404,(R Z7442 u116 116),(R u71 Z319 71)⟩,⟨(R Z1124 u94 94),Z5381,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2126 121),Z5974,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3326,Z6898,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z499 12),Z4652,(R Z7590 u28 28),(R u12 Z499 12)⟩,⟨Z1316,(R Z5481 u91 91),Z1316,Z1316⟩,⟨(R Z2453 u107 107),(R Z6341 u116 116),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3550,Z7010,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z722 7),Z5010,(R Z7721 u116 116),(R u7 Z722 7)⟩,⟨Z1649,(R (R Z5617 u43 43) u107 107),Z1649,Z1649⟩,⟨(R u117 Z2748 117),Z6690,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3776,(R Z7136 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4284,Z7294,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z999 84),Z5296,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z1951 104),(R (R Z5801 u43 43) u107 107),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6818,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4468,(R Z7477 u116 116),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),Z5405,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2186,Z6046,Z2186,Z2186⟩,⟨Z3375,(R Z6922 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4704,Z7622,(R (R u12 Z572 12) u28 28)⟩,⟨(R u84 Z1435 84),(R Z5506 u91 91),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2535 121),Z6425,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3609,Z7049,Z3609,Z3609⟩⟩,⟨⟨(R u12 Z764 12),Z5033,(R Z7755 u28 28),(R u12 Z764 12)⟩,⟨(R u65 Z1700 65),Z5640,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6725,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,⟨Z3832,Z7182,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3878,Z7220,(R u1 Z15 1)⟩,⟨Z811,Z5203,(R Z7796 u116 116),Z811⟩,⟨Z1756,Z5738,Z1756,Z1756⟩,⟨Z2856,Z6755,Z2856,Z2856⟩⟩,⟨⟨Z263,(R Z4330 u91 91),Z7347,Z263⟩,⟨(R Z1048 u53 53),(R Z5325 u91 91),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨(R u71 Z2016 71),Z5831,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6853,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4584,Z7518,(R u65 Z421 65)⟩,⟨(R u84 Z1213 84),(R Z5435 u91 91),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2332,(R Z6162 u116 116),Z2332,Z2332⟩,⟨Z3451,Z6959,Z3451,Z3451⟩⟩,⟨⟨Z649,Z4946,(R Z7658 u116 116),Z649⟩,⟨Z1564,(R (R Z5553 u43 43) u107 107),Z1564,Z1564⟩,⟨(R Z2612 u116 116),Z6522,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3661,Z7076,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4086 u43 43) u107 107),(R Z7251 u28 28),(R u65 Z32 65)⟩,⟨Z873,Z5229,(R Z7852 u116 116),Z873⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5765,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),Z6779,(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z295,(R Z4362 u91 91),(R Z7395 u116 116),Z295⟩,⟨(R (R Z1098 u30 30) u54 54),Z5365,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u104 Z2072 104),Z5856,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3255,Z6885,Z3255,Z3255⟩⟩,⟨⟨Z483,(R (R Z4612 u43 43) u107 107),Z7553,Z483⟩,⟨(R u57 Z1248 57),(R Z5467 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2429,Z6294,Z2429,Z2429⟩,⟨Z3519,(R Z6993 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4966,(R Z7694 u28 28),(R (R Z701 u94 94) u110 110)⟩,⟨Z1603,Z5586,Z1603,Z1603⟩,⟨(R Z2662 u116 116),(R Z6622 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3737,Z7112,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4236,(R Z7276 u116 116),(R u65 Z65 65)⟩,⟨Z917,Z5275,Z917,Z917⟩,⟨(R u117 Z1905 117),Z5787,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2952 121),Z6799,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4416,(R Z7447 u28 28),(R u71 Z324 71)⟩,⟨Z1129,(R (R Z5385 u43 43) u107 107),Z1129,Z1129⟩,⟨Z2140,Z5994,Z2140,Z2140⟩,⟨Z3335,Z6903,Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4668,(R (R Z7595 u28 28) u116 116),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R Z1336 u94 94),(R Z5486 u91 91),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6362 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3566,Z7023,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z736 71),Z5015,Z7729,(R u71 Z736 71)⟩,⟨(R Z1657 u128 128),(R (R Z5623 u43 43) u107 107),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u117 Z2757 117),Z6705,(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3783,Z7157,Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z141,Z4290,Z7298,Z141⟩,⟨(R u84 Z1007 84),Z5301,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u104 Z1962 104),(R (R Z5806 u43 43) u107 107),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6823,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4524,Z7485,(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),Z5410,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2254,Z6074,Z2254,Z2254⟩,⟨Z3385,Z6928,Z3385,Z3385⟩⟩,⟨⟨Z618,Z4724,Z7631,Z618⟩,⟨Z1461,(R (R Z5512 u43 43) u107 107),Z1461,Z1461⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6446,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3614,Z7054,Z3614,Z3614⟩⟩,⟨⟨Z774,Z5039,(R (R Z7764 u28 28) u116 116),Z774⟩,⟨Z1706,Z5645,Z1706,Z1706⟩,⟨(R u126 Z2815 126),Z6732,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3841,(R Z7192 u28 28),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R Z7225 u116 116),(R u65 Z20 65)⟩,⟨(R u1 Z830 1),(R Z5209 u91 91),Z7822,(R u1 Z830 1)⟩,⟨(R Z1788 u36 36),Z5745,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u117 Z2863 117),Z6760,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z269,(R (R (R Z4336 u43 43) u91 91) u107 107),(R Z7359 u28 28),Z269⟩,⟨Z1054,Z5334,Z1054,Z1054⟩,⟨(R u71 Z2022 71),Z5838,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3120 u128 128),Z6857,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4593 u43 43) u107 107),(R Z7524 u28 28),(R u65 Z428 65)⟩,⟨(R u84 Z1220 84),(R Z5440 u91 91),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6182,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3469,(R Z6972 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z653,Z4951,Z7669,Z653⟩,⟨Z1578,Z5560,Z1578,Z1578⟩,⟨Z2620,(R Z6545 u28 28),Z2620,Z2620⟩,⟨Z3670,Z7083,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4112,(R Z7256 u28 28),(R u1 Z36 1)⟩,⟨(R u84 Z891 84),Z5242,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1859 100),Z5769,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6784,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),Z4372,(R Z7413 u28 28),(R u7 Z304 7)⟩,⟨Z1103,Z5372,Z1103,Z1103⟩,⟨(R u104 Z2076 104),Z5866,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6889,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4618 u43 43) u107 107),Z7565,(R Z487 u76 76)⟩,⟨(R u121 Z1279 121),(R Z5472 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2437,Z6313,Z2437,Z2437⟩,⟨Z3528,(R Z6998 u28 28),Z3528,Z3528⟩⟩,⟨⟨Z705,(R (R Z4982 u43 43) u107 107),Z7699,Z705⟩,⟨Z1614,Z5606,Z1614,Z1614⟩,⟨Z2667,Z6642,Z2667,Z2667⟩,⟨Z3757,Z7122,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4251,(R Z7281 u116 116),(R u65 Z69 65)⟩,⟨(R Z942 u20 20),(R (R Z5280 u43 43) u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u117 Z1914 117),(R (R Z5791 u43 43) u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2957 121),Z6806,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4435 u43 43) u107 107),(R Z7452 u28 28),(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),Z5391,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2161 u46 46),Z6006,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3351,Z6910,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z550 12),Z4686,(R Z7603 u116 116),(R u12 Z550 12)⟩,⟨(R Z1340 u94 94),(R Z5491 u91 91),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u104 Z2485 104),Z6378,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3572,Z7037,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5021 u43 43) u107 107),(R (R Z7739 u28 28) u116 116),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),Z5627,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6715,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z3821,Z7162,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4296,Z7308,(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z1017 84),Z5306,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1975 u110 110),(R (R Z5814 u43 43) u107 107),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3022 57),Z6835,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4536,Z7501,(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1175 71),Z5417,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2263 u36 36) u43 43),Z6102,(R (R Z2263 u36 36) u43 43),(R (R Z2263 u36 36) u43 43)⟩,⟨Z3424,Z6939,Z3424,Z3424⟩⟩,⟨⟨Z625,Z4732,Z7637,Z625⟩,⟨(R (R Z1472 u30 30) u61 61),Z5519,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6466,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3618,(R Z7058 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z787,Z5045,Z7770,Z787⟩,⟨(R Z1735 u36 36),Z5652,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2830,Z6741,Z2830,Z2830⟩,⟨Z3860,Z7198,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3966,Z7232,(R u65 Z24 65)⟩,⟨(R u65 Z847 65),(R Z5214 u91 91),Z7831,(R u65 Z847 65)⟩,⟨(R u100 Z1792 100),(R (R Z5754 u43 43) u107 107),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2868,Z6766,Z2868,Z2868⟩⟩,⟨⟨Z287,(R Z4346 u91 91),(R Z7368 u116 116),Z287⟩,⟨(R u117 Z1064 117),(R (R Z5343 u43 43) u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5844,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z6867 u116 116),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z440,(R (R Z4598 u43 43) u107 107),(R Z7530 u28 28),Z440⟩,⟨(R u84 Z1225 84),(R Z5456 u91 91),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2401,Z6202,Z2401,Z2401⟩,⟨Z3491,Z6978,Z3491,Z3491⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4957 u43 43) u91 91) u107 107),(R Z7676 u116 116),(R (R Z675 u30 30) u46 46)⟩,⟨Z1583,Z5574,Z1583,Z1583⟩,⟨Z2652,(R (R Z6562 u28 28) u116 116),Z2652,Z2652⟩,⟨Z3707,Z7095,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4191,Z7262,(R u1 Z40 1)⟩,⟨(R u84 Z901 84),(R (R Z5259 u43 43) u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1873,Z5774,Z1873,Z1873⟩,⟨(R u57 Z2940 57),Z6789,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4388 u43 43) u107 107),(R Z7424 u28 28),(R u7 Z315 7)⟩,⟨Z1114,Z5376,Z1114,Z1114⟩,⟨(R u57 Z2100 57),Z5954,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3318,Z6893,Z3318,Z3318⟩⟩,⟨⟨Z491,Z4637,(R Z7578 u28 28),Z491⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5476 u43 43) u91 91) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2449 u107 107),Z6325,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3545,Z7002,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z714 7),Z4988,Z7712,(R u7 Z714 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5612,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6662,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨Z3762,(R Z7131 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4274,Z7289,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z950 84),Z5289,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z5796 u43 43) u107 107),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6812,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4452,Z7470,(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),Z5397,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2171,Z6026,Z2171,Z2171⟩,⟨Z3357,Z6918,Z3357,Z3357⟩⟩,⟨⟨(R u12 Z557 12),Z4692,Z7615,(R u12 Z557 12)⟩,⟨(R Z1364 u28 28),(R Z5498 u91 91),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6406,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3589,(R Z7043 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5027 u43 43) u107 107),(R Z7750 u28 28),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),Z5633,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6719,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3827,Z7173,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4304,Z7320,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5313 u91 91),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1993 7),Z5818,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3045 121),(R Z6842 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4556 u43 43) u107 107),Z7506,(R u71 Z368 71)⟩,⟨Z1196,(R Z5424 u91 91),Z1196,Z1196⟩,⟨(R u100 Z2285 100),Z6122,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3433,(R Z6944 u116 116),Z3433,Z3433⟩⟩,⟨⟨Z631,Z4931,(R Z7645 u28 28),Z631⟩,⟨(R (R Z1496 u94 94) u125 125),Z5540,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2581 u54 54),(R Z6486 u116 116),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3635,Z7064,Z3635,Z3635⟩⟩,⟨⟨Z799,Z5050,(R Z7780 u116 116),Z799⟩,⟨(R u100 Z1741 100),(R (R Z5720 u43 43) u107 107),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2843,(R Z6746 u116 116),Z2843,Z2843⟩,⟨Z3864,Z7203,Z3864,Z3864⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3875,Z7211,(R u1 Z12 1)⟩,⟨(R Z807 u76 76),(R (R Z5199 u43 43) u107 107),(R Z7792 u116 116),(R Z807 u76 76)⟩,⟨(R u100 Z1752 100),Z5735,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u117 Z2853 117),Z6752,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4320 u91 91),Z7337,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,(R Z5321 u91 91),Z1044,Z1044⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5826,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R Z3092 u64 64),Z6849,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4570,(R Z7512 u28 28),(R u1 Z398 1)⟩,⟨(R Z1207 u20 20),(R Z5430 u91 91),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6142,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3445,Z6955,Z3445,Z3445⟩⟩,⟨⟨Z644,(R (R Z4943 u43 43) u107 107),Z7652,Z644⟩,⟨Z1554,Z5549,Z1554,Z1554⟩,⟨(R Z2607 u116 116),Z6506,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3647,Z7073,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4072,(R Z7248 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R Z5221 u91 91),(R Z7849 u116 116),(R u65 Z856 65)⟩,⟨(R u100 Z1846 100),(R (R Z5760 u43 43) u107 107),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),Z6772,(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z292,(R Z4358 u91 91),Z7385,Z292⟩,⟨Z1079,Z5350,Z1079,Z1079⟩,⟨(R u104 (R u100 Z2069 100) 104),Z5852,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6879 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z472,(R (R Z4603 u43 43) u107 107),Z7546,Z472⟩,⟨Z1235,(R (R (R Z5464 u43 43) u91 91) u107 107),Z1235,Z1235⟩,⟨Z2417,Z6245,Z2417,Z2417⟩,⟨Z3505,Z6986,Z3505,Z3505⟩⟩,⟨⟨Z683,(R Z4963 u91 91),(R Z7690 u28 28),Z683⟩,⟨(R Z1600 u91 91),Z5580,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2659,(R Z6594 u116 116),Z2659,Z2659⟩,⟨Z3729,Z7107,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4220 u43 43) u107 107),Z7272,(R u1 Z45 1)⟩,⟨(R u84 Z906 84),Z5271,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u117 Z1900 117),Z5781,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6795,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),Z4409,(R Z7444 u28 28),(R u71 Z320 71)⟩,⟨(R Z1126 u94 94),(R (R Z5382 u43 43) u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 Z2128 121),Z5978,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3327,(R Z6899 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R Z519 u43 43),Z4654,(R Z7591 u28 28),(R Z519 u43 43)⟩,⟨Z1317,(R Z5482 u91 91),Z1317,Z1317⟩,⟨Z2454,(R Z6342 u116 116),Z2454,Z2454⟩,⟨Z3551,Z7012,Z3551,Z3551⟩⟩,⟨⟨(R u7 Z723 7),Z5011,Z7722,(R u7 Z723 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5618 u43 43) u107 107),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u117 Z2749 117),(R Z6694 u116 116),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3778,Z7139,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4285,Z7295,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1001 84),Z5297,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 Z1953 104),(R (R Z5802 u43 43) u107 107),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6819 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4516,Z7478,(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),Z5406,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2187 u110 110),Z6054,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3378,Z6923,Z3378,Z3378⟩⟩,⟨⟨Z599,Z4706,Z7627,Z599⟩,⟨(R u84 Z1438 84),(R Z5507 u91 91),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6426,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3610,Z7050,Z3610,Z3610⟩⟩,⟨⟨(R u12 Z770 12),Z5034,(R Z7756 u28 28),(R u12 Z770 12)⟩,⟨(R u65 Z1701 65),Z5641,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2809 126),Z6727,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3833,Z7185,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3879,Z7221,(R u1 Z17 1)⟩,⟨(R u1 Z814 1),Z5205,Z7816,(R u1 Z814 1)⟩,⟨Z1763,Z5740,Z1763,Z1763⟩,⟨Z2858,Z6756,Z2858,Z2858⟩⟩,⟨⟨Z266,(R Z4332 u91 91),(R Z7351 u116 116),Z266⟩,⟨(R Z1049 u53 53),(R Z5326 u91 91),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2018 71),Z5835,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3107,(R Z6854 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z422 65),Z4588,Z7519,(R u65 Z422 65)⟩,⟨(R u84 Z1215 84),(R Z5436 u91 91),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2334,Z6170,Z2334,Z2334⟩,⟨Z3454,(R Z6961 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z650,Z4947,Z7661,Z650⟩,⟨Z1566,(R (R Z5556 u43 43) u107 107),Z1566,Z1566⟩,⟨Z2613,(R Z6526 u116 116),Z2613,Z2613⟩,⟨Z3663,Z7078,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4088 u43 43) u107 107),(R Z7253 u28 28),(R u65 Z33 65)⟩,⟨Z882,Z5233,Z882,Z882⟩,⟨(R u100 Z1853 100),Z5766,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u104 Z2907 104),Z6780,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨Z296,(R Z4364 u91 91),(R Z7401 u28 28),Z296⟩,⟨(R (R Z1100 u30 30) u54 54),Z5367,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5860,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨Z3256,Z6886,Z3256,Z3256⟩⟩,⟨⟨Z484,(R (R Z4614 u43 43) u107 107),Z7554,Z484⟩,⟨(R u121 Z1268 121),(R Z5468 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2430,Z6298,Z2430,Z2430⟩,⟨Z3521,(R Z6994 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4976,(R (R Z7695 u28 28) u116 116),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1604 u91 91),(R (R Z5599 u43 43) u107 107),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R Z2663 u116 116),Z6626,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3753,Z7114,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4243,Z7277,(R u65 Z66 65)⟩,⟨(R Z938 u20 20),(R (R Z5277 u43 43) u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1908,Z5788,Z1908,Z1908⟩,⟨(R u121 Z2953 121),Z6800,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4420,(R Z7449 u28 28),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),(R (R Z5387 u43 43) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2151,Z5998,Z2151,Z2151⟩,⟨Z3337,Z6905,Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4674,(R Z7596 u28 28),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1337 u94 94),(R Z5487 u91 91),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6370,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3568,(R Z7025 u116 116),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z739 71),Z5018,(R Z7735 u28 28),(R u71 Z739 71)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5624 u43 43) u107 107),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u117 Z2758 117),(R Z6710 u116 116),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3795,Z7159,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4291,Z7300,(R u12 Z152 12)⟩,⟨(R u84 Z1008 84),Z5302,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 Z1963 104),(R (R Z5808 u43 43) u107 107),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3018,Z6826,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z361 71),Z4528,Z7489,(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),Z5411,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u12 Z2255 12),Z6078,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3386,(R Z6930 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z620,Z4726,(R Z7633 u28 28),Z620⟩,⟨Z1464,Z5515,Z1464,Z1464⟩,⟨(R u121 Z2547 121),Z6450,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3615,Z7055,Z3615,Z3615⟩⟩,⟨⟨(R u12 Z775 12),Z5040,(R Z7765 u28 28),(R u12 Z775 12)⟩,⟨Z1712,Z5646,Z1712,Z1712⟩,⟨(R u126 Z2816 126),Z6733,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3854,Z7193,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,Z7227,(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R Z5211 u91 91),(R Z7828 u116 116),(R u65 Z840 65)⟩,⟨(R (R Z1789 u36 36) u43 43),Z5750,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R u117 Z2864 117),Z6761,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z270,(R Z4340 u91 91),(R (R Z7360 u28 28) u116 116),Z270⟩,⟨(R u117 Z1056 117),Z5337,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2023 71),Z5840,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6863,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4594 u43 43) u107 107),(R Z7525 u28 28),(R u65 Z430 65)⟩,⟨(R u84 Z1221 84),(R Z5441 u91 91),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6186,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3470,Z6973,Z3470,Z3470⟩⟩,⟨⟨Z654,(R Z4952 u91 91),Z7672,Z654⟩,⟨Z1579,Z5566,Z1579,Z1579⟩,⟨Z2623,(R Z6546 u28 28),Z2623,Z2623⟩,⟨Z3672,Z7084,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4116,Z7258,(R u1 Z37 1)⟩,⟨(R u84 Z892 84),Z5244,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5771,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u57 Z2933 57),Z6785,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4380,Z7417,(R u7 Z306 7)⟩,⟨Z1105,(R (R Z5373 u43 43) u107 107),Z1105,Z1105⟩,⟨(R u104 Z2080 104),Z5867,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6890,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4620 u43 43) u107 107),Z7567,(R Z488 u76 76)⟩,⟨(R u121 Z1280 121),(R (R (R Z5473 u43 43) u91 91) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2441,Z6314,Z2441,Z2441⟩,⟨Z3530,(R (R Z6999 u28 28) u116 116),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z707 7),Z4983,Z7701,(R u7 Z707 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5607,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2668,(R Z6646 u116 116),Z2668,Z2668⟩,⟨Z3758,Z7124,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4254 u91 91),Z7282,(R u65 Z70 65)⟩,⟨Z943,(R (R Z5282 u43 43) u107 107),Z943,Z943⟩,⟨Z1919,(R (R Z5793 u43 43) u107 107),Z1919,Z1919⟩,⟨(R u121 Z2961 121),(R Z6808 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4436 u43 43) u107 107),Z7455,(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),Z5392,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2162 u46 46),Z6014,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3352,Z6911,Z3352,Z3352⟩⟩,⟨⟨(R u12 Z551 12),Z4688,Z7604,(R u12 Z551 12)⟩,⟨Z1358,(R Z5494 u91 91),Z1358,Z1358⟩,⟨Z2487,Z6386,Z2487,Z2487⟩,⟨Z3574,Z7038,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5022 u43 43) u107 107),(R Z7742 u28 28),(R u71 Z746 71)⟩,⟨(R u1 Z1668 1),Z5629,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6716,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨Z3823,Z7167,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z194,Z4301,Z7309,Z194⟩,⟨(R (R u84 Z1018 84) u116 116),Z5310,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1977,(R (R Z5815 u43 43) u107 107),Z1977,Z1977⟩,⟨(R u57 Z3029 57),(R Z6839 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4544,(R Z7502 u28 28),(R u71 Z365 71)⟩,⟨Z1177,(R Z5418 u91 91),Z1177,Z1177⟩,⟨(R u100 Z2279 100),Z6110,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3425,Z6940,Z3425,Z3425⟩⟩,⟨⟨Z626,Z4921,Z7639,Z626⟩,⟨Z1487,(R (R Z5533 u43 43) u107 107),Z1487,Z1487⟩,⟨Z2560,Z6469,Z2560,Z2560⟩,⟨Z3619,Z7059,Z3619,Z3619⟩⟩,⟨⟨Z788,Z5046,Z7772,Z788⟩,⟨(R Z1736 u36 36),(R (R Z5708 u43 43) u107 107),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2831,Z6742,Z2831,Z2831⟩,⟨Z3861,Z7199,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4058,Z7234,(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R Z5215 u91 91),(R Z7832 u116 116),(R u65 Z849 65)⟩,⟨(R u100 Z1794 100),(R (R Z5755 u43 43) u107 107),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2869,Z6767,Z2869,Z2869⟩⟩,⟨⟨Z288,(R Z4347 u91 91),Z7371,Z288⟩,⟨(R u117 Z1067 117),Z5344,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5845,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z3211,Z6870,Z3211,Z3211⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z4599 u43 43) u107 107),Z7532,(R u12 Z452 12)⟩,⟨(R u84 Z1226 84),(R Z5459 u91 91),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2403,Z6206,Z2403,Z2403⟩,⟨Z3498,(R Z6980 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4958 u91 91),Z7677,(R (R Z676 u30 30) u46 46)⟩,⟨Z1588,Z5575,Z1588,Z1588⟩,⟨Z2655,(R Z6566 u28 28),Z2655,Z2655⟩,⟨Z3708,(R Z7097 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4195 u91 91),(R Z7263 u116 116),(R u1 Z41 1)⟩,⟨(R u84 Z902 84),Z5266,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1876,Z5776,Z1876,Z1876⟩,⟨(R u57 Z2941 57),Z6790,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4392,Z7428,(R u7 Z316 7)⟩,⟨Z1118,Z5377,Z1118,Z1118⟩,⟨(R u121 Z2115 121),Z5958,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3319,Z6894,Z3319,Z3319⟩⟩,⟨⟨(R Z492 u76 76),Z4640,Z7582,(R Z492 u76 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5478 u43 43) u91 91) u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2450 u107 107),Z6326,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3546,Z7003,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z716 7),Z4989,Z7714,(R u7 Z716 7)⟩,⟨Z1637,Z5614,Z1637,Z1637⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z6665 u116 116),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,⟨Z3763,(R Z7133 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4276,(R Z7290 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z969 u91 91),Z5290,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R Z5797 u43 43) u107 107),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6814,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),Z4460,Z7473,(R u71 Z333 71)⟩,⟨(R u7 Z1148 7),Z5398,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2177,Z6030,Z2177,Z2177⟩,⟨Z3359,Z6919,Z3359,Z3359⟩⟩,⟨⟨(R u12 Z559 12),Z4698,Z7619,(R u12 Z559 12)⟩,⟨(R Z1366 u28 28),(R Z5500 u91 91),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2507,(R Z6410 u28 28),Z2507,Z2507⟩,⟨Z3591,Z7044,Z3591,Z3591⟩⟩,⟨⟨Z754,Z5029,(R Z7751 u28 28),Z754⟩,⟨(R u65 Z1694 65),Z5635,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6720,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,⟨Z3828,Z7176,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4308,(R Z7322 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5314 u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1995 7),Z5820,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),(R Z6844 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4560,Z7508,(R u104 (R u71 Z369 71) 104)⟩,⟨Z1197,(R Z5425 u91 91),Z1197,Z1197⟩,⟨(R (R Z2291 u76 76) u107 107),Z6126,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3437,Z6947,Z3437,Z3437⟩⟩,⟨⟨Z632,Z4934,(R Z7646 u28 28),Z632⟩,⟨(R (R Z1497 u94 94) u125 125),Z5541,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2582 u54 54),Z6490,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3641,Z7068,Z3641,Z3641⟩⟩,⟨⟨Z800,Z5054,Z7781,Z800⟩,⟨Z1743,(R (R Z5722 u43 43) u107 107),Z1743,Z1743⟩,⟨(R Z2848 u53 53),Z6748,(R Z2848 u53 53),(R Z2848 u53 53)⟩,⟨Z3866,Z7204,Z3866,Z3866⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37955 ok37955)
