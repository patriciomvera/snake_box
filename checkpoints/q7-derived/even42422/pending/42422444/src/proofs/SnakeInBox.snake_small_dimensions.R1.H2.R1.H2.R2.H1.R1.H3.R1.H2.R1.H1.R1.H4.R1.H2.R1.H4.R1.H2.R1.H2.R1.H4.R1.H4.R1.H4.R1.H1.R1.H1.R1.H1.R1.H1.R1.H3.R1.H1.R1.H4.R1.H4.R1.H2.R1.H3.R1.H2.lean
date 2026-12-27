import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def s22160 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954857687056285740) (lf 90117) (lf 90117)) (node (lf 100067236438150) (lf 792723704303190036) (lf 100067236438150) (lf 100067236438150)) (lf 14295916691) (lf 3277083)) (node (node (lf 95118293049477) (lf 116556286443604) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879686289) (lf 999906880422395972) (lf 11879686289) (lf 11879686289)) (lf 761941) (lf 3375445)) (node (node (lf 116558702747794) (lf 134701181485078) (lf 116558702747794) (lf 116558702747794)) (lf 12953575599) (lf 13355992207350703931434) (lf 9060024331)) (node (node (lf 4228112407) (lf 1103512765085892696) (lf 4228112407) (lf 4228112407)) (lf 1630345) (lf 8121147479) (lf 119856096542810))) (node (node (node (lf 1597575) (lf 954863184614424630) (lf 1597575) (lf 1597575)) (node (lf 1351106279510458380) (lf 8191075027137100775446) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 1098995421161226388) (lf 3309867)) (node (node (lf 1302667) (lf 1008926170144309338) (lf 1302667) (lf 1302667)) (node (lf 34638307680295) (lf 1071957877524906022) (lf 34638307680295) (lf 34638307680295)) (lf 140202833862863) (lf 3408225)) (node (node (lf 1543675913) (lf 134702523744288) (lf 1543675913) (lf 1543675913)) (lf 175926223028256) (lf 13503516619794991923246) (lf 119855827861544)) (node (node (lf 6509830173) (lf 999889286357303304) (lf 6509830173) (lf 6509830173)) (lf 129207314768067) (lf 1007707) (lf 128652189565034))) (node (node (node (lf 11074117765) (lf 8043735284817523802176) (lf 11074117765) (lf 11074117765)) (node (lf 3288719403) (lf 8191246163922941165590) (lf 3288719403) (lf 3288719403)) (lf 6510288983) (lf 3506485)) (node (node (lf 5436088337) (lf 1144042956669255786) (lf 5436088337) (lf 5436088337)) (lf 12886417590) (lf 12986944728738600517664) (lf 3539307)) (node (node (lf 120407194837147) (lf 1103489671985922086) (lf 120407194837147) (lf 120407194837147)) (lf 1597507) (lf 1958065) (lf 105562176667712)) (node (node (lf 8265006124671624773776) (lf 7010429357724455305228) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 5436465223) (lf 140203773386943) (lf 954848890963263516))) (node (node (node (lf 2751602697) (lf 9371999937318829768768) (lf 2751602697) (lf 2751602697)) (node (lf 16040452267) (lf 101166211170342) (lf 16040452267) (lf 16040452267)) (lf 104576584825607806998102042) (lf 3227975)) (node (node (lf 10134659219) (lf 1103503963624030216) (lf 10134659219) (lf 10134659219)) (lf 1581245) (lf 15772442819) (lf 3506553)) (node (node (lf 86322065875085) (lf 134704134553680) (lf 86322065875085) (lf 86322065875085)) (lf 116561454579844) (lf 13651140118577370775602) (lf 123154362794070)) (node (node (lf 11544076450) (lf 882806691430170636) (lf 11544076450) (lf 11544076450)) (lf 14966972615) (lf 3178765) (lf 94566053412904)))) (node (node (node (node (lf 286731) (lf 8634085127377715462188) (lf 286731) (lf 286731)) (node (lf 10994466657705893576714) (lf 828753600833699860) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 51133264076869) (lf 3391773)) (node (node (lf 774704907479523466) (lf 1053962166686400598) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 450611) (lf 999913477492162640) (lf 450611) (lf 450611)) (lf 53332690034775) (lf 3490133)) (node (node (lf 1237015) (lf 101165137092630) (lf 1237015) (lf 1237015)) (lf 140200686117039) (lf 131407411962027) (lf 9060679691)) (node (node (lf 10805829783) (lf 828743704423596040) (lf 10805829783) (lf 10805829783)) (lf 1777861) (lf 8523800631) (lf 123154362990688))) (node (node (node (lf 1335443) (lf 1053942375477067830) (lf 1335443) (lf 1335443)) (node (lf 164929965760524) (lf 891802896239738902) (lf 164929965760524) (lf 164929965760524)) (lf 52232775720983) (lf 3457325)) (node (node (lf 1695879) (lf 1053962166686498906) (lf 1695879) (lf 1695879)) (node (lf 11437512780695877238806) (lf 891817192172601406) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1144037465621479630) (lf 3375461)) (node (node (lf 5972877321) (lf 134701986906160) (lf 5972877321) (lf 5972877321)) (lf 106115691421857) (lf 17114718443) (lf 1053936877918584843)) (node (node (lf 6510092321) (lf 972878683709308936) (lf 6510092321) (lf 6510092321)) (lf 1053962173196812426) (lf 2007229) (lf 85769960357916))) (node (node (node (lf 13221798021) (lf 954868682172563520) (lf 13221798021) (lf 13221798021)) (node (lf 3154468903) (lf 8191327230915257237530) (lf 3154468903) (lf 3154468903)) (lf 8120901717) (lf 3244351)) (node (node (lf 11879456909) (lf 675614719150833672) (lf 11879456909) (lf 11879456909)) (lf 12886417590) (lf 123710025179345) (lf 3342703)) (node (node (lf 10671579283) (lf 1103489672254357546) (lf 10671579283) (lf 10671579283)) (lf 6644359235) (lf 1712305) (lf 105561169854475)) (node (node (lf 2886000675) (lf 7674512144379207122956) (lf 2886000675) (lf 2886000675)) (lf 6375989323) (lf 140203706269886) (lf 85769960734748))) (node (node (node (lf 106507) (lf 1053958868151484500) (lf 106507) (lf 106507)) (node (lf 8781505959783715651750) (lf 792727003911815210) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410684874907) (lf 3162443)) (node (node (lf 10403111059) (lf 1103475376589717516) (lf 10403111059) (lf 10403111059)) (lf 12953559197) (lf 2916450) (lf 3375485)) (node (node (lf 846764701413228692) (lf 1103490773510832196) (lf 846764701413228692) (lf 846764701413228692)) (lf 12027664488512300269574) (lf 2007219) (lf 128651921014870)) (node (node (lf 11544076420) (lf 8191327223218675843084) (lf 11544076420) (lf 11544076420)) (lf 1513262256791076880) (lf 3244303) (lf 116556286296104)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371999926323713490988) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234467) (lf 999900282278887444) (lf 11611234467) (lf 11611234467)) (lf 12544200349672429731908) (lf 3522845)) (node (node (lf 647199) (lf 123153356161110) (lf 647199) (lf 647199)) (node (lf 12282388627) (lf 828759099599880230) (lf 12282388627) (lf 12282388627)) (lf 69825364451415) (lf 3391835)) (node (node (lf 5838921751) (lf 1103500666028621846) (lf 5838921751) (lf 5838921751)) (lf 17114325167) (lf 1071986469458690218) (lf 981870489734168604)) (node (node (lf 12819095707) (lf 828744803935240200) (lf 12819095707) (lf 12819095707)) (lf 14564335753) (lf 17114783927) (lf 128649974824971))) (node (node (node (lf 872488965) (lf 981884782378696758) (lf 872488965) (lf 872488965)) (node (lf 103915728511141) (lf 8191147084731138834454) (lf 103915728511141) (lf 103915728511141)) (lf 52232641372183) (lf 3211569)) (node (node (lf 7600842271574581133446) (lf 1144034160576233562) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802102669479) (lf 999907981276201030) (lf 135802102669479) (lf 135802102669479)) (lf 1144037465621381278) (lf 3506533)) (node (node (lf 5972959241) (lf 134703329083460) (lf 5972959241) (lf 5972959241)) (lf 106115557171377) (lf 17114718383) (lf 100064618528822)) (node (node (lf 123708011454623) (lf 5534689831825006821388) (lf 123708011454623) (lf 123708011454623)) (lf 5033730061) (lf 69826438225983) (lf 8633895967397272535068))) (node (node (node (lf 319495) (lf 1144019866924793920) (lf 319495) (lf 319495)) (node (lf 7449468967) (lf 855774099891798048) (lf 7449468967) (lf 7449468967)) (lf 1794139) (lf 3350935)) (node (node (lf 14026940553) (lf 1103478674856214536) (lf 14026940553) (lf 14026940553)) (lf 12819259563) (lf 123709958062288) (lf 3506547)) (node (node (lf 1286173) (lf 1103490772168654896) (lf 1286173) (lf 1286173)) (lf 14161600707) (lf 974931) (lf 1008922873824018516)) (node (node (lf 11476967587) (lf 738672811656265740) (lf 11476967587) (lf 11476967587)) (lf 7449862223) (lf 3350935) (lf 8634085118581622439964))) (node (node (node (lf 1155211) (lf 981901273845153876) (lf 1155211) (lf 1155211)) (node (lf 11215841098488869093392) (lf 936845490522816560) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 120410617757850) (lf 3440973)) (node (node (lf 14161240211) (lf 1103469879568367636) (lf 14161240211) (lf 14161240211)) (lf 69823350956087) (lf 61029808136231) (lf 3473789)) (node (node (lf 1302559) (lf 1103512763743715396) (lf 1302559) (lf 1302559)) (lf 113263053914246) (lf 1859795) (lf 9329115222)) (node (node (lf 56628540203047) (lf 828744804740546580) (lf 56628540203047) (lf 56628540203047)) (lf 1712273) (lf 3211543) (lf 123153356161064)))) (node (node (node (node (lf 1335429) (lf 8043735279319965663286) (lf 1335429) (lf 1335429)) (node (lf 15771984035) (lf 7674755343157132083220) (lf 15771984035) (lf 15771984035)) (lf 117112149942421) (lf 3260711)) (node (node (lf 1187975) (lf 139646433280086) (lf 1187975) (lf 1187975)) (node (lf 20669939732) (lf 909828290939273254) (lf 20669939732) (lf 20669939732)) (lf 105785658223678075989245982) (lf 3539291)) (node (node (lf 100065692762246) (lf 101165405528090) (lf 100065692762246) (lf 100065692762246)) (lf 9371810785588483047582) (lf 15906726061) (lf 1144000076319801372)) (node (node (lf 14966841503) (lf 828750301493461000) (lf 14966841503) (lf 14966841503)) (lf 1663051) (lf 206716307161176) (lf 9329115238))) (node (node (node (lf 9463472261) (lf 1053942376416755766) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488486564) (lf 972878684648833046) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 53332287348821) (lf 3375413)) (node (node (lf 2214731785) (lf 9371999954911015813216) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651925142) (lf 1071975470918910040) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 53332690018385) (lf 3391851)) (node (node (lf 10404098780955983101962) (lf 134704671260760) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 869299194305118384) (lf 1958125) (lf 1053942377423388726)) (node (node (lf 123708011454609) (lf 6124985642184786214924) (lf 123708011454609) (lf 123708011454609)) (lf 1495245659191197708) (lf 14093884496544365527102) (lf 954848888681562140))) (node (node (node (lf 1368199) (lf 9371954901322555981888) (lf 1368199) (lf 1368199)) (node (lf 12819243183) (lf 891813892027105312) (lf 12819243183) (lf 12819243183)) (lf 104576584825608357357961290) (lf 3522881)) (node (node (lf 7674638256168252833928) (lf 1103490769484300296) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 104466222563482) (lf 1859683) (lf 3408249)) (node (node (lf 10478164980977407000588) (lf 1103512762401538096) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1613893) (lf 1007667) (lf 116556286296075)) (node (node (lf 12013854883) (lf 972867688861466636) (lf 12013854883) (lf 12013854883)) (lf 16040730831) (lf 3383707) (lf 85769960865820))) (node (node (node (lf 1155085) (lf 8634085149367948017748) (lf 1155085) (lf 1155085)) (node (lf 11879702701) (lf 122058140057694) (lf 11879702701) (lf 11879702701)) (lf 6241869853) (lf 3178833)) (node (node (lf 5704491029) (lf 1103475377126588436) (lf 5704491029) (lf 5704491029)) (lf 11732696719620923834398) (lf 61030076604459) (lf 3383707)) (node (node (lf 6375612447) (lf 1103500669518282826) (lf 6375612447) (lf 6375612447)) (lf 14564335815) (lf 2007253) (lf 119853613269003)) (node (node (lf 88859811120685952352403462) (lf 828750302298767380) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 6107603027) (lf 3490073) (lf 8633895976193365557292))))) (node (node (node (node (node (lf 286725) (lf 1053936877918928940) (lf 286725) (lf 286725)) (node (lf 819750800901554310) (lf 101166076821524) (lf 819750800901554310) (lf 819750800901554310)) (lf 14698569923) (lf 3293467)) (node (node (lf 6346382602072256233604) (lf 1053958869091172436) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953460881) (lf 999907979934023750) (lf 12953460881) (lf 12953460881)) (lf 6241820701) (lf 3391829)) (node (node (lf 116558232961156) (lf 1103473178237517846) (lf 116558232961156) (lf 116558232961156)) (lf 12953575583) (lf 131407546245291) (lf 100064618266635)) (node (node (lf 6375596055) (lf 5460866824533992112136) (lf 6375596055) (lf 6375596055)) (lf 14564335813) (lf 8121147447) (lf 1144034161180262490))) (node (node (node (lf 1204363) (lf 9371900852629469298742) (lf 1204363) (lf 1204363)) (node (lf 164929965760554) (lf 747687708163620886) (lf 164929965760554) (lf 164929965760554)) (lf 1098997070629994644) (lf 3375405)) (node (node (lf 1695883) (lf 8634085152666482901082) (lf 1695883) (lf 1695883)) (node (lf 34638307581975) (lf 8191327237512327004198) (lf 34638307581975) (lf 34638307581975)) (lf 140202833862815) (lf 3440993)) (node (node (lf 5972877333) (lf 1103500666699710496) (lf 5972877333) (lf 5972877333)) (lf 1441187619047604256) (lf 13503584176538449985582) (lf 9060679720)) (node (node (lf 53328528777233) (lf 828753600028393480) (lf 53328528777233) (lf 53328528777233)) (lf 981897982089117834) (lf 1007709) (lf 139647037456504))) (node (node (node (lf 13221601413) (lf 8265096213702441074752) (lf 13221601413) (lf 13221601413)) (node (lf 3288719399) (lf 8191327228716233981974) (lf 3288719399) (lf 3288719399)) (lf 8120901719) (lf 3522869)) (node (node (lf 5436219409) (lf 1103458883646619656) (lf 5436219409) (lf 5436219409)) (lf 12886417590) (lf 12986944728738600452128) (lf 3260783)) (node (node (lf 10537361555) (lf 1103490771497566246) (lf 10537361555) (lf 10537361555)) (lf 4765294659) (lf 16040730801) (lf 105562176798784)) (node (node (lf 1008911880453079184) (lf 7231790286609372577804) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 6376005711) (lf 140204243271902) (lf 9371900838335818137628))) (node (node (node (lf 9740061023700435124228) (lf 1144019866925072448) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12819226791) (lf 891803996690890790) (lf 12819226791) (lf 12819226791)) (lf 122610245066955) (lf 3260743)) (node (node (lf 10403094675) (lf 1103463281961631756) (lf 10403094675) (lf 10403094675)) (lf 1548461) (lf 15772442787) (lf 3539321)) (node (node (lf 88521223348365) (lf 134704671424600) (lf 88521223348365) (lf 88521223348365)) (lf 1630279) (lf 2023669) (lf 123154631229526)) (node (node (lf 94569074278532) (lf 909828289194442764) (lf 94569074278532) (lf 94569074278532)) (lf 16040714439) (lf 3293453) (lf 100063611633704)))) (node (node (node (node (lf 548875) (lf 1008900882584829996) (lf 548875) (lf 548875)) (node (lf 90068884478223274941366282) (lf 828759098391920660) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 51133264076821) (lf 3440925)) (node (node (lf 774704907278172292) (lf 119854821228630) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 417827) (lf 1071971071530221648) (lf 417827) (lf 417827)) (lf 69825498701915) (lf 3539285)) (node (node (lf 5838659603) (lf 1103486372377247766) (lf 5838659603) (lf 5838659603)) (lf 12819292335) (lf 131407411765419) (lf 819740903148535836)) (node (node (lf 12819112095) (lf 7969660047360073564168) (lf 12819112095) (lf 12819112095)) (lf 14564237449) (lf 7986798679) (lf 123153356161035))) (node (node (node (lf 1597587) (lf 100063611895862) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 828753600967917590) (lf 97318390292645) (lf 97318390292645)) (lf 48934106488855) (lf 3506477)) (node (node (lf 1433759) (lf 119854821326938) (lf 1433759) (lf 1433759)) (node (lf 105015777091751) (lf 972881985465417790) (lf 105015777091751) (lf 105015777091751)) (lf 1008928926708908190) (lf 3391845)) (node (node (lf 2214764553) (lf 16443179172) (lf 2214764553) (lf 2214764553)) (lf 106115691389105) (lf 16040943823) (lf 94566053412875)) (node (node (lf 53330676293649) (lf 999900281473581064) (lf 53330676293649) (lf 53330676293649)) (lf 8634058124478159274122) (lf 1941693) (lf 7822194192156302082076))) (node (node (node (lf 1105927) (lf 1008911876090413120) (lf 1105927) (lf 1105927)) (node (lf 4228243499) (lf 747687708834709536) (lf 4228243499) (lf 4228243499)) (lf 8120967257) (lf 3277119)) (node (node (lf 14026940557) (lf 1103466580228128776) (lf 14026940557) (lf 14026940557)) (lf 1573049) (lf 123710025179297) (lf 3482023)) (node (node (lf 14698143899) (lf 134702523875376) (lf 14698143899) (lf 14698143899)) (lf 13356277955) (lf 130857723101360) (lf 1144019867529101376)) (node (node (lf 3422871587) (lf 7969660049559096819724) (lf 3422871587) (lf 3422871587)) (lf 7449731147) (lf 3187075) (lf 8634058096983858167836))) (node (node (node (lf 221195) (lf 116556286312532) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 855777398695116842) (lf 1450033) (lf 1450033)) (lf 122060489244874) (lf 3195211)) (node (node (lf 12013723795) (lf 134702523580428) (lf 12013723795) (lf 12013723795)) (lf 12684992669) (lf 23891558468) (lf 3391869)) (node (node (lf 846764701413228684) (lf 1103492972534120516) (lf 846764701413228684) (lf 846764701413228684)) (lf 12027736546106338197510) (lf 2023651) (lf 128649974693899)) (node (node (lf 56627600613411) (lf 5903633724897170210836) (lf 56627600613411) (lf 56627600613411)) (lf 1712335) (lf 3260687) (lf 123151745466408)))) (node (node (node (node (lf 1106053) (lf 1144008871808794668) (lf 1106053) (lf 1106053)) (node (lf 129204227498147) (lf 7453367392674450538516) (lf 129204227498147) (lf 129204227498147)) (lf 12544200349672429731860) (lf 3162407)) (node (node (lf 647215) (lf 1144037459110920278) (lf 647215) (lf 647215)) (node (lf 1466531) (lf 855785095410728998) (lf 1466531) (lf 1466531)) (lf 69825364451407) (lf 3440987)) (node (node (lf 84023517546408279781031942) (lf 1103503964563554326) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 17114325151) (lf 1071986469458493610) (lf 85768752300043)) (node (node (lf 14966579355) (lf 7969669054559328321544) (lf 14966579355) (lf 14966579355)) (lf 1712265) (lf 17047675062) (lf 8053899271))) (node (node (node (lf 1409359877) (lf 8634085132875273601078) (lf 1409359877) (lf 1409359877)) (node (lf 97318390243469) (lf 855785094336987158) (lf 97318390243469) (lf 97318390243469)) (lf 103367511432038939215151126) (lf 3244337)) (node (node (lf 1187857) (lf 1053965465221382240) (lf 1187857) (lf 1187857)) (node (lf 135802505322647) (lf 936859785516154954) (lf 135802505322647) (lf 135802505322647)) (lf 1144036915530023070) (lf 3539301)) (node (node (lf 1261056276323024916) (lf 134703463301190) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 106115557171361) (lf 140203773485263) (lf 981884783385329718)) (node (node (lf 106113677893777) (lf 5682263784414951669772) (lf 106113677893777) (lf 106113677893777)) (lf 5436383245) (lf 14093884496544902529118) (lf 7822284264148849655836))) (node (node (node (lf 581639) (lf 8634058116775067467840) (lf 581639) (lf 581639)) (node (lf 7449600047) (lf 999889287967916064) (lf 7449600047) (lf 7449600047)) (lf 51133398212635) (lf 3375425)) (node (node (lf 11879587985) (lf 134702523547656) (lf 11879587985) (lf 11879587985)) (lf 12819194011) (lf 123709958062240) (lf 3539315)) (node (node (lf 18143888236557) (lf 1103496269726875696) (lf 18143888236557) (lf 18143888236557)) (lf 15235342531) (lf 974899) (lf 1008922874092453972)) (node (node (lf 12013838499) (lf 828744804203675660) (lf 12013838499) (lf 12013838499)) (lf 14027448523) (lf 3449251) (lf 1008892086491807772))) (node (node (node (lf 1269899) (lf 8634058127770183745620) (lf 1269899) (lf 1269899)) (node (lf 11215908654132681342992) (lf 108864000524358) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 6510321755) (lf 3457357)) (node (node (lf 1220629) (lf 134701181468692) (lf 1220629) (lf 1220629)) (lf 69823350956079) (lf 65427854647335) (lf 3506557)) (node (node (lf 2214846491) (lf 1103496271203270726) (lf 2214846491) (lf 2214846491)) (lf 14564253893) (lf 1859763) (lf 139647037456470)) (node (node (lf 88858040197222780681601030) (lf 7969669061156398088212) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 15101206673) (lf 3227927) (lf 8053899304)))) (node (node (node (node (lf 1597573) (lf 8265096208204882935862) (lf 1597573) (lf 1597573)) (node (lf 8633859947400709554314) (lf 8191327227616722354196) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 119311307415701) (lf 3309863)) (node (node (lf 1302673) (lf 128650914381910) (lf 1302673) (lf 1302673)) (node (lf 20669939732) (lf 936849888703545382) (lf 20669939732) (lf 20669939732)) (lf 123710025195727) (lf 3277151)) (node (node (lf 100066162565254) (lf 1103492969715548186) (lf 100066162565254) (lf 100066162565254)) (lf 1581121) (lf 1941677) (lf 100064618266664)) (node (node (lf 1318945) (lf 7969714090555602108424) (lf 1318945) (lf 1318945)) (lf 7181393995) (lf 25233924184) (lf 139646433280011))) (node (node (node (lf 10000343173) (lf 9371999931821271629878) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488486540) (lf 999900282413105174) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 66526426882133) (lf 3391797)) (node (node (lf 3288473609) (lf 1144037459111116896) (lf 3288473609) (lf 3288473609)) (node (lf 9076626847213796245654) (lf 8191327255104513048646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 53332689952801) (lf 3441003)) (node (node (lf 85232590831888008332066826) (lf 134705073913950) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 869299194305118368) (lf 16040960209) (lf 100064618807350)) (node (node (lf 864779649745649808) (lf 6272559594774731063308) (lf 864779649745649808) (lf 864779649745649808)) (lf 1495245658788495372) (lf 140204310388959) (lf 8265096193911231774748))) (node (node (node (lf 1630343) (lf 1053947873035337792) (lf 1630343) (lf 1630343)) (node (lf 16040468655) (lf 972878685319921696) (lf 16040468655) (lf 16040468655)) (lf 104576584825608357357961242) (lf 3547567)) (node (node (lf 1204243) (lf 1103492968507588616) (lf 1204243) (lf 1204243)) (lf 104466222497946) (lf 843875) (lf 3424633)) (node (node (lf 10478164982626875768844) (lf 134702926594110) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 696389) (lf 811091) (lf 116557561659476)) (node (node (lf 15235080355) (lf 999889286625738764) (lf 15235080355) (lf 15235080355)) (lf 13893198023) (lf 3178761) (lf 1053928082765594652))) (node (node (node (lf 3020136461) (lf 1008922872817385556) (lf 3020136461) (lf 3020136461)) (node (lf 12953460911) (lf 130854233079918) (lf 12953460911) (lf 12953460911)) (lf 6510321749) (lf 3244369)) (node (node (lf 117108525670547) (lf 1103478675661520916) (lf 117108525670547) (lf 117108525670547)) (lf 96114251527134608588390430) (lf 13355992209000575549514) (lf 3408255)) (node (node (lf 2080595991) (lf 1103500669920936016) (lf 2080595991) (lf 2080595991)) (lf 1712327) (lf 2023543) (lf 1053962168632688730)) (node (node (lf 819750800901554310) (lf 7969714097152671875092) (lf 819750800901554310) (lf 819750800901554310)) (lf 6107619411) (lf 3522841) (lf 819749698234925100))))) (node (node (node (node (node (lf 548869) (lf 94566053756972) (lf 548869) (lf 548869)) (node (lf 26940786663433) (lf 882795696850763796) (lf 26940786663433) (lf 26940786663433)) (lf 14698569875) (lf 3326235)) (node (node (lf 702640716170477700) (lf 9371999948313946046548) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 864788446912544912) (lf 972888581193007178) (lf 864788446912544912) (lf 864788446912544912)) (lf 761885) (lf 3424597)) (node (node (lf 954848892909928580) (lf 1103478675795738646) (lf 954848892909928580) (lf 954848892909928580)) (lf 17114341567) (lf 130307900137643) (lf 9060401163)) (node (node (lf 6375858207) (lf 738671711876186120) (lf 6375858207) (lf 6375858207)) (lf 1712325) (lf 8523800679) (lf 123154362843232))) (node (node (node (lf 1335435) (lf 981884780365398070) (lf 1335435) (lf 1335435)) (node (lf 1351106279510458380) (lf 792723704437407766) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 48934106587207) (lf 3391789)) (node (node (lf 1302663) (lf 1008926171352268890) (lf 1302663) (lf 1302663)) (node (lf 65425170161703) (lf 972878685991010346) (lf 65425170161703) (lf 65425170161703)) (lf 140202699612367) (lf 3490145)) (node (node (lf 2214780937) (lf 134701315817510) (lf 2214780937) (lf 2214780937)) (lf 175926222913568) (lf 13503584176538181550126) (lf 8053391371)) (node (node (lf 53330676293661) (lf 855785093397463048) (lf 53330676293661) (lf 53330676293661)) (lf 1053955576127045770) (lf 25502367836) (lf 139646433427467))) (node (node (node (lf 11074183301) (lf 954868680964603968) (lf 11074183301) (lf 11074183301)) (node (lf 4228259887) (lf 8781650060673777647638) (lf 4228259887) (lf 4228259887)) (lf 66526963769429) (lf 3359031)) (node (node (lf 9731940489) (lf 1103463281693196296) (lf 9731940489) (lf 9731940489)) (lf 12886417590) (lf 12986944728738332016672) (lf 3285391)) (node (node (lf 120407060603027) (lf 1103500667102363686) (lf 120407060603027) (lf 120407060603027)) (lf 5033730115) (lf 1941681) (lf 105559961894923)) (node (node (lf 1008911880453062800) (lf 7305577262904345001996) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 7449747535) (lf 140204243271870) (lf 1008892084881113116))) (node (node (node (lf 79174032212100) (lf 981901273039814740) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452263) (lf 909818395200405542) (lf 16040452263) (lf 16040452263)) (lf 122610245066907) (lf 3293511)) (node (node (lf 12013707411) (lf 1103466580496564236) (lf 12013707411) (lf 12013707411)) (lf 1548445) (lf 128658095751330) (lf 3187075)) (node (node (lf 103914654638229) (lf 122058139721822) (lf 103914654638229) (lf 103914654638229)) (lf 56630687883331) (lf 2007267) (lf 9060532310)) (node (node (lf 11074289796) (lf 936849886958714892) (lf 11074289796) (lf 11074289796)) (lf 16040845519) (lf 3162383) (lf 116554004594728)))) (node (node (node (node (lf 286739) (lf 94566053888044) (lf 286739) (lf 286739)) (node (lf 10994736874783047434250) (lf 891813891221798932) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 48933972254741) (lf 3473693)) (node (node (lf 253969) (lf 1144034160575987798) (lf 253969) (lf 253969)) (node (lf 417811) (lf 1071978768111616094) (lf 417811) (lf 417811)) (lf 69825498701911) (lf 3359063)) (node (node (lf 3691241495) (lf 1103492969447112726) (lf 3691241495) (lf 3691241495)) (lf 12819292319) (lf 129207851638955) (lf 954848891969896476)) (node (node (lf 14966595743) (lf 8191020976244990836744) (lf 14966595743) (lf 14966595743)) (lf 1613961) (lf 7986798647) (lf 123154631426144))) (node (node (node (lf 1597603) (lf 8265123229802647207990) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 7305658333195195957270) (lf 95119232770189) (lf 95119232770189)) (lf 52232641470535) (lf 3522861)) (node (node (lf 1695903) (lf 1053962167626055770) (lf 1695903) (lf 1695903)) (node (lf 105015777091735) (lf 909834889216999492) (lf 105015777091735) (lf 105015777091735)) (lf 1144037465621479582) (lf 3424613)) (node (node (lf 5972959253) (lf 12349374587) (lf 5972959253) (lf 5972959253)) (lf 106115691389089) (lf 16040943791) (lf 864791193073483830)) (node (node (lf 106113677910173) (lf 8191246156226359771144) (lf 106113677910173) (lf 106113677910173)) (lf 5436432453) (lf 16376496316) (lf 774704905868115996))) (node (node (node (lf 73735) (lf 1053947873035206720) (lf 73735) (lf 73735)) (node (lf 7449468971) (lf 792723705108496416) (lf 7449468971) (lf 7449468971)) (lf 15101272277) (lf 3309887)) (node (node (lf 10805715081) (lf 1103469878763061256) (lf 10805715081) (lf 10805715081)) (lf 12819341483) (lf 123710025113761) (lf 3359091)) (node (node (lf 14698111123) (lf 1103486374122078256) (lf 14698111123) (lf 14698111123)) (lf 13624713411) (lf 1007735) (lf 116557292945492)) (node (node (lf 6644097059) (lf 8191020978444014092300) (lf 6644097059) (lf 6644097059)) (lf 6375989319) (lf 3195139) (lf 981870488727535644))) (node (node (node (lf 352267) (lf 1144030862041071700) (lf 352267) (lf 352267)) (node (lf 35737416605737) (lf 101166882258992) (lf 35737416605737) (lf 35737416605737)) (lf 122060489244826) (lf 3260747)) (node (node (lf 14161207443) (lf 1103500665357533196) (lf 14161207443) (lf 14161207443)) (lf 1564735) (lf 2916420) (lf 3416479)) (node (node (lf 846763051944411276) (lf 1103496271069052996) (lf 846763051944411276) (lf 846763051944411276)) (lf 12027736550504854511622) (lf 2023635) (lf 9060679766)) (node (node (lf 56628003282983) (lf 738672812193136660) (lf 56628003282983) (lf 56628003282983)) (lf 15101206735) (lf 3293455) (lf 8053768232)))) (node (node (node (node (lf 1138821) (lf 7822284278442500816950) (lf 1138821) (lf 1138821)) (node (lf 15772000427) (lf 7674728321559367811092) (lf 15772000427) (lf 15772000427)) (lf 12544200348022960848916) (lf 3211559)) (node (node (lf 81605370723245044590002182) (lf 128649974825046) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466515) (lf 882806693175001126) (lf 1466515) (lf 1466515)) (lf 69825364451359) (lf 3473755)) (node (node (lf 100615985488019) (lf 134701181517850) (lf 100615985488019) (lf 100615985488019)) (lf 140200551833775) (lf 1062978719843958954) (lf 85770967646236)) (node (node (lf 12819095703) (lf 8191029983444245594120) (lf 12819095703) (lf 12819095703)) (lf 1777801) (lf 206716307161176) (lf 9060679782))) (node (node (node (lf 4630585349) (lf 1008906380142968886) (lf 4630585349) (lf 4630585349)) (node (lf 103915460010125) (lf 891813891356016662) (lf 103915460010125) (lf 103915460010125)) (lf 103367511405016791359471638) (lf 3260721)) (node (node (lf 1140957193) (lf 123153356210272) (lf 1140957193) (lf 1140957193)) (node (lf 7010591510958326464662) (lf 972888582535184458) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1843297) (lf 3457383)) (node (node (lf 1261056276323008520) (lf 134703731736650) (lf 1261056276323008520) (lf 1261056276323008520)) (lf 106115557105825) (lf 140203773485231) (lf 100064618659894)) (node (node (lf 123705863938193) (lf 5903624713299868942348) (lf 123705863938193) (lf 123705863938193)) (lf 6241689613) (lf 14093884496544902529086) (lf 8633941003393546321948))) (node (node (node (lf 1122439) (lf 981890279936835648) (lf 1122439) (lf 1122439)) (node (lf 11879702699) (lf 1071946882005975072) (lf 11879702699) (lf 11879702699)) (lf 52232909840411) (lf 3408193)) (node (node (lf 14027071633) (lf 1103486371437723656) (lf 14027071633) (lf 14027071633)) (lf 12013887643) (lf 123709957996704) (lf 3252619)) (node (node (lf 10478164982626875818004) (lf 1103500667773452336) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 14161633475) (lf 1007715) (lf 116555078336523)) (node (node (lf 15235063971) (lf 7969714092754625363980) (lf 15235063971) (lf 15235063971)) (lf 14027448519) (lf 3514795) (lf 9371954881531346681884))) (node (node (node (lf 1400971) (lf 981901275053113428) (lf 1400971) (lf 1400971)) (node (lf 11215908654132681310224) (lf 111063023779914) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 6241869909) (lf 3490125)) (node (node (lf 237589) (lf 90169886597140) (lf 237589) (lf 237589)) (lf 69823350956063) (lf 13208400242012121219110) (lf 3539325)) (node (node (lf 2214846487) (lf 1103500669249847366) (lf 2214846487) (lf 2214846487)) (lf 1630405) (lf 1728691) (lf 139646433148939)) (node (node (lf 88859811084653856798556166) (lf 8191029990041315360788) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1728595) (lf 3277079) (lf 128650914381864)))) (node (node (node (node (lf 1204359) (lf 954863183406465078) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 828750302432985110) (lf 1417261) (lf 1417261)) (lf 1098997070630109380) (lf 3326247)) (node (node (lf 1433745) (lf 1144042956669141078) (lf 1433745) (lf 1433745)) (node (lf 2523156) (lf 972878685722574886) (lf 2523156) (lf 2523156)) (lf 140202833862875) (lf 3318163)) (node (node (lf 819742003734659206) (lf 1103500666297057306) (lf 819742003734659206) (lf 819742003734659206)) (lf 35738356162593) (lf 1957999) (lf 105562176487464)) (node (node (lf 6509830175) (lf 8191075019440519381000) (lf 6509830175) (lf 6509830175)) (lf 99740291233317385788735498) (lf 1040507) (lf 128651921129578))) (node (node (node (lf 11074084997) (lf 1144014369366933558) (lf 11074084997) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 1071957876451164182) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 5973401685) (lf 3424565)) (node (node (lf 5435957257) (lf 128650914381926) (lf 5435957257) (lf 5435957257)) (lf 9076653869361651826838) (lf 53332287299617) (lf 3457387)) (node (node (lf 10404368998033136959498) (lf 134702523793446) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 869299194305052832) (lf 16040960177) (lf 100063611633675)) (node (node (lf 1008894837821505680) (lf 6493920523659648335884) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1695823) (lf 140204310388927) (lf 954848889755303964))) (node (node (node (lf 1122313) (lf 105561170165824) (lf 1122313) (lf 1122313)) (node (lf 11745452199) (lf 999900283084193824) (lf 11745452199) (lf 11745452199)) (lf 104576584825608357357895706) (lf 3162439)) (node (node (lf 1812127763) (lf 1103496267042521096) (lf 1812127763) (lf 1812127763)) (lf 103366039781530) (lf 876643) (lf 3449251)) (node (node (lf 88521223397525) (lf 134703329247300) (lf 88521223397525) (lf 88521223397525)) (lf 5704818693) (lf 811059) (lf 1144030862645379156)) (node (node (lf 15235113123) (lf 828753600296828940) (lf 15235113123) (lf 15235113123)) (lf 14966972619) (lf 3227913) (lf 9371999917527620468764))) (node (node (node (lf 80999653353768227677749252) (lf 9371954912317672259668) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 106114751766673) (lf 936853187104211006) (lf 106114751766673) (lf 106114751766673)) (lf 794717) (lf 3293521)) (node (node (lf 117108525670533) (lf 134702523645972) (lf 117108525670533) (lf 117108525670533)) (lf 11732696719070564040734) (lf 13355992209000575549482) (lf 3441023)) (node (node (lf 4228112411) (lf 1103503968455868496) (lf 4228112411) (lf 4228112411)) (lf 1777863) (lf 8523817079) (lf 119855828107354)) (node (node (lf 95668720124038) (lf 8191075026037589147668) (lf 95668720124038) (lf 95668720124038)) (lf 14698586323) (lf 3195163) (lf 8633941012189639344172))))) (node (node (node (node (node (lf 155659) (lf 981879284820557868) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 1071946881200668692) (lf 1400875) (lf 1400875)) (lf 1744981) (lf 3375389)) (node (node (lf 774698310208405636) (lf 1144030862041350228) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466419) (lf 972891879727890512) (lf 1466419) (lf 1466419)) (lf 1826911) (lf 3473749)) (node (node (lf 116558702747780) (lf 134702523662358) (lf 116558702747780) (lf 116558702747780)) (lf 140200686117047) (lf 131407411962059) (lf 9060532235)) (node (node (lf 10805829787) (lf 6493920521460625080328) (lf 10805829787) (lf 10805829787)) (lf 14027366537) (lf 8523800663) (lf 123152148201483))) (node (node (node (lf 1597579) (lf 1008906378532274230) (lf 1597579) (lf 1597579)) (node (lf 164929764409356) (lf 101166076837910) (lf 164929764409356) (lf 164929764409356)) (lf 52232775721031) (lf 3440941)) (node (node (lf 1433735) (lf 9371954915616207143002) (lf 1433735) (lf 1433735)) (node (lf 11437512784544503578646) (lf 8191327243009885143088) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 140202699612319) (lf 3514795)) (node (node (lf 5972959255) (lf 134701584252970) (lf 5972959255) (lf 5972959255)) (lf 106115691421881) (lf 110621361574202983892762670) (lf 94564845453323)) (node (node (lf 6509830161) (lf 891813890416492552) (lf 6509830161) (lf 6509830161)) (lf 1053962173398212746) (lf 2007277) (lf 954848888546983964))) (node (node (node (lf 13221666949) (lf 8634031095177303195712) (lf 13221666949) (lf 13221666949)) (node (lf 7449485359) (lf 828753601236353050) (lf 7449485359) (lf 7449485359)) (lf 6510288981) (lf 3522871)) (node (node (lf 10805715085) (lf 1103464381204840456) (lf 10805715085) (lf 10805715085)) (lf 1515702) (lf 12986944727638820388896) (lf 3309935)) (node (node (lf 14698127515) (lf 1103503965637296166) (lf 14698127515) (lf 14698127515)) (lf 5033746499) (lf 15906513073) (lf 105562176946240)) (node (node (lf 1335331) (lf 7453151215494289850380) (lf 1335331) (lf 1335331)) (lf 5302214727) (lf 140204243140798) (lf 1053928081825906716))) (node (node (node (lf 1138699) (lf 1008922871206690900) (lf 1138699) (lf 1138699)) (node (lf 16040583343) (lf 999890387747979302) (lf 16040583343) (lf 16040583343)) (lf 122610245001371) (lf 3342663)) (node (node (lf 14161191059) (lf 134701181403148) (lf 14161191059) (lf 14161191059)) (lf 12953559213) (lf 23891558468) (lf 3219847)) (node (node (lf 103914654638221) (lf 1103500668712976446) (lf 103914654638221) (lf 103914654638221)) (lf 56630687948871) (lf 2007251) (lf 6845808651)) (node (node (lf 94569074278532) (lf 7969930265536739541004) (lf 94569074278532) (lf 94569074278532)) (lf 1712209) (lf 3211535) (lf 1008922871206674472)))) (node (node (node (node (lf 548899) (lf 1053936878858616876) (lf 548899) (lf 548899)) (node (lf 11745468587) (lf 972878684514615316) (lf 11745468587) (lf 11745468587)) (lf 51132995510293) (lf 3490077)) (node (node (lf 647185) (lf 1053965465221333078) (lf 647185) (lf 647185)) (node (lf 1499315) (lf 828755801064947750) (lf 1499315) (lf 1499315)) (lf 53332690001951) (lf 3359067)) (node (node (lf 5838725143) (lf 1103496267982045206) (lf 5838725143) (lf 5838725143)) (lf 17114325175) (lf 1071986469458690250) (lf 85770967367708)) (node (node (lf 10671579287) (lf 6493929528659879837704) (lf 10671579287) (lf 10671579287)) (lf 1777873) (lf 7986667575) (lf 1144037459715145824))) (node (node (node (lf 7158066364012550996100) (lf 8634058111277509328950) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059277) (lf 8191102048734865047574) (lf 103915460059277) (lf 103915460059277)) (lf 47834326425623) (lf 3178801)) (node (node (lf 1695919) (lf 9371999951612480929882) (lf 1695919) (lf 1695919)) (node (lf 101717107859607) (lf 936856486981271620) (lf 101717107859607) (lf 101717107859607)) (lf 9371954918371161129118) (lf 3457381)) (node (node (lf 5972860937) (lf 134702926430270) (lf 5972860937) (lf 5972860937)) (lf 106115691323553) (lf 17114718415) (lf 954863185621057590)) (node (node (lf 123705863954589) (lf 8191327221019652587528) (lf 123705863954589) (lf 123705863954589)) (lf 5436432397) (lf 2089087) (lf 7822239228152575868956))) (node (node (node (lf 188423) (lf 105561170034752) (lf 188423) (lf 188423)) (node (lf 4228243495) (lf 101166076919840) (lf 4228243495) (lf 4228243495)) (lf 15034163412) (lf 3326271)) (node (node (lf 11879456905) (lf 134701181370376) (lf 11879456905) (lf 11879456905)) (lf 12819341467) (lf 123709622460577) (lf 3424627)) (node (node (lf 8043492070650799079562) (lf 1103489672657010736) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 13624729795) (lf 974947) (lf 116557561380948)) (node (node (lf 11208532131) (lf 8781316788803793485836) (lf 11208532131) (lf 11208532131)) (lf 7449731143) (lf 3318163) (lf 1008892085283848220))) (node (node (node (lf 614411) (lf 8265123246295321624660) (lf 614411) (lf 614411)) (node (lf 35737416605713) (lf 855780697230000176) (lf 35737416605713) (lf 35737416605713)) (lf 122060489179290) (lf 3342667)) (node (node (lf 12013756563) (lf 1103464382010146836) (lf 12013756563) (lf 12013756563)) (lf 35738356211743) (lf 56631493189671) (lf 3441021)) (node (node (lf 846764701413179532) (lf 1103500669115629636) (lf 846764701413179532) (lf 846764701413179532)) (lf 98531217821735768159698950) (lf 2023603) (lf 8053768203)) (node (node (lf 56628540153895) (lf 6493929535256949604372) (lf 56628540153895) (lf 56628540153895)) (lf 1843409) (lf 3326223) (lf 119854821228584)))) (node (node (node (node (lf 1204357) (lf 954863182332723254) (lf 1204357) (lf 1204357)) (node (lf 15772016811) (lf 8191246162823429537812) (lf 15772016811) (lf 15772016811)) (lf 12544200349672429617172) (lf 3227943)) (node (node (lf 1187979) (lf 8053899350) (lf 1187979) (lf 1187979)) (node (lf 2523186) (lf 891813892429758502) (lf 2523186) (lf 2523186)) (lf 105785658228184424664121374) (lf 3490139)) (node (node (lf 86871553228934) (lf 1103475377529241626) (lf 86871553228934) (lf 86871553228934)) (lf 140200551833759) (lf 1941739) (lf 85769960259595)) (node (node (lf 14966579351) (lf 738678308946051080) (lf 14966579351) (lf 14966579351)) (lf 972891882010476680) (lf 25233924214) (lf 8053899275))) (node (node (node (lf 1409392645) (lf 100063612026934) (lf 1409392645) (lf 1409392645)) (node (lf 130303739076749) (lf 936849887629803542) (lf 130303739076749) (lf 130303739076749)) (lf 1777753) (lf 3309873)) (node (node (lf 3288473613) (lf 1053965466160939104) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925158) (lf 999917876880851032) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 53332690051105) (lf 3359083)) (node (node (lf 1269787) (lf 134704134389840) (lf 1269787) (lf 1269787)) (lf 106115288670369) (lf 1144045712696787118) (lf 100062403674123)) (node (node (lf 123708011454621) (lf 738671712144621580) (lf 123708011454621) (lf 123708011454621)) (lf 1495245659191197764) (lf 14093884496544902398014) (lf 864776898415689756))) (node (node (node (lf 1237127) (lf 1008911877701107776) (lf 1237127) (lf 1237127)) (node (lf 11879702695) (lf 828753601639006240) (lf 11879702695) (lf 11879702695)) (lf 50033349713947) (lf 3440961)) (node (node (lf 14027202705) (lf 1103489669972656136) (lf 14027202705) (lf 14027202705)) (lf 104466222563498) (lf 123709555343520) (lf 3375481)) (node (node (lf 10478164982626875817996) (lf 1103503966308384816) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 15235375299) (lf 1007699) (lf 116557293224020)) (node (node (lf 11476983971) (lf 101166076755980) (lf 11476983971) (lf 11476983971)) (lf 14966989007) (lf 3547567) (lf 1053928081826037788))) (node (node (node (lf 1663115) (lf 9371927890719907987540) (lf 1663115) (lf 1663115)) (node (lf 106114751783085) (lf 118759605174360) (lf 106114751783085) (lf 106114751783085)) (lf 761947) (lf 3539277)) (node (node (lf 696341) (lf 1103473178103300116) (lf 696341) (lf 696341)) (lf 11732417495893667069982) (lf 1925227) (lf 3359103)) (node (node (lf 4228128799) (lf 1103503967784779846) (lf 4228128799) (lf 4228128799)) (lf 13356277897) (lf 1108019663920054450) (lf 119855827959898)) (node (node (lf 88859811120685952419553286) (lf 738678309751357460) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 5839167571) (lf 3293463) (lf 139646433427496)))) (node (node (node (node (lf 1335431) (lf 8634031089679745056822) (lf 1335431) (lf 1335431)) (node (lf 26941055131661) (lf 7969714098252183502870) (lf 26941055131661) (lf 26941055131661)) (lf 1098997070630109332) (lf 3195179)) (node (node (lf 1695889) (lf 139646433427542) (lf 1695889) (lf 1695889)) (node (lf 1499191) (lf 999900283486847014) (lf 1499191) (lf 1499191)) (lf 123710025195679) (lf 3342687)) (node (node (lf 2214780949) (lf 134701181567008) (lf 2214780949) (lf 2214780949)) (lf 175926223028272) (lf 69826438324327) (lf 9060401192)) (node (node (lf 4362346525) (lf 101166076723208) (lf 4362346525) (lf 4362346525)) (lf 129207314800843) (lf 1007723) (lf 128650914381835))) (node (node (node (lf 10000375941) (lf 954868679890862144) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 7305766419586253045782) (lf 1433647) (lf 1433647)) (lf 66526963769431) (lf 3473717)) (node (node (lf 3288604689) (lf 139646433427558) (lf 3288604689) (lf 3288604689)) (lf 9076653868811560468630) (lf 12986944728738600517712) (lf 3506539)) (node (node (lf 10671595675) (lf 1103486373450989606) (lf 10671595675) (lf 10671595675)) (lf 869298094524989600) (lf 1958097) (lf 1144014369970962486)) (node (node (lf 1008911880453079196) (lf 828743704692031500) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 5436465227) (lf 140204310257855) (lf 8634031075386093895708))) (node (node (node (lf 2751537157) (lf 1053947873974894656) (lf 2751537157) (lf 2751537157)) (node (lf 12819226795) (lf 8191327234213792120864) (lf 12819226795) (lf 12819226795)) (lf 104576584816600607743361050) (lf 3211591)) (node (node (lf 3422740499) (lf 1103500665089097736) (lf 3422740499) (lf 3422740499)) (lf 104465551409306) (lf 7181492323) (lf 3473785)) (node (node (lf 88521223397517) (lf 134703731900490) (lf 88521223397517) (lf 88521223397517)) (lf 14295802051) (lf 679987) (lf 119855827861590)) (node (node (lf 94569074278532) (lf 7453250294686092181516) (lf 94569074278532) (lf 94569074278532)) (lf 16040714443) (lf 3326217) (lf 1144000075715772444))) (node (node (node (lf 95118293082253) (lf 1053958868151615572) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953460909) (lf 999903581887512638) (lf 12953460909) (lf 12953460909)) (lf 6510321693) (lf 3342673)) (node (node (lf 85771907383428) (lf 1103500665894404116) (lf 85771907383428) (lf 85771907383428)) (lf 12953575607) (lf 13355992209000575352874) (lf 3473791)) (node (node (lf 6375596059) (lf 1103503968992739416) (lf 6375596059) (lf 6375596059)) (lf 14564253833) (lf 8121147495) (lf 119854821228555)) (node (node (lf 100066766635142) (lf 747687708029403156) (lf 100066766635142) (lf 100066766635142)) (lf 14295916739) (lf 3244315) (lf 8634031084182186917932))))))
set_option maxRecDepth 524288 in
private def p22160 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x194632886c88d3f194434f467f8ca219fa34ec69d0d8d1a6e362869a80231b9c00845a58dea1692377c6f30b491bae37585a48da71bc42d246d18dde16922b0c6d30ac11b3636885608b9b1b342b040118b9a00425e9c17d04960bda5a5c05116952e162d08b848b6f16742db4b1180ea2c42585c07516150e8e03b83a2811701c404543a580ee0e921d4c0770751080e02c820283ff01640ff420180b2080210dc0750435107e2bc841e823b015c08e408380e2020a044c0710111045e02b8116884715e4211441d8af21072210c57908412b1e0398ac6829f01cc0a74abf80b22afa5e8c63f0c531b2c3144bcf840a184a042c071018e02125e6c18d099606f25e5c4cb037d0dc602d8370979306342594bc7899606342584bc58a521722326c69d0c9919be328866e83d307a40fc4bc380560d825e0c1cf177f09940fec05903f92ef601683609777026c04f84b28c3f187c106445784c214da229c45708a62b822f5c3d70a9502562f580948c3300e402a861895db00f45764bb9807a2c0a5dbc0d7176b0f5c0584bb38636070a5d0c06d16bd197632e85da8b9f013403785cf1741197e2fe865e95ff013457f43a780ee0e9a5cdc347173507de0fb8094969709245a54baf81ae2eba5d8c65f0cd71b9c3354baf80ea09540584281850202c25d6c0d303790eae03b83aa9757016412b80b0974b05f40358ba497530f5c2594ba787ca12ca5d2c0dd17470a8c5af43a787a60e9a2f6c0950bda1a74363852495ff081457f4ba1877e01341a3836a95ff2bfc5a545e98bd202525cfc07707be0e9a2f4c5e90bba018a2f7c5ef01292e762d882fc973713e41ce4ae989762ba22f2c5e501292e660f481f495ff2bfc13a4b9784fe0cf2319c5dd0c65184e18e827483ef184c0fb4b958b620bea325c6c50c952d56008809516aa1732310c69d0c412e4e0708b908233015c08c4b9180ae065c08b4b8b82fa01ac5c54b8d80ae03845c64b8f80ae2e360c481168ccf19443334b0182c62c025c5c2f70272193434e860297130104116c22d03a2077a2f3c5e701292ba604a83e915d217925c3c32b057d07ee0e781fa970b11cc1fd848908b508260368208970709b41924b4380aa00ec5a14b818db6195a5bfc6d916ed2df62cb8b7b8b4a1b6437686ea96f3015c07081188bab0fe422484750ba92c2658484c096ef15f42cb4b758df61a46376869096e7160c2cb46a38d46130236dc6dd0db52dc62f6809496df0fbc26b46838dda1a0a2dbc587091a16da5b6c4db15b92d1e0638b468def1be437b8b3896d70f64058461f812a2d5430f46d5839213c40fc46178daa185a5b4c195055a046a2eec6d50bb9046e02b811a96bf013c04a8b5f02252d8e06a84cf03852d7603b83a6966f2cdc2cb408780e2021a5a4cb4904e12b862b085a515c21b325adc5d90b6d186e373861e8c272d7430b45d180a22d8a2e7c667012a17442f745cb8c26186c2e585cf0bb619945ad4b678bd202525adcb5b00c52d9604a836b0bd2198636a866096c707240fa4b61868e10c41b74065807601922f9c6d50be52d7e2f98b5d8daa17a231bc5cf0c6d2d6e002836a968f01c40b18b4683f7098c02c82ab03f51806362860096b301c40424b5196a2184a5abc6e50c2517f637385fc8cbb1b9432e4b558dce179a5a9c09b0509186606280648beb17d4362861896a31b942ed4af380ee2bca5a7c5cf0c352d3637d86b98dda1ae20f4c61b012a173c2f641e183c200640f44b4b839207ca5a4c0950c5e1b942f24b47807e020a5a2cacd0b29176637b85d90dd31ba42d24b43819a01925a0c3e109652b3e2be8ace8c8f10dc2cc45d78bae191a59fc1d903b615da2eac4130d1216642ea86e0967b11fc0d084c0967715fc2ca4b398afa2caa59bc6d90c771bb431d46a38d46174e2e986db0b292cbe36d85d30cae0c7a261c5a509862cbc3754b358b1216da329c653166706a419046458df21912598c5170b592cbe37686a0965b06941904b2b8b3a16da31ec63d0642174c32b4b298dee1be431c4b27853207562d281d50c792c9608882a68d9f1b3c2b04b238c161a1636e86849643128458b45f98baa17e258fc6810d1f1be4347468d8df21a3258ec2d905b60a4c10d4b1b962615da58cc6dd0c792c5e141827b01612c5629c85ac962700a401584e496230774130821a961f163c220811108652c3617485ac9617097410d4b098db61b743514b0785b20b7403a81d104be086a582c30505b12c0e02a80cf00c92c0607080fe95ff184c372862e95fb0b8c16e4afb85ce16b257cc09f015a06f2331c6630d8a17d257bc0a3015200ba276c4ed15eb169435681d58dba1bba0e9c1d303aa15da579c3dd07552bc61f280b0942f286c4fa842b142d2bbe0c684aa95db0334575c05500c9071604c80a5038106fe0e2809b037d2ba63728678895b01dc1a68ae8895312b405684a895d30f4c1d14ae78b4a0c7c37586ed0ca92b9623b85a107361164571c5a50d1e2b8637c86e895bf16841cd84fe95bb165c56dc4e915b31b64355c6ed0d552b5e1118ad58b4a18a436586f095a7168423b839b08bd2b46239845a959f165c2da8acd8dae2b2e37c86f6959316042218598958f03c40a74ac58b061662200c3ff080200ba561c5991583154c14b4abf83ae09741014abd88e6168424483fb08b1) (ReplayFast.packedGroup 6 0x19a435c8c170e260b942d685790ea9313e1fe842098930ca45bb879a8a031b4c35e8500988f1adc311475589021d52389c4850e25310e3498c398db6165a614c55f0531308e10a8afc983b121c23649df8ad216b23c8c1b706751176245845c8f0f01ac0378c1307f21a4c3bcc68508251c9e2be859889ff11fc611446987fa11aa194c329183a1e1c3938779093a11a427f846d0b8617242b182ce86530ca434a86bd182d0a0613c82808e4f0ca42d0847715c513fe19486950d7a13fa383c2e30b5911a619486950d7a15b427f85c2865330743c3806b18860ca41fa856d0b8614a43c8846915a61de2234cc1d0f0e310c194856d0b8614a4297870700ce01bc034806d080611a41d2846e88d315b42e1852f0a62171c234819101620fcc16984d5181e277a194c06b00de0ca43aa8c130e4e1de2609c47518251c9e3938713183a1e1c6218767828e11b23a2c5310a5e02c462283f309a91c9e60e878707de1c9a39bc53101611c9e60e878718860ca43aa848300d601a426a84d1033610dc3a28c2902ae1c9c30585c70db6164439b8ac50f2d1d1660e8787188601ac03485630b8614a40ab87910c1a1af46154727983a1e1c62183290eaa120c61c877908da0b3e16785ac865330743c38c430af21c9c2e382ed188e1c4c61485ad18921354268819b065210dc3a287670f2e1604626c59918972e041904c49988e1c4c60e878718861c9c2e1852f0a62171c383806707e602c40c8848508da30e43bc4c47983a1e1c62185790e4e170c29785310e0e019c62284d50a7630da622c1b5035e02c2393c579183a1e1c62187270e2630a42d68c4509fe17241f784d50a96062c19480d30375311660e878718861e5c2bd864787de1aec36d864709a130a6035806f00d2305c36086bf090a184433a83b902ae0f9c0cd84d48e4f15e4034806d05ca16b428d8c1718521c9a621c06b00de121c24e87790ece0fec2304c4181f2056261dc43b184d30e6035806f08be0fec3b34c2d85da0c8260ecc2d183a11fc23d8c390e25307660e87911843167c37486b71855307661684b500d630ec3bc8c1d0e8a30842d685790eaa1e5c2228c3f18461c4c0a3844f123930fe30586110db630f62d2854d0b313086034806d18420b8c30687270c52089a61dcc2d18761c4c2d0806b00de30f42d685790dd21d543478c12987b16842d2861118460b843a24c3b8b4230b4035806f15c6304c61cc7550af230de17285ac986b085416b4c1d983a30ce1828c2e986309fc2a54c2f8a521712616c47d182e145c35b87910b3e1ba2615c06f00da3052614c6c10c5a089a613cb7b0b31307660e87670f2e10fc2bd85990db21ae460b4c258b7e0b62611c06b00d2307a60ec7670f2e10fc2c887370ac630743a28ac50db218242d68c2185ca308423f8712984301ac03482e50e26307e0d28156983b158c60c4c1b970a174c3494c1985c216b227fc06f00da147429484fe982f01bc03685170f22305626e850089ff13fc3c84c1387f2117a608c0510cca19845a78b67001207d2607c071018e02c232ec36b0cba018a606c18d01aa2ed2331c04f08621b2c33181129817091418e8b710c9a0bda563c465158d30261b08389083d301e22884aa980b0f5c25844e589ca15da1a9c5910b850d461a983510aed187e036824b0c3d300e19a85ac980314bc2e14bff84b2034c197828496a32d440f94bfd97a2088a5fdc057032a02c2266c4cd03850cc619885ac97f30a7c08d4bf7807e021a299c5330b852fd628b85138a52144a5f7c31905ca2fba2a3c5470b592fa6064804117d12fce0be813897e30c645f7c28f05b92fb618180b097d709640cc8bb697d308cc0434af183322bc25f3c34306d12f9629580b097c70f841b84af184ce2bc25f0c5170a2908de14b863b0caa0c7a11ac237046a16b25efc5e50bde176c3338063000b00141b44bdd8862044a5edc15101fd0d2e1a5837097b312145674bd780822d625eac1d303cd2e962e6863885830cb4160403980722d625cdc5c104ce0c625cccaf509d52d86063808696b7065408d4b358196021a57fc03f01152b4628c823a959f169432c83208df305fc2f246f5808208dc04346f388ee19a2378c03b15d51bb60708116810b00fc0b18084857b00ac08b42b5856a15bc15e46eb80a22e620fbc05103ed1b9e2ce8b5a8b9f0f1c2e746e584862bfa2e5c0530b95184e12286128dbb01bc5cd46d5849e2e92367c0530da91b2e1e48b608d93167456746c78b3a2cd2031c04d00c513fe2cf84fe8a03167c28044fd8b3e13f227dc59f09f511862d0846088bb168422e44598b42116209cc06b027107ce02881f2841701b4105413b80d604ea09ec06b02790dae029836a80fb01a403e436980a60da21b7c05306dd0db6029836c83f301440fc41f580a207d2089c04f02250836036820c873b01bc1ce45b38b3a16ca22fc5a108bd116e2d0845a8d8b168456845b58b3a16d22dcc59d0b71019602b80648d5b1b7436746a78dba1ab2334c6ed0dd5189637686248c131bb430445e58dca179232dc6e50cd1196632d86588c87196c321462d8cb618b2308c65b0c2117ee32d85fa8d4b1a9c35246978d4e1a5a344c6a70d1119d635386748c1f1a9c30746bd8d961af235ac6cb0d6919ce36586728d5f1b2c35745cd8df2173235bc6f90d6d)) (q (ReplayFast.packedGroup 6 0x14062cf8500985330a4209450189ba140262cc0f918b136ae2ce8da98afa309a6d3cb7b0b3536160d28d8499ef10fc6134c098092302230fc17d0c3d172e2d385ca8cc7060c33142fd84960bf22e7c0bd0b9d1b9605d86e4995311ec6544caf88ea32ba645c17f19ed321e1e78c8a8dbb0964643445d88e61172104c24b0411184e05f86128d9f0f1c36e424d849a1b3a365c0530d95356e0c98d5a9a0703a46814da585e21b1a5cdc1991735041e23d81068f0f11d43c34b0585c22c12563c193158d2c462848b109b172d640218d8a9b47146c28b8da11b46027c04480871b1e006c1d44da38a36145c6d08b5d074a363c00d808a9b4336246cc80868e53145c3944d9f96ba0e941fe8d9d869a10826cdcb5d074a0d543b34d998032006c610c21b015e0e92394cc210e51365e2e185c90ada0b4c2364d9589e20ca26c9c4f103e936460a3846e9b1f16ac6c6c1470ed711b42ba82dc8e5301a40368729044e189c36d879f15921daa6c5c01b007e313c1d44d89813a027c10d802d0749361e1f2826101611ca628d87289b0b169430881569b0715bc16b4d8181e60a726bfc44d09a135f60db84d49af7051c6af4d79839e080a623c227188e30aa6bbc28f056d35d61838cf89ae7095c1004d718052005c0f24d6f839e07fa6b6c0bb03e935ae2ba82ba8cbb032c04441f58cba07d2677c1c919dd35a602281049acf0d6c63e4d658b1616042c388be9ac70b741158b069ac30d6c4404039818a00e26afc3fd08d92d162be8b449abb0c6417082dc9617075c5854d5b87ba119c25748439ab6210c21d88569ab710e421f88489ab3095c0fe4ce5887a1104221887a8ec315fc67247518ec21d4421f874c8ec3111421d87609aaf0a245704ce589b633942cb4d0189e234026a7c47507f210425a2cb450b65301e2648c068a4b14941958d4e9aab08143914d53853e0b126a8cd2b0b59353e2d783189a9b1b7c2cd415f82be2d626a5c643053935262c085989a8f072437545d18492174259bcb371971351600e80130af2040a6a1c147051e0b626a0c73b1a2716446894d3f8aa60a6269ec6d9039b18ec65c41cb839a072c2e64d3b8b2a173436b4d39803a004c2d682e901fd34de0f787228e2b1c540d287469a6b19ac30a4d338c760a72695c0a9004234aa698c6d91a5f18ec14b4d2d814a02640e18d1e9a57145c1d24d29851e0aea32ec00f0006197268bc2e51a2d347e02b80551a3d349e02f8b548e370a8c38d4237851208da319ccbb052d09c631982709a4b0bb415f49ad80b6015c02a89af132a10ac4d6471f8eca1cc40f7871e9a4726a409389909a3f27e468f898900ae0154690c11f1321347e02b89f900aa26624fcc9f9024a04ac4f849f993f2048450e4d1d83f217d40894d1b803a004c0814d19824a29724c6c05700aa26544ce811f1319345e0a381689a2b0c14170833c9a27016402b830f1a230a3c15f49a780b6015c02a8a35134e049452c4d0f80b22982536c20514d93436009801f03c9342e02c8057060e0ad2654c0f7020d172e2d48ca883eb172c0fa4d098436341e1478d0585c60b62681c18f022d340612881f499ff02b404f81c299fb027c04e85c10a6d33ee1a683a299f316442e24cf788aa04f25cec18504a62e7267ac17b01ba044a679c04f03062dc2678c3570aed33be12481f899db311426a4ceb8da61af427d4ce98d7a1a52673c117057d318e1708c628e1b03d407b870c99cb1b6435584e6995b15442a98cac99c7164418385c697ef16ac0b58bf702d1338633a86b099bf11cc24584589787005c5e14cdd84da08a266dc043011533663688cd796320a5a66ac3ad1529334e346843299a301dc039846e999f044451d4c6f98de1302666cae3170930ee2c08c3a999711dc5be45138a2e144a664c6cd198f1a242084cc5820605b2661c4ab0b91330614c86430dc6166265fc44d083932f62748cbb8d5e18fa65cc289053132c6174807100e632c265bc0f302d9316662c85a4996b13742744cb380ee01cc24e846e996306dc0b54caf888e0fe42094b258b1e2c92656c413053232ae321868a9953079411e4ca78d5e139a652c6bd09f9328e00a802503c9327e64f85968a2701dc03a85129943160c1538599193f175c3714c9d8916116a64dc6ad0df91de63bc86d099331e6c2084c978a52152a64ac25d1927075c0fe41dd8aee077416e46918d221a842604c91839e07f25d8c3c7068e0dbc5d8839c991f034c19b8284991b0f2c1a384f106dd322e278836c94e302ec05e8a70991316142da4c8781a6062c0584c8581a6320e0c680b099030c8432a86570c761b6c56146f78dee1b5a63fc4dd15b931f626e84ea98f731b4058807305b931e61d78c77875a270a63ac9cb025226c25bacb7508b531ce06a80c7139131c6022810298df1a943774c6d80ea097c0584c6b80920792634c18f01d20472633c4fd05da081c16b4c659632195a631c2ff051e0b5a566cacd16550cfe19f8beb09ad318626d84e8820f0fdc21c84128203041c00b810098bf18243504c5d84be0c6262dc49b07491e5e1fe841c86530ca43cb4c598c220562628c2e318a1315e58c829c98ab1a9c35d4c5385d6314628d85ac989301a40368226982f0a2432182968f371a24377475588e61302389c3fd083d0ca619486d918910ca6194879b0b3a) (q (ReplayFast.packedGroup 6 0x38ca6edcddb0c7e0a5a6eace0f073233ae67584851ba9376e26e86af09d137562cf86d1163238cc4104ceb8b3e12143688ceb0db614742e1857b0b2d374e2c68adc8f6316345be4279876a1fe470782791b9e1f5c3d8835b09b60a2431984ea9b9f120471247f985ca37146cd4279876a383c13c8cf10ff133861dd8ce109d51fe607c848307320d6c2ab8cb9198a1fe26d0c0f909063682338c35b00f619c26d0ce051c5933c62418e24876b0ed46a58cf1090236843e185d31b831f046d3c4dd1b6136862428cf09b331a9c65a4cf199e237ec4428b7f110533c61da8d4b19e238946d34d8d86b61f6c2ce86ef0da21a2435384eb0ab63754208440d881a31f26a5c2e51b1933c613c8e2501f20e643d58cc580f60d6c2ab83bb053619cc2ac86d290070d5467847ab90220d6c2ce86ef0d1210541fb88028cef352c2d2467181f20eec33886770d0a184420a8c4107ea04dc236479b815e027c57e46c189be147c27d464780f60eea1dac2790732081c3238cc5090a105c1da87be882f105c6cc8da10f350ed63d58c150d761b04353862d18fa0ed41134cc58902191a610c2e5028e11b42b385ac8c8f191c70e8e0c982f01ec1134bd7982e1692423ccb910751c1e170828f05fe0b62323c2791b42081c1cc87070c8e14043ed88c105ca051c0b6859d06b611b407986ef07ea373a3cdc2e5028e3312323c70704f2368410383990c8e38746ea879a8c8f0b940a3816d0c8e03cc6ed470784f21c1c1038e1d101e211c4604afd850a36e256ac3d31bed211e2ce807b10872b54113470781f2376c10383991c11191e21b839908da0d547008e270749105e014802b184109e613c82e3108e105c6de8dc10e0e0c442b3846d05a6381c240848508fa1eea20bc84705c609e41cc841715fa12042e987b30c8e0b8c24287c308fa1eec383856905ae0bb426e8b770db21b8c35c865909f60c7c28e826b0a9608e411d83f317ad105e42382790732081c24085d3082e1ece24287c08c8f12143d945d3890a1efa20bc4850f8611f42be87bb0c8e305213cc41705c6211c6e982791c5e360c7078e1b05da0c4c70388430ba5312e21b8c4a9087167c42187c1109221ec6f185a49087167c4218e350f7a1eec2bf8c270f7310fc3dc48438b3e21142bf8843184d38d62cf85a50c86378c40d8e3385120a5a718c1a5159d38be20b8dfb1c19210e421883e9bc7190c1918287052d375e1788ace882f0b8c4238dd304f2105c6c18e0f1c360c4c7038e251bae03e43ed87b11bc637e66fc8ac49baf38b46eb88b69c5b378c6ed4e2b86b6139a703c0771b8a0e9401080b105020fcc11d8c0f09a9105e42384171c4a381c6d3c7db0fba16746ea8da69c530d6c2764e2787a61342703ce0701f23814460835b1c4316742764e07916e03e46f08dda9097210c4254e059bb636ce21b8e06882f211c20b4279813a02bc13c83a50476006c5ac4afd84fe36e411c823b074a010401681e48c7b0bc431e43238c2219640d282e315fa0b5c09b82ed183e0c8c03c826b0475105e7128e0511821f6c2ce80f906b61bbc3448db3082d38162228e05088a3882712c59f0da60d6c3578c7c9c4715fc2cb4e2181f2376a6dcc3d31b71387e202814d08d9387610383990a01386e1828dbc9c3315bc5824e0b87a60e926e9c207108e0e647058e0f0a02374c70bc88310fe385626d8e138afe2b726e9c50106b6374c3ed883901f232e42abc6410c861a242d285570829374e7048dd290b71d8442d4dd38a02376c3b08dd29c230d6c3b04e0f861e16442e34e0b840e0e6470585011c1b22144348e0d110610dc21f8e0710f138362c3859d184e220a705c207108e0e64280879b1c1223043ed889b0b3a03e41ad83f71b99382621b8e011c0f0fbc268479b8a02381c07c8ddb118216741ad879b082d376e6568dda9c0f1f6c702c7c70fba16042ce8c269c070d6c64c4e01888a10ec280888e908f051c4234bf1829e2fc26c1cd830b8d37fe14483fb15c137f621d87c49bf7167c26e8af595ea13a26fcc2891a6133ae2cf84dd19d52c8e59181069bef06ec26a4889914610fc4444df59b8e16626f9c0770802107420f834d01f600ba6f8c58709221b9a6ebc7db10be06946eb4d9d80ee00bc07f8d9c9bdf1aec3538c7c9bdb038c07f4deb85e2312a67bc58119ed37a6015801b0205175607b84490ba937960108de48bab32b42ea4de7859624aa6f2c0a907551ac634486b09bc711146f0c43b111d377e17682f11a1220e26eec18f01d2053a6edc5990db230a631d868318512cb61768b2d0b313766698859a9baf0bb418788390c7b18f465c4b7f8b3a2dfa6eac43b0f8d372e46088ad0b3a372a61ccc390d75374e07c87d69ba306940ad4dcf8d1210526e6c79b0829372e5718cde9b9318e414b4dc79a661b6266fc3f919bd310e1fc8cdf0afa310a6e1c0f91b852c7e1fc8c13163e10426e2cdbb1801370e0d28cb918ca0c926e0c3131b792e061928b810b2d36fe00d81e49b7b171c6ddc5630b5936e61ef854a8def1bdc2cc4b2d97022cb2423c46d0ace1c1a2e9c8790f7e211c4418869165a160421f85d30cad34f669e8ac49897312c5624db796320a626dac6d1163232e25bfc66916fd36ce21c889a9b6315f456e4daf81f2105c655829c9b5b06940aa4c5f98be05520e0c1870381) (ReplayFast.packedGroup 6 0xf4c016801b06aa0d343e18c010ade1f1426a88150842057417282dd1b8a146c10d47c5980215ec3e28df3086e22823e2c59f0f8a2df23e1c7cf07520d341aa802d16ba0f4c05680af01be15e403b89db09aa2054210815d05ca16b428d821b0f85276e3e783a9069a0d5400d802d10ee379406f89db158b37cc21b842101e6167c5628870950311f45404ac588fa2a04561c57d1be92a0623b88a693b7167c3e288709143108444ac0f31be921fe2af87b090ef1f3c1d4834d06aa037c242859f10e120b623c847f105a374c45048718da22c6420e8421086e03cc69f8c26902b02b440a486f834a2e021dcc3a9005a2d74057821b005602b404f83b90b562bf242bc4850fa9206e36887b196321a9c14d87b109d51f3e40d8dfb01be214424280df07fa11b40a58579183221246bd8399054e1b0623e86c10f9d21461f78d7e90930c1470446c1998a1b02422c07b183d1ede42b847f0f6d207661386d10aa636da40dc0df07fa11b40a58e1f1af620746fd881b0de520fe03d8d84903b037c1fe846d0296387c6bd881d07fa206c24283fd0f89208e65d8c7c8f8b11f43e28ac90db21aac31d8c7d0f620a7236dc6d10db610dc6d48ac910a11f56377807b0c1e19d43ea481d81be167c3688b190db61a9c40e8437158520761fe841d06b231f240dc815074a00b4010801b1b39205604f8ad48fab0eec0ac87b186b203cc21047af851e0c2c16b46f3890a11f43e945d78dde183c07a8dac896f0bc45628deb0dae12dc56586c6854f11f424287d4808b0ff40248045084109e621f886881bf037c1538883054e037c13c887308ee168436886db1c4621fa2e9c26d15cd158658c8e32892b2064239881a854f0a9c24a80df04f22d741d480af07a60f7c016802b00360d34214821b0ba60f4c1cc80ad05c2167c2eb8d7d029e0b74143856108ee33622ebc3d307be318c04f8429010e079c37985830732175a379c8231032206c2458a8915021b361d989da8baf167c2cb86d90de6158643b889510e110a628d8c30854f037c3d787b11092037c70788150512211426f859f04f2160c420839916ba0f7c23b85c905da20fc1fd86cd0ac2173434b85d70dae116415384290b291ec63d780df04f2383c5ae83df180217242bd82ed0f62167c40e8875104221ac26e84771bfd20761e984d509a220740cd8c4a8f63167c597881d199621bc438847d0f6128166dc826b14092cbe2cf887510f6208443584dd08e637fa502cb2f0b2d1ebe13c80df0f5e174e2e988748f5f09e406f83990f5e2254438847716fd22562be8c390d811ebe2e988768f370a3c16f468b87f621aa2e9c4771bf508de1368236826b15fc2c0889481bf373c06f849504f22d741e983df180217242b7856305da314434584d509a210dc3cd819b075200b45ae80af04360e642e985ab05ba04dc64088ad08ea04d23cdc85f06b6216a345c0df1b9e09e45ae8c010ade158c2bd8c5119e20ea401680af04360e6434585ab05ba04dc3cd88b7113622b421c81348f3733c42cb86d90cd2155456e468b81be125413c8b5d1802158c628879a8d0322dc44d8abd115917ee1fc85d587ee222a24ac279060a2e7c2e4441785c20c142e48d8307be14c43d783aa826b0d6c58f40df84f2037c28d83a90056006c08183a9003600b40f383a9069a0d6c07b8a0481bf09e420b8dcf18860e9c2ea8d9707f211d413c83a7073233ac3ed879f09aa35f4268819b10be10dc07b84130d021a2c34786590bf6190c22c8325064204cc09a82990922125424982f305e2037c05d8b5e99d711d413c83a719d613426cbc5d5115a15f426884371a7703dc6fa45d5915e230423a85d4988709e46e78c4299e311d423d88a298870e642408cf11a76310c5bf88b6988733c42408c431b9534ee2408b7f115933c624088af118222e42d083f9088a380a675c4371b55337e353865697e304dc10382dc8b67147c2c285b2908f167c57147ff851234ea3e1cbef16391efe23a847b114d19c621d8892882f105c67886708f5f00b410d47ab915e211c2d081d48ce30e643d545d38f362d7220bc27902a20b8c24183a900562d7405780ad07a60f7c61883b919e2053c01684170ba636e4135859d10be377c57345d384f233c42418b7f082f120c45785a107f203e41ad8dcc82b701ec0ad43e7900e337c4054083818e020a1dcc14f17e20b6a13cc39904f219c41dc8e0f1b1e380467587ae877319c413c8da30a3616ac1cc84170f8622142e9859d0f7e1ffc03d86d30dde18a4339860f044e0ee410383e70ed604dc0ab819b09aa21e425d81e113b51f0e13c851b082e19c46cb8dc10f85365e2428dfa998b1aec3538c608ce309e428d8399198a363c6e786710fb638443eb46719b4219c44074d8f9b1e366c1ef8d969c1334ac28d85ab00ee17246c183df0a6236240584d8d840e3052662c2790a360e6420b8dcf198a1f742408d8c998b146c3d54671890619c23d5c7ab01f2120c66247ab81f2120c3d54e07891a16ca20bc4171b1d381624086d2903b208440e84dd1c25378e144858d0b9932ee65d829c9bab19645c14d319c6620d23fcc2891a6216623dec5990db21aac31d8c7d081e0a721dac59d0b4909e61da8e0f0ff209e46ea87bf0f5f1ef43d784df1bc537561da82791c1e3754700c87f103e37de26d8de3997a)))) (q (q (ReplayFast.packedGroup 6 0x2d8261cc4870b8d2fbe1728bee96c31f1c09f8143187105b60b48b6102d930e66318b0b0b2220425f7c7c7027e2fba618c5a10b3e228a5f7c30f1c1e33e429784aa8fab167c3ea49d593ce190c4ea8296973f0fe464e4b8188f611d4452431f84da0c7a404c0a110112dfe1fb8c98963f11d458f4b7d95860b5a5bdc47310e9009603980250f852dde51c89a9024a296a58ecc69023a02ac58e4b2f822e0ad2596c3dd09612ca616c82db00ea2b0a588c07300ea0b6a57bc44111152b9e2af828910912b4e0a187c290df0b943e3814305ca1f1c437813f022d2b0e1498295005d22ce16d82d900ea15bc4594a899c32216a502c305067527a62d0859f11592126418882b109220e24f3c6e3187927562ac8553184d22ce1828b1d05b6227613085c490e316042c1882690df0a3c18785910f8b1f1415f486185ae2c442bb485b860a171a42bc6e90d1e2b4a429c34d07492136594829890931224572484589be147c6338c88907f06cc19e481d826e0b62408c2ff051e339a404c0ab03322c723fec0f319811f7614485b51a5e1bea366c2e50d99089617286270cae0c7c19282ed03360b5c0b7820700f208923ebc55d19ad1f562ce85a1115d1f4636886d3163218a414d822700f232da3e7c0f3033605a23e5c1370f8f0a3c18782d88f570a3c18782d68d9b0b6416b813f02862c2c673468188f611cc439459b81ea0a722a6c48d16790e9e2be858310750d5e2a6881c86a72ddc153cadd0db2157469741d38aa618ca09ac07701be15e40e98de5074e074c1538135116e11f41cc88ad0b421a0209ac1d316ba0f7c1e9813508520ea400d802d054e166c23e835706a630042bd81e50586165c4968b7a86af0a9c0e9847d06ae2dfc4574357854e074c23e83a906ae0d5406f85790b421b345be857b0b0615dc147883a8d9b11f42be85a116f9166e45185a108ee2df42bd857d180222e21dccdc70b3504d60e983a9003600b415381e7026a22dc23e83b91c1e22b441c84178b422f5a1dccb5d075222dc04f801b010e0f4c23e88ad11821684276848b0d9a2a2209ac2a703a60ea40168b5d015e086c01580ad01be01dc1cc83b905c2105c63186db08fa1eac0a78b1d05da04d445788a90afa2db209ac5a10dd21a3c55e889d026a122c37347ab88fa0ea40168b5d015e086c631834d06aa006c6f28df3084210dc07987ab0b3a207236dc8a3106616ae2d0847717ad0ee615381d3075200b45ae80af04360d341aa802b07be02b406f87c7029e1f2c36d83b9180217242b7857b05da0b742d58a05083a214c21b85a1184d1f2e3e383a9069a0d5445187d10b42121443847c787520d341aa801b005a37946f98421086e03cc3e3847d10e215362a68df48f8f228c2d0847710391b6e23f84730f951a06374868f0d01074e06f885103a51b0607a8df48baf16741dbc47d17ad074e06f82a703a60ff4236814b0af23064424851b026e35ec1cc8809076e23043ed880f0de616743ea43b787fa11b40a58579183221246bd83b70fba16742be847d0da22c6461384371b021c4a1dbc3fd08da052c2bc8c191092146c09b839908fe1b0421b8713083a03cc1ac85d70b3a1bbc307867502aa12f41db46c18af2306428d83fd073236ac2ebc81100f6175c079842106b20eec67086730aaa1b4a2ebc7b502b1074e06f8d7b054e15e40e98e0f18a20ff423681370bae1f6c42f88b7101e1bcc45e8839108a136c14487b10c15175e2eb86c11c2a1f5a360c3fd08da04dc3e780f30e26367c210843707be30041ac85c90af62cb442d45d79c2a22ca0e9c2a701be35ec1fe846d026e1b6c28d81d311821f6c42f88b70de616742eb423d81ea2b120e9c2e307fa11b470f8d7b0af21ff43608437087e1c4c20e8047069a0e9404f8af71b16084411e823b03a609ac3e3884d0af621ba360c7fd0d821f742ce857d15f91b063fe847f0d8236ac43046c1826e03d436047fd87fa22e43e8859d090a21c41ac876111651b6e06f82a71af60ff423681370732202436d88c10fb6217c40786f30b3a20fa36dc39901be0a9c1fe8d7b08da04dc40486db086e10fc38980f30f8e1f3e23f87b5158a056403d87fc8f6b182c3088b190b4a156414c46db8732037c15383fd1af611b409b88090f9e0d3466d83a5013e0f4c0e086db0fba1ed42be8ae68db70ff4236813708fe215c3fe886100f6167436d89e713d212ec4ea485788fe36ac61f884510211f3e210841d01e61f3c2ce8ac30afa11fc57386da901322e43e888090b3a215a573cae70fba167457ec47d184d2b9e2cc86d90c1211fc61388450b3a2042562c47f1b592b0e56187da8f9f218446087dd0d83069423f8c3f02a918f607a819f0c790a9e06f857900ee1f3c6f282a7074f0e9c26a8b5d075202bc056802d0056006c1aa834d0d82367421082e502ba16b428d821b0f862c745f7856f18010a9e3e782a715892b567198830958b37ec4edc47708fa2292450c8151bf521de1fd8896905b12442458890902b205445284790fa52056239847f0f991f1658582d68f870b7416c825f04350a9e3e78de501be1f0c5ae83a907a60f7c016802b00360d5421486c1082e0a9a360cd7d1b390a9e1d4802d069a0d5400d8de5158a2d741d4802b015a0e640a787071bf60a9c26e882d0d811f0e3e78de501be21dc5ae83a9015e) (q (ReplayFast.packedGroup 6 0x15f41a94633887e1114432455b99021f3c6fa40df828e15f4373848701bd103e1f38813081e089443787d5111a10fc2c08a81184d125666986d6881f089431986c50b5e0894363859d0ab611ec24a843f081d1b1e172814718ba202406f46c587ce0894319c81308fa156a2b0c3590c6631f22adc9d5087e222456c88248aa31b4425bc6a716320a7414b80f30aba33a42104225844a11cc2d0822315a6154425b8b6118c61c1c5858137027e20442b6856109161bbc34b86c50ab616ce2af881a8ac311cc2d08ccd113d154e1448d8a8aa3089423985a104460b9436886e90d1e15842458551040e154c09b86c507ea156c43f45538b4219a437d82e505b20bb46f88b2b100a154c3e84561844a12dc23985a10ac204dc23985a108a21ba43478b8517de227a2b0c2e50f8e0b6443182ed0b4a196459944b7844a158409b84b68ac311cc2d084510da2158442344b7844a0b9416e820708e6168422886d1163212dc71987fa896f0b9457387d0844b0894111881313d222b444584dd096e1234363883118c6081c455851f169a16ca363c4dd1a7e276c36844b78446204c45684dd11161df440389e905ca00944588b05060a2d8409f8c6905ae20c41038b0b19760a2469f821b0ed61aec0e881b309fa02c428e81110b92288c1f08a2909e222aa112c225028e12da112c22504460b9416c86c705da222c246858713b61b9a11bc1a902222872112c7c5107a088c11b814713d2201c45688550fde20c444584dd04da34fc112423784460b9416c86c705da201c42a87ef046e20c23e2c7c5107b088c43788b11027051c36347c5859607843e2815d028e293c0d488548f8b088c07982e505b20bb4363885518ca20c2363c2e505b215e41fe8d7b165a16fc0ee46b5887e306a356c5810b062092342c117109e2dd417687c4896f201c42a89e90fde276c65b449588e6125425b884087cf088c1db83e708f621a21f3c88508fa37ea111cbf10902088c45b8e2517e1088e5f883b71886088c35a8813101e13743428575051e1fec596880707f21ab4349839b07cd1a16409847b18860b9441e880707f2122c3638137173e1a1434946ad8512162435646c78e0e0b643fd82ed0512162464d86c6907b204c23d8c4305ca051c38387fb165a20141fa848d15791ad65f883b70d6a0a1c23d8c4319b11dae10382d3067a09ac5fe82968d6b088c5f8847b076e310c17286b50ed630ec456848b0cd21ba437d868f173e04dc38382d910720bb4363476b88f6310c45886d10d0b1a1461f46b588f6310c17281470e0e0b6416e82ed040e20f435a876b10711ad6172814705ba081c16c82ed08f619a43e885010df6154c1cc86b5165520f6697883c84470edc6218bf108f61ba434785a50c8619a437d822305ca331c46088ad1c66122c5cf8839026e2b02111c3b717e211ec62182e5028e339c16c822305da204c33486fb0b6e2012673c3b70aea2cb2111c3b718862fc423d85a50c5a051c17282dd040e331c42f82230fe9331e5f88c3b88f638923b5c1470b120a2417287d10dce081c243876a969b2d3427e4bf190f611f46fd888293cf14bc5f8440d853a10344ea48278d5e353240bcdef19ad1ffe2c187fe8f7b0a5c32189e6881f205c6c28864881720d45708d30876f0edc1728cc7081e339c3de859f0816209a3dec88f106610ec6fc440b90e210263de84090816208a413c6d118762c647198826881f0b9445b8891081e20d4673c7c7028e2fba207c3f709ba167c144858f081e355a663c87910f6219c424c4dd0b022b721dbc3b708f62124434c44513a921261db886917de11ec4f486d116322b541fc8e33109121a61db847b05ca051c3e388691072226c144843907ee0a5c320835b198d21a61db847b0b3e1b443538d67076f0edc6738bef10d211cc24a88650b0610fc3fc4ce785ca051c3e3847d10d3275421f8869102e2b662cf8bd6876f0b9443588830b3e2b643e383b710412b6609b814719ce21d22cac59515b232d2423c8391056211c4184ba59956105214dcba505352fc62988b17107e02c2207c4dd0b3e0fdc2e686a90c7231f4207829a8f7f1efc43e4b758b0e0fec2488b751655229e2cf88a711262a041fd86e907361a3c5f84ad385ca00a45694bf188be2fc42804d8b8b1e2e947194ae18b1e0a245d24abd8cd21bec2c486c715c20bb455e4d8588e62f5a69fc28919e20fd43d84d2f85121f42678c2890b1e1ab2675c2e5028e2cb42ba83fd191332243e1422384da088a55ec28705b11a4623984410d222af22a8c48b08e60b5c16e82ed026e1b9c2a886c499d30d642754ce788e6333224ac47b0929335e26e84fc98cb0a2463241dd83ba1f0a06fc0df08dd2cb60a382e50ece11c44048b2c994b1b4c26e8ca498cb2ccc6328298908f211c5c24ccb87ba12aa662cce909f532f63588c7c963f32f414b468787360d6c6a78b1f0d0e04dc35e8d8d05b92dfe1ad8b7e991300640148c88998705a40b5803f0205306e2c08c1a997702bc1308cc2996f06a46ea85a4995f0f745ae4c9d8d1e116a637c1a918dd32661d2801b1913040c0b64c6785560b5a62ec2dd18ba0b62625c09f096122ce18288b2988716742cf88c08dbf0f741d246b5890e364227ac6df0d6a13d261fc0f7195d30f645d882d15c92b0614782d905da2b045954b6185ca) (ReplayFast.packedGroup 6 0x29b4530453d81da15da29dc57d0e4e0bb456644fd813a027c29b40fb8f1e1e0c244877281cf100401780fb083d039607280e70aed12460e4861e87ff1fc40f788b487cf01fc0b543a785962cba1a9c57f11310c4e17585ac852701fc11d422586022fb20f3c51915f5009601280df044a15e417285ad074e06dc18984d707e62fdc0a3853a804b175c01240fd88ee1b42012c22509fa00942ba8293051e107c07e81e7058a29da0eec14708e10096012822501be0d4c56982e509fa14ec0cd81af03ba13741ff8491083e108c356856d06b204dc36684eb05da1acc32c832107cd124606f81af05ca058c0ae8b0705b21f0c4ec830b003e00b427d83a9150e0ebc54243ff81be0d4c29d8ad3035e045c24882c5083e108c53b83ff00920ea40f3885103a212cc1f286c48a77037c26984d70ed60fb4259435381be0b941fe81470f8600b41a9449185ca06bc0ae8c5c88332d0c1cb43878b0a225a1a9cd7b18b611c2189c44d01bd0a5604e809b0631077662188ad118218cc44d4025844a15e406f82e50b5a13f40ee80250aea15bc149841f0d16171410d853b0a7a0b6a012c0df0af20b942d681dd004a2b4c16c8681163a0a542b6841f083a057416284d7070e2dda14ac2e505ae009406f868b0b8e171410d84a10a76007c24841dd8af2037c17285ad061e0c4c0ee85750ade0a5416885950a8e04742508b9b16ba1b120eec0df0af20d4c20f868706260c4406f82e50f86077400f85bf09f613421a9c68501be0c3c1898ad3023a0d4c17285790b5a15b41ff84190a8e0ea45cd86ad05a61b161628a3915722ad455284f91072044444d46ad85ca1f0c00c816c8d0b037c1878423058a1a14343c15d16dd1a161728b0714ed151e268853b0b8514f60ae84d689fb037c226822489f70fb41f98c7a881b137427d41098b0e04221f3c85510c611dc34243a781be06dc17283a70ad215bc29e85ac874f037c65881b705ca0c141f382d7067a158c13d83a7003e086a1f3c0df196206dc1728697060a0b5c19e827b0a8e086c6be801f164108961f38225081312044ea43e787ce0a3c11284090d0e1032204c47713a90f9e112840907ce13f43ce86ad090236aa356c6e713a913f6442879d09fa36aa2a8c48709a910366fc8818881308941a986810d8a10242a8847513a910263408353081211d42cf840c8813275435684088d8b1a0411283e71bf2207a340c591061e1b321f3c22509ba0f9a2ebcdd90aba0f9a27ec47710e5089627e82248a7b0c1419e853d0b8913f614785750bae310c34384fc8baf037c2ca89e909fb1b1427e88ad10720d6c2eb44fd89ba1a041ad84fc8d03222c1fb86808d8b27a44358883104221d41fd86c48d0f0a542ba80df05ca051c3b38471093632622ebce331956353a2cac49d0ecd13f665e8d4e844b165462182e5044a1e7436384fd0816310c34385d6844b310c172886b110e1e74363822510e91e7617281471911156e09b855a8d273664349476b85ca04fc40446f7993a1ba2373c8af08ea221236dc6fb0b6916561a985950d8f11dc24088748d8b13742a9469785ca0c4c09f82d88d170c4429885c48d0320c45708ad48ce312842e445958b2a102c2d082e50bae13743688687081616844358cf10ab61f2c41045d79c06220a2cac35313d221d427ecb7f1115124662284d688170fe434543b78622227416b435381be12746c88d8f1841089624883528447137c27e40df81be0a1c1478223044a22dc41982970c861b8c5b943a785ca0c1445985c5027e279a111c0df052a0a4c2ba822504460e9c21b841f083a03f422587a10f3a0d7c01743a78446089406f828f074e0edc20584730aa337e4417440b81be0e9c14387bc876f0a3c1438575028e1d9c23883dd1b3e03cc66085810b0620a21d3c223044a037c2ba83a7188633ac1db43a7844a037c1118575074e27a41dbc8ad08e615421d3c22301be0a3c149857505ca051c3b38471116612946cf80fd08fa0b140f3892d0aa1088e11280df051e0edc11183a7088a207c2eb8884874f037c1478223044a0edc1d3840b0ce21f545eb883b0b2a20ba338cce701bd102e23d87f9103d089606f82871bb5037e06f840b044a204c4518c3105ca223c36d886f117218ce248847706a5156e2cf847710ad074e0e984e88817102c6d382251026037c17288a70816137406f886f0ab5102e06f82251026229426e859f11220fec205886f18790d4e1fd86ef1be21a5c176881d08b5089606f822504460edc1a988b88ab721c456e422589ba088c6d88225076e037c3df8dfa844b089411180df028e1c1c4388c7e844b037c1db8223044a369c2cf887d0f7e10363688b190d4e1032112c3b709ba088c06f82e5028e0b6416e82ed040e08946d8867110f90896112857d0d89089642c88930b02156a084c68d15960fec24884331656042469240df844a112c06f459588e636aa06fc0df044a11cc4ea440f8afa1bda1f3c82709d1037e11280df10260f9c2be840f18fe2222207c6c71152136c56d8b3a87cf0894225822501be204c1f388af109222321f3c225081e037c4098b610d5a16543fc882e81bf08941f380df0c661b9c3408daa8dcf18cc363c57d0b29037e11283e705ca051c16c82ed08fa037a362c5990db21b5c35c8acb182a2ce41cc848708dd103e207822506a7))) (q (ReplayFast.packedGroup 6 0xcc0308747046e069c2c881c4877315bc2b681470ece0b9461241c58e761e14052809900ae07120d3c03300c2069c05480a509621d1c3c28099038606a41658a5c846f01843b641a780c2069c3b641c583860b1411b41a780c21e14416859100661e542b682c30e761e14244877d090e016c0d387670e2a071452c41a780b2015c2188d371455018601981a70e8200cc0d380610f0a15ec246874b0b221cb4162823d85121ff469641a780c2069c11e857b0f0a166437186590066029404c805900ae01540d48b3303860c94162899914ae2874102871a847b164407d41a7834e06a43c241a7834e01820d5c7670e1d069e2bd87850b321b8c32c83210ada121c36c860908da04dc23580a900420e940d5823d034d06ae2b684870ecd069e1768487178a1c64246870e833b1b8c32c86e10d4a06ac26280c30649018601980610b5e026405281c30152015c02a84b1034e0b140ce41a780c202940198059003a103c17683a680c300cc04c80a503861e14054805700aa01842c8874b096206a4510899d02420ee2030c0610066026405281c30f0a02a416281a70e9612c4219c1a914b9069e0198099014a070c162856f003a004c68f80ff034e16fc17cc14705530b9416c40618066026405281c30f0a15ec05484ab00c2164416281a780ae01540ceca3b1a3226aa030c74b0f0616640d48473161100ce3c2806100660be4154819d0ee61e0c1fd8ac90d6a1b5c09b868d161e1c1c39f419d8a060aa417c80330f0a018418d857b009610cc382875f08e616642078b450dc2094c35284c1097e06740d383c5012a192c2c9829f05ed10ce56486e10d4a2cf42078b4504a60c6c2bd85630b260a7c21987770e22147c1748b310ef510ce56486e10d4a2cf436b868d07f61ad4219810b1715140e030843588961e12154c78500c2112c05480a505f212c4019878500c215b421a877315921b843528b3d0551131e02c805715460a8c521448f8a160e9221ac0a9014a0be4258856d08d600cc03085630ade008429d82e105ae0e942828c18885b290c4d7812114350be603082f90af616442cc86d90d5637e4630873486af11f4334859f0a2e1ce217cc785087e0d5c3b241f198a2037a019c78500c200cc17c81f086cf03e465c43578af62db217cc44b0b22121c2bd82f906ce10b4088870b0e420d5a216c7310e1e0a241ab43678ade029400e814f16090be62c8848705d20be41b3873109121cca1b3c4870af6166436c82e905f21ae42b181110ebe0c146c18c190b92081c281851d15be1da217cc5630ada354423541f183e203ec24380610af615b43b382f886af112c40c42f98e1e1e1422586c083e301843c2843f091a03ec243856d0ece1c6423f80f506ad00ce243878500c215b401980fb03e21234099c43f1a921b842fc813301ea0aa2099c13303420aa63b3871883e300cc07d84870ada1d9c3c280a50132015c00e8013105e1c3a019c0610af61644019873105121c7c64f82a88067121c3c2848900660d9c3bb40338f0a12242478061087e16bc243831b0af6015c02a842d0b321b5c37086450d1a1a9421a863b05120aa465084ef03de07c43ff85a31192330417c80330c921774031812b017a131a31dc57b087e16442cc86d90c761ccc14b87218b2215b42ac87670e1611fc67b442d8f0a1224243842d06ce016c02b8059145a164439981ef0e410d9e2b1856d06cd209e2788b44892b103c15184951a911d4602b82a31475122e3c2882d01520294258876d0ea21d5c00e80130206113c07b8a1a81f71e1407d848d09161d7a1b3c46b1a563062030c0a9014a016402b876d06ce0184515882709621644088873a80c30d9c39180570026007c03081ed83ca289a030c76d0e121e1405480a500b6015402581110216043c39d8d0b0f2a12c441681eb03da26ac0308ab086cf1c8c3b687090f0a02a4052805b00aa012c009801f10661e540f2836703de07ac0f6873b0b2212c4416810b021e2a0c03089a086cf02a4052805b00b2298c2188a6709621644163406186ca0d9c0308d2690670b1c3c280a9014a016c02c805700aa16443ca84b1105a28bc4ca8a4109e208145228541146120be07f81bd034203d44f5482d8f4612343b648298e62123439f482780b6016454b8431153d1e261c484208f0b1e2470a8784904b0b8c61a47518ea21d5c21c878885fb05f417e44538b42114a13ec177181509de13e82770161207e182833d04fa22ca40ec0d516d5206e2e28261076e0b6c077814e903303d466047378a5e1cda409c52f0161202612d8c848ff3127426a47d585c228123e8c1a508fe13023e7ca0f1352048451c47cb80e601dc23847c58256047c4c743878afa0e1a3dfc2e9036e05ba1fcc3f908291ef60b7816b01c631c21a9cd6506a51b3629686cd0a951e864fc89991a4226223cec07300ea0b723c7c48108fa21ea342c0770d091dae0cc82d88dcf12c423746ad815e1ab2366c25504b61442362c0ab16a51ab604f82848d171504288468791160e6c44d4685869a00ba328c68513f6262c09289f28c9f148c328864e8d0b1a144c9812b143d1a1608f812113351a0638382c686ab0d541d14633905a222c24688a4870f35941c3461f84c607f22ebc2670a6d175634a86290441161636f84708817102c2ea8874828305042364547933e) (q (ReplayFast.packedGroup 6 0xf0425e83e88d17113c4b145cb8af2113a119c3d10bc90126119827f0e42012411987190456172c13f871f07661cca024c2330e3208ac2e58579009208cc13f868b0e430b2c475468b84661c6411585cb04fe1a2c390872707621cce165895c8e4f0b2c4af47219c160b2c4b0468b8456159428d868a820b00fc082471b808615e438d471f8af2012602483608e370d341b0471984fe379a119c27f0466379a38ac3e306e11c4616188d28e1f0b2c46945cb805a006c2e544af8ae614246ae40a3895e028c058470b8e1610ec22287628e171d3c21f87528e0b11345b74703889a107a373c39b198a1162051c0a3014201dc03986e68dd70b843ce46e188fe38c236cc07700ea2f8236bc2f113491b2e03a80730d830b8416d465f8d96197c64546b588ce2bba355c0bd0176254a351c55d052d1a361d989608d0b051c383468380922ef40f2466995da24aa329c1b709a5194610a8c628c93136c5cc402783a208da00ac027002918ee2d385650a2225244a0896b12d225c427c84f1117917e607b87c08bd315e407c8880802b15e400a83608b7f159c05187cb0955078e10a821903c516de0c6818715110b5616a8ac710c10c4e2bc83128b470f94404459783261daa2bdc03103d1153e2bc85ac808f011c20e453b879e364a282c4830cd1140e6918131024a28e2263c20103fa0ac459f44c585d205aa25fc3dd19f512562bc8c18891b329c31f448b832e046a0cec19d0f8a261a21ac11f137d10ce54b82a3155100ee01d8102885f0f6c1a783708017002c00786ea885b0d3436f441387a2149a207c49d08d90a9e132820083a70a9c2a781d2854f0a9c2cb4271817609c4031440187ba0e8a1abc40108390aee6dc852b0a1d08f61738b96846f012434241ed848635b20f4c04d0bd107361e68be68397034402a8199176907161e3834706d106ae0c18bdc833b04ac09289ee80c314a428840338066012c030876d033a344c163419d8f0a112c05480a500ae01540d580f301ee1f3c696874d071210841fe819c8357344c69e8730834f2a741518aaa820f32ac083419d8956216a099c51b15f504261768c3881f702ec031406180c2044414f80570026007c16381ec80c3012c3c280a5013201840e180fb086e0424162873b1a3e160444a41099a26012a07dc4411a260b1439681a914b50186030848700961e14689873b08822b2436c86e10d061a946548b3d0e5e1c2c2bc80fa80c3012c019885b00961e1403081a91a261cb2030c061013202940e1810908620b2c4d34109813202940e1805705962872030c04b00661e14052809900ae11040308237135a290c0928a5f03860cb42e340618096113c6a085790f0a11046a486d90dc21a9459e8d130e16018407dc2e906ae16b2030c785014a0264162872d038610ca025c03300c204240d5804b014a016400e82cb10220b1a025c4370f0a352436b8acb015202942588057009607142278111147603ec1fe8132809710dc0258785015202942588059003a0674408873e833b352436b8acb00b6016402b848d0b6e2ac454f82ed104e0ad439a404b8f0a352436b858101520294258805b00b2015c02581a7039a20a4381873f0e5a25945a2840f14762ac454f819d04a60f3c17a842f104e072c0f441cd8b0208f20e2c059091a13142db41ab80c204243b9857d0b3a1e1421b8afc82131db4084811101520294258878500ae20b40e28a3a8213042403080a9014a12c4019878500b2015c02a882d09161cec0e682bb0356104c4ca8a2f14760cdc39182051461104e15d805900ae015409089ab065a0afc2ba878883570aec02c805703560cb468842bb80ae263415d89fd024a27d215dc121025628820e6c785014a026402b81c30e8e26340d489fd02422882084c785105a018400e8013020603fc07984370152029425880330f0a1e8c0d581c50e76029402c8057003a35ec408828f0efa1d1c15f810905da194a0e2c29f058d06ae02b81ab199e1cea0d5c7a300b2015c15a82bb05da0a1c42685b6834f016402b8d2880c3018405480a509621e1402d8057034e10d40e281cd034e10d439386d90d061e1403080a9014a12c404c805700aa10b407d87130e9a11ec32880f7037a104c0a883f5035510b602b8055085910d621a81cd8f0a0734220876c839b069c03080a9014a12c43b6878500b6015c0e2c48d135a290c0908a16834f01843b9878500ae0154220865103361e8c6a486d90dc21a0c3528ca90eba1c4c07d87550f05018600e8013034e1dcc68d806101fe1e8c3b980a9014a12c43c280571a921b846bd86a501f61e0c4d68a4308e6049426041a7803a004c08180a9014a12c40198785034e03ec0e2876d092a1cc425f81cc898b1d4454f41cd81e62ce40e686fa897f1254398844b098d125602c8057092a0bb468844958896103a0e2c1a701f602a405284b1038a02a405284b1135a1e1404c805900ae08dc2208aa31486049452f81c3066e3554553423780b6015c51d8ab708562ac20e2c01d00262f6c00e801301fe1e1421f8057148626b409285870f0a10fc02c8aa300ae290c02d8abb085e1254052809914be070c0ae831b149205ec06e81c50276180c207864d049e0bda0e2c43f0b0e11cc35141a78152029425883fd003a004c3b380fe806700cc21a80330eda018622087848067) (ReplayFast.packedGroup 6 0x68c07489b302fa1dac4dc80db00560f5431a821b138e125c57984510279086e015808f0c6a1c544e281a301d226cc035809302fa1dac4dc805101d603b4011801d017202c41ea85ef0cde078c325860105da036c01488e3068e124410d8537137616bc2dd82fd0aee04f415282a109b2114a248c0510172238c27b839d08a219b42bb8509092119b62dd84b28c6b023c0d180e913661dac4dc802b0046007405c80b107aa078c30080db139a08fc4d983a5092f014427b850b092312444dd43d587aa27341e684138e2a27121eac0b90e2a27141e089c907aa0f1c4e343d587e61b7c29484b083c7023c0d180e9136605f43b589b900a201ac0498095104e023c07489b302fa01ac049876b137201440d180950046007405c83bd0162078c4e68635139231cc5db80d1136a26f45e7898283c70f0c1e688471389068e00e8023017202cc05e80b107b22722047c0e9136605f4176876b137203ac04980db003a008c01480b9139e078c05980bd016227241ea83d707a627144e689c709e216c422a808f0d8619b420986cf09ee086c4dd408f817a27241eb89cd07a6271c22a808f0c021a6c09d849702a212d40d18af91369078e4e780e9136601ac049817d0ed626e402883cb16e21a745a781e3139a204427889c5085e0dec4e3837518ee2722408c5b105da1dac4dc80eb01d2024c01480b9082613dc10d89bb17f233ba0f1c3cb00562f8c4e2848b0ed626e4278805101d226cc035809302fa2dc45a782ed002e00a414f8cef137634240f189b687970f3c1e588108437341410d476b8ed6222a08dc0b90235222e0148202847f322c4e34093812608fc128c02903f909266828b0b05bd024e11f801d004600a405c89b9048609244de89bb1116024c140821a812726e412489bb049e2704169888b04a2273c05c809310832734417c5c1108210142594093937209244dd8251139e142c4e384f7049e270416989b3048626f405c8023047e222c41d8983003a1b744da882f1392024c06d845519161814337839d068e31e44e283730262272a445c9b904a2273c1ef89c707c627141a383e5139a007412489bb048626f412789c10126036c015801700462b0c16982cd1366115464586050cde0e7427b8d63136d20be12889cf01720f6441748898b7a14242bb47cb830605fc3e54857822e26c2424c42f10ae271a0bcc1791091215e1ba8c78907b13e44dd481384a210c427888568f8b0f141298b668f0706044d8817d0f891b5605c811681f7081407d41d784ce015405c80cf065620f44098318830f2d3c6774119911a26c205ec0bd0182075a05cc0b9138a04641c0898282331e0c44480b9817227240c389b1031e26cc0358171023226e40288189136a03040ca89c1049e065c42489cc830f061c4da8125130622544454187817227241e0811913721e140c3818d0316260c4d989cd138202f421886d4912b02e44e483c1023226e42158127136a1e140c3818b130626cc4e080bd0da902e605c8393130502e605c88938a7e273a43ec0bb10f921ce05f80bb03af26d43c289828233075c0558119137d075e439809b00322bac0eb898303b304944d841d7936a062c0c381d903ae0b7a447c785136a2236093888b872a272a442c0bf10fb15244de4873815607f205cc0b90f07272c63a8131031226d205cc0b910e626d205cc0ab024a26c44df80b9023226e205cc885024a26c41be89c5017205c402681951382094c0c789b300d62d9c330887d07121e0c1b5487d89e22222439c8850312061c0c6818b136226cc4e689c110fa26e443986d5086222261be89c4910b0f4444289cd032e31d208cc2af023122161e783c5138a21fe1bc89c890fb04944da804f10fa21ce05d80bd10e626f243ec18b1382094c0c689cd0b620f440c389b300d605c405580950c96080464a829f05fa26ea439c549139121c664a89ba90df04944da486995d6260a08cc20300520462432c53f1391218e4da8127139500360c0804f0546001c5b38b5f0c2e00340fc4007800e002468e486184c626e41a089b690b308fc12b8259137227040e482a310af07e42fa8cf48a7b03ac29e484f824a1e22426c4310f1121261e18ae8908f0dec4e44841833217042858471096520f603b89c707261ff44e4483b80aa033c058483382ee09142f2424b80da092c5b3482f848609244de8baf137520b61ec85c1099212c2414cc73104f0f0440cc3bf10232714404c42f138d1ffe07481168ffb0e3463c47cb93621f1668189b28f2b08fc12082431376324c4dc4789823a26c20e5c3cd039627323c2c0cd15d600f44db47838686270a3bec0bd00c51dee06183e88eef09841ef850b074a00b4628821a8ed70abc4df475f80da351a33ec9bb05a626ca33dc205136e260c1b6c341072627221a0c25109e20f3c061876913060e5457689cb136a1c6433d867d0cc21a741b5836d0a420d041a384270ebd1da60618251040a14ea0e5c3c70782271c4e4807703951d8e27b85208ebf13dc4e386df13991d560b8811a8ea713c41a183cf06dd17ae05887370bd630023a8ca5b133204a450e474f93a2087c512474191a20c7446a473998f2285239ac73514320ec44e4473587660eb44e347338e6629a41228a6a8e6709041258a6e8e430ecc4ae471f87c62efc01683708d1b1ccc34688ea8e33))))) (q (q (q (ReplayFast.packedGroup 6 0x2544dc82a3138226fc15289cd0862008c00e80b110e605ec049806b009e072c2f7869f0bce17f406d802b047e16bc24c845108aa271c28583aa847f13f4285823e854b008c00e80b10056005c67e8b9b064e2b0c41782dc839701444d88095137204e415189c1053e26f4047821b139e04dc10689c50056005c00e802301720ef41e683c7016227344e385c119fa142c09ecac31ab904e64de808f041a271402889b1003a008c05c813913820a941de83c1039604f405842a5937a04e44e088730436273c02889b102f601ac10689c50126036c00e802301722d7c218842b139a272c1f28af10b8220b45e3824d872a036209cc08f10e604e410689c500a226c400e802301720ef41e080b11392034409ecc7301d9023e439821b139e02544dc8051136205ec10689c50126036c01580b9015e099c13089c113760a8c04782b3027a0f341e38451139a271c1d585350965086e04a89b900a226c40bd820d138a024c27883cf06da09344de887304360dc44c182a3054a2702126c36d015e08344e28095137213c402889b102f6036c05c825504b226ec4e081c910b20a8c409842b049a0dc44e689cb0c2a02f42fe89c9180e04f21b6c20d138a02544dc84f100a226c406d801d004602e41b680b3017a02c44e483d707a6273432f89c686db08344e283cf012a26e42788051136205ec035804f01262dc42f78b4f0cce0dc41b689bd0cf63404007811106dd0db602889b1012a26e41b889bf0546270410689c5079e05ec049806b009e2dc434e836d09e202e42924371841a27141e78051136205ec049806b009e17bc3338b71169e02544dc84f103f10db610689c5079e02544dc84f100a226c40bd806b009e024c14f82fd06d72dc42f78b4f0cce07e60fc800f06d50bf610689c500a226c406d801d004602e405980bd016227241eb83d3139a198c4e340958052025413ec8731ab226f204ac27d0052094412e826304ae26ec4e089bd012a0aca13ec20d138a01444d8801d004602e41de83cf0782273c4e48265103a02c406880ec827308344e28051136201ac0bd80db01262d7c21589cb086227340278b710c9a179c2fe827d05ee04e44da831b02a22f2a159c20d138a01444d8806b02f6036c0498b5f0856272c21889cd009e2dc432685e70bfa2fcc5e9815104fa0c6c5e589b4854b096412f89bd137621cc102875e854301444d8801d004602e45f580d713822eac15189b884eb09d40314295840a03ec13ac00303e5083602889b1041a260c1be8c74841b1e141bf8862841317d4677411b816220ec06980ed90de260a075cb5f012b0a7c0ff408f8c06193431085ff0c2e0724151820903e609b45e94051805603ac4e78413011e03ac4e782651372014413089bb002e027412d89bd012a2d2c14f811a812b08144344051811e03ac4e782651372014407489b304c226ec0e4825b137a21cc04a80af00d6024c06d802b0c2a185c30d85fd16ce083409e83c709ee09d2075c08f01da26f4074825904aa03ac16f427588a20eac4e340ed81da26e44df82af023503b607682050cf6260c1c089c484370db44db40ed879603b20f1c37b138903b6439809501d226cc0358093011e02bc01580b906e227142788bf903ed025604780af013a03a44d9809300560074011808d02fe05cc0be89cd136a270457887850dba098c4e78983137a26e410283710a762712047c02b03c6023c1b889c4811f03b44e780950046007405c81e3016202cc04789c10ed626e407489b3012613c41e7821b136a05cc14a421b81661e1429d898281db025405c808f13821dac4dc80e901da03ac04988e304360a9427b82750aee142425789bb053e07245a586150c36083213ac21b03c6238c05c80e901d603b404789c1054a0bf44e380950046007405880b31366024c06d82b305420c6418d8b17137a09d431885fd1916210217ec5070a160a842bb42a58436078c04785d713810a5603581f7053e2d6a10dc023003a02e40f180b10166023c4e0876b1372014407489b300d603b4075809301b600ac47185bd0b8215dc4e6817f05fa271c1e4821a812b008c00e81e3011e27043b589b9012a27141c0837d1306272c10289bd0dba04c44da40958046007405c81e3016202cc04789c10ed626e402880e9136601ac04980db00560a944e784f10cf60f3c4de883b0dba035c4c189b5139205cc4df809516e2173c156832b0c021a744e38295027a16bc228852709ee0eaa152c76b1372078c04789c111c60a944dd83d50a6e150429f850b137a27244e382050ffa260a1eac0eb01da00ac01485bd11121392152c02b01d203ac07681e30046007405c80b111c61dac4dc83d50166023c4e08051136601ac04980db040e0a842bb82a50b8227340bf80950c02322c4e382fd8a0e0e92152c0b91aba0ab44df42a18b7a0acc6ae421b812a180464541e383c602f44e4821b10fa260a10dc0bd13921e1444289b483c7023c4e081e3137e0ab43aa41e3877a1dac4dc805101d226cc0358093012a2dc4300869d03c6273c10d83db07ba271427887630269086e07489b300d6024c1de876b1372014404a860103c6273c5b3866101b6271c64589cd07c22714278834706d5078e06d82a0811f03a44d980db011e078c300821b05430f941ef823f1399086e011801d017202c40f18601011e) (ReplayFast.packedGroup 6 0x260c4db89bf06f60e3c00689c4822726dc0e78c6a81df32444db40eb937a26dc2a288e30b5a08c40f040bd909e26d204acb3f03f9024e3c289b500160462047cb911399017e4e289b9136e090c02980bd077a001c05c8341139e0f7c1f289c7139a01bc1a387cb16e217945b38b4f0bb619841b4884d084e0a7c02f89ca811b02f4131825d04ca27044dd89cf030201b43e24051937e0abc0ec40118486001c05c85dd0c2e0a5463a829f023900361238873001a26e433d853a801b35bc1578c7480171b54003c02b041a271404789b3000e0ef41e683c701de2732003c007001a26d2003c113011a002c4e78139000e273404a801101d626e410689c500a226c40278093003a008c3c285a3130626f45ef811b0cca199c5a785df021a0a5208dc20d138a002c4e78007139a00441f2808f136600ac0e280ef81de271a089c00b139e03ac4dc8007139a0074011800d136a1e142d18983040a26f2006c051136204944468982801701444d88017001626f400689b5024a2c0c4c1400d811a001c4e6801d001626f40088051136203ac4dc8095012608344e284f1001a27040118c85065e0f743568c87138e19944db869d045620f4290400b841a271407589b909e2001c4e6808d012a004402889b101260074011867b001605d44da8785181a260c3b489c8811b004407589b9041a271402889b10126046c0468143139e13c400689c104b2097c4de89bb0cf621842e889c90c3a199c6468753138e12b44e1408d815e004407589b9000e273410689c500a226c406d808d017a21cc4e489bd0542096c12a8113139e26ec2fb84f1030d050e00880eb137201444d8809301b6099c13089c1137606041518ba08237004407589b9000e273404789b300a226c404980db08ce271c037811b0286273c13389c103022e8a0a1c11b011e26cc00389cd08ce271c228801101d626e410689c500a226c404984f1001a2ec44e084f904be26ea08dc0af0022001c4e680511362036c04680bd10e627244de82a104b6095408989cf137617c433581aa802303ac4dc8007139a08344e28051136202e421589cb002202f44398095139226f405784c90542096c12a84ab139e26ec2788cef1a6a06aa008c20d138a01444d8842b139603ac4dc8007139a023c4d9801d004600440ba8181136a27043c284cb0346260c4e7811b181a27243b489bd190a0cbc67f411b899602740578bc715de0c240a281c0802301444d881110022270410689c500a226c421589cb000e273400e80230172050c4e7882d03462bc42a0824c802308344e28051136210ac4e580eb1372013c04982a30286273c09c8b670bce177430b81cb06ca004402fc2750235004607589b900a226c402780db03d6004402f811a839701444d88093009e2d9c30b866101d626e410681f91389050e07589b9041a271402889b1009e024c278836b041a27140758d95137103ae00389cd04a209744dd8265139e01b40498257137a21cc02889b1009e098c4e081810bde19bc0d58b710c9a02bc06d80290172050c4da831d01d6060425985af02220bea0d5c08f136608344e2845108ce1b3c4e3414384a209744dd806d0126095c4de887300a226c40278263138206042f7866f04ca273c0578007139a023c4d9820d138a06ac21589cb0996050c57789c708a21b3a0d5c25104ae26f443980511362098c4e0818104ba26ec036809301b600a407541a387ca17045e3414387ba1ad2078c3dd01df119c1d14095803a008c05c80b3017a02c41eb89c8800f001c4dc809504c6094204ac007137200a413e89c101e208344e280db00a226c404a81ab0be6001c4dc81830862023c4d980ef009e024c0148b5f049626ec12e81390406273c15c85910b621dd2078c20d138a036c02889b1012a06ac2f980071372060c02780f1049621c2078c08f136603c44718873137a095c2634095800e26e414f802903fd001e02889b1000e0a8c0e589c0800f02544de820d138a050c4e784f1034601444d881830862024c06d82fd000e2d7a0e5c095137a0a7c4df832b0591068e10689c500a226c406d825504b226ec4e082a3041206aa0a1c095137a01444d88183041a2714218808f1366024c06d80b904b6068c09c8b5f03960a8c4da89c1065e034c0a181ba8273023c4d9802b0271072e04a89bd04b6068c02889b1030608344e284310126036c5af8125086a0a7c151898303ae270204ac051136202544478982827b13c433d800a812b21cc02889b1030608344e28431011e26cc049802b040a002c27889cf012a04e6036806f1376271c1ef850b029a0eaa04ac0511362024c0c189bf041a271421880db16be049414f82a3136a0b044e0400b9822002c1b7408f812a023a08dc3951305025610d89cf00a226c400e80230172096c0d1811b0436273c02889b102f601ac10689c5009e024c1de83df07ca17bc4e389cd0cce0252047c21b139e01444d8817b00d608344e2804f012626f443981cb0bde199c04783df07ca271c4e68095868e10c41b4408f937a21cc02889b102f6024c035804f039617bc34f8095137204e44df82a313820a7c047821b139e04dc0158017003a008c05c82a5139a08fc09e820d138a01444d8843102f600ac2d7849908a211541d189c6847f08344e28051136202e409b821b139e26f40478139053e)) (q (ReplayFast.packedGroup 6 0x1b8c3978659185a0ad21bfc05706fe28cc2158aaa86df0dbc539437f80b6016402b8433147d0dce02c80550a8d0dae3a182cb00b601641b58d0d06e329cc530836f89e229ea1b6c3ef0a950dae3a38057059601641b582ed056a1cb428e857f0e3a07bc71184db09e90dae28e836b0e5a344c3a386c90e950dae165871d03de3434687436583660f9a1b1c51913be308a1a9c5810b061cc21a5c30f185d0d0662a840c867f118c1ee8354865f1134211432b80a60f3c5b2402f880a100c0174327887611143f5431d878a0fa2189c4d7031a134217ecb6f07de1062020c04103c90bee1f9854a859f0b8c10a8ad085830f7c247407580ea361a15dc06b0df10ae617082d6856f04d423442b389021eca158c06d04822d9a14cc557053106a629485c282131a8432a81a91666042426042a587be0e8a0ebc48301f21ed40eb42a381ea17e2150c13718390a5631988b0841b0614106428581821c6213ec5871c0d09d6174883e84c70634266425d8a2e0aea12dc4831881096623f8c1e84af0f045f340a1814216fa0e6c4270399018628b806084a316bc1c3424d8b3a375a125c311103508fe2418c588463112c57b422b9a8a34e2111c5170d99086e2be835282bf031c0af40b988ce02e2106c253172906460c88c6c841315b46b541f9830a16c42f641f784c608020fac51b062507ce2ba856d10b6119458241eb85c2207a0f4cc6119be2e0a0f1c2e9067e024a087c2b705723774124410b821e042c5aa41d9862a33e2022c04517a90246173809083af03e4241815483970fbc22741c994ae28ac09289a2838b098c10141c18da6169435786430d4613a20d5c51f0445068e1fe84b6830f2c5c001417b833217040bd83e5028e12ca0bdc2e502d505d60638088828b120c6d741438a5235d209ec3d3074504e62aa84e68247115c2eb82d680230b9c008411d81c6053a08dc63311750466246829c822729344cb8205149504362968be481f7067c5ec40ef8056006c07f40bd99ca02f4224844b10cd03b603b83dd190503ae2448690817b33944488ce5088e21aa05cc193199502be3e780af13e204bc4c840af8252048c4c4409385d21e42048c27f0671023e68182b8811b140c3a8405f80f61214421405184422f4414b402787ee0d6c24084108023146c2a7400d833212c2005cb8116f621ea004c5730ad60ada003c3c3030a1792002cb0d0509000e174833c8003002c4d88093130621bc000801101a61e544de400180220004414800b1362024c0764001800626e4000800b1362024c4c18125137e26d415582c0800726dc004800b1362004404c80931306001c09289b518e600342ed80ef1386000c30e86170cce0014036806f1376009c4e340058126260c008800b136204944da8c7301de270c63a80b3009a2d9c0578373138a00143be40038012004400589b10126260c09289b518e600342ed8003000226fc1968d5303e5000e049898300061df2006c0010126260c00589b100120044059804d16ae00342f2808d02f62d2c33e4009801626c4008809313060814004400d80da01ac33e4001801626c4008809313060004004c9bd01a621ba000c0110166024c4c1804d001626c44e0818100122d9c30b85e50bb600044dc82a3052900060008011013a35e44db40098002270400589b10022027404c800700da01bc00489bb138e26dc0e882371386014400685db16ae017c6bc89b880bf0a8c0f94051802202740498983040a080c4dc400d8022024c4c18007017203bc63980bc8003000400689b880030a7c00589b11382060400880b30126260c63a8125136a31cc06989bd040a01444e18373138a023c000800916a203ea028c03501de07a42ed800916ae07ca008c051138a004402f83e10f96273202fc01100a2271402d800d137203ac04989830172002c4d88181030605d44e089cd136a31b44dd808d18ea1b942658bb28023017c02889c501d600344dc82430126260c10288730022270c01a81e900de2022008c05f01d600344dc82430126260c439804d00222d9c02889c500de271c1ed834a8023024c4c180eb001a26e410280911392177407789c300a227141b9801081df00d43be409180a2078a02fc0931306002c63a8051138a21fc40c8051800e02e4028809100bd023614f8007017204343c4405180a22724049898301d621cc00689b90486081404681f4815f001c05c810f10ad017e08b805e811b13c4449405f936203ac00689b90486024c4c1820510e6017c4e784f1079e04f4194811103ed017e432805186c603ac00689b90486024c4c1820510e602e43b4805f0782273c02889bb00ea0984058805713620234380808f809a2d9c0f48bdf0c2e000c08881f2811b060405789c080a300344dc8093130603ac1028769139e0d8c02f800700a22704133808d015e26c45fd8073136605fc04740af91c605ec4d98539059d023600689b9039201b41e08093130603ac121820510e6013400380b916ce2f7c30b81f30222215a028c00d1372072403683c10126260c0758243040a21cc026800701721e0c5b3861703e60a8c42b400d801a272442489c50226270c0498983137e03bc13289cf04c626dc00689c9078a02bc026836306860e5c6b78051055e0ac44da89b1011a19841b48431139a17145e3400d81de09944e780eb0126) (q (ReplayFast.packedGroup 6 0x378443c4453913622dc21c888283ff10e441041db83fe2afc0ed8060864f0c9c3f887ed08721fa2225c7d30f8210e43e4444986b621ea222c7db08fe22da221c7ad08fe202a21fc4850fb10f7e1ef85c284cb200403d87c0838b080c0e28264887715ac0304435894e0502210c42105b110ce0868510880716742d088b08743051c20183a108e110ae2fd8778852b1c2c3ad878d08721dc208dc63302360a54244889e884b01ec11444238e6a1ce4509440d881a1f8a210cd030569106654e81291455104e0dc828088230c241904341868232d2206c1110fd90bf621183ef10a20bf41898b4086c70ff41b1834d08e1099613285c485431f441508ac486c70ff42c28d5e854f0d64079842284e335cc153854a82930814138402380460522186c30d06c5007e668801e86cb0b9c1b2431d81860c72131c0d504c5042e027810a864711fc191424b8156092a204c59f194902fe05f8832880f11dc3734349869211143dc4169834e05a2177c43709ae02f213cc0f3189d09c612182708457111413c414985c600ac00b82ef0456083c0a480b0880304d423743f3858e0ce20fcc3d103f10fb614480f907cf0d6c14c43d58ab60b721e7cbbb09a9024e16380928003040400043ab836e037a1afc71517c6170a13bc27703720b9c19e4315862a14c467c427d88fa176413e4327864e0eaa1a4cdfd0f750b7e2c887ab16160b7a072cb1301c90c5e2c883170691039e1af80e68797026c62543c9862e0c541e2c3eb07e202c21d5c7e5087e1f9a185c30b061a02c2124c4b1032611c2047c28f1aee023c12440418472010411d43a387da02c21c3c0490d89011e023841e808b0ff4022438199c60f946ba42df851e0c3c70782bf0946340c08b82df005234221bfc28f05ca1f1c18783739a060afa1b5c30f015d01162bc8044800706dc00141e3836e32c40f1865286c70a3c0cb819304920afa1abc57918a10b5618282e10b22338c16a8d7480af14a428b8c2f178a15bc2b5805705b10b5616a8c6283eb021c24e82b6802715e40fa82e500250d5635486b719ad06b60d981ad15de00140a386c086a70d4c1aa83af075a27821aacaad0766278a1a9c9e515660ec455743498946171a19fcb3509ad0cae1fe8594850712942e4427b850609ec0d882810ce202c2017c49d005d0b3604c8e2880eb0b3402a4005800a01d20c8c0050321078e00281e281db00140764325800a33b20c3c005030d0436002810c846f001411b4321800a17aa051c00501450c66002835685df00145be4277800a09da140c0050e6d0896002822481cf0014073424f800a13ea115c0051651086e0028c84842300146364209800a1b720efc0050501070e0028c0e834f0014622419d800a1d120b2c00515e1058e0028b168163001405841398a52085402a85c282330b946298b310049044e24e8e0e8207067c19240878a52127402c8087178a15b403082d3081d03f626d82891bc6372202acbf500aa0182054c56d06aa0cfc29940a785c60d8a052c5170a9d022e0458cdb007e108204cc5590aaa2c7a043c49d0ae215ac235850700b312742e140279c561ac401340578172143a02ac4e1080100ce03f82ce805f216c2b1856d060a17241708d830eee11aa010c49d09a5007e0028d4b0ece0844017401d8a7a045a002c1d3000a1c8a009cb3101bd0016019802100b2015400282e704fe146c2a78d0d04562bec07e870d036e015c0894005814e0264009801f010e0b1c0ef8373003a15144958004810f021c052801d8026007407f801f03be00842a280a90e1a23cc1988a02815300842bc8c030e090296009801d010e03fc00f81df07de008405480a506e603f438685790e0a11343898d7f066612cc2d685391ae9021e0108099003a004c0db87050206021c3df405780b2015c02a819d0232240c10288c68233049408f88c481fb016402a89ff130a081450040af85ca350a010c2cb004102362d080fc80b7136c08c404b82721692010c05b00ae015400e80130042101c08180af0f4234b4265804b0eda03dc4f88a0d08622842025c05700aa004c00e8407020602bc21b840880430dac02c805700aa007400980210096040c05787a1086e066c3a68ac90dc6196419082ed056a37e4397404b8042012c02b8055011a02bc07981630b062cda0b1c05700aa02bc0798d1306a61cc42218df48043012c3ab8021011b113401940218eda3504052809900ae015404681bb015e05740b1816501e61c241b5805b00b20084009801f051232e42c781110c72242451a8991145628e44e98645084a109c05a8b250b9a28ec176824f05de0d242778263065628dc51e82db0b9e0b040f28a7480970dac02b8055034e1d5c3d1804b0a06082439d81c30ed9082602c8057056a08241768321096e195a0e1c36b014e029414f82f106320dfa0d3c36b00ae01541c081a7011a012e226804a834f029c052809900b2015c0e1844d04360a7c18c8387034e28e21c3c0a7014a086c14f831906d6110c02b80550ee61b5c17881291465086e05280990376015c02a81c3089a02bc0ae816501e6086c39f857d18ba0a1c66084430e61086e052809900ae070c226819b00b20ad410482ed083a0d6410d838708861d843b24387989a0daa1c0c05900ae015400e801302061d7405787a10afa10dc0cd85991bd6) (ReplayFast.packedGroup 6 0x12420b408b85da011442e82f9015e15d441b859505e222fa025c08b1156012c022885d015a16742cf88bf010e22f2056cacf0b4a066c3218d811a2d022e025804510ba168456785a50da2066c32186a7052e157427587051ac1012e02584771155012e02488bf0902012c44081a30df9012e23b8481115622042728d7a809311dc24088ab06562202019c51b008a217401982ed00961474171854f1102012445f82f1106e136414788bd05ae081c24084088093146c171803305da36f444b851b05c6153c44083f7009614a445e8487093a2b94455403380960d5c44080330fb2120c04580490a52170470788bd106e03e42cf8db480930d5c44080330fb20114045851d0f3222fc024848707ca06645cd85b90bae077c14786fb059e308c3048079026e096a024c8bf00661f64171851b0a3a0d5c6d988810b5a167424185e9195a141436d403385c6146c045835711021e644ef8c37009202b445f859d0066308445583ef08ea0442019c2e307ca059401981228223011442e84d503362b3a056c5c10d2e0672045c3571102022c3ec804b0a3a03e4699829d0df618fc3578cb5117a14a445f82510b69022e175804b008a2c54165895a8097146c171804b009216b2025c51b06d9011602583010f320c0c022808b078a10a2045c04b0a3a02b441b8305117e162417687dc8097011405684cc8047008c058814f041e1b02022c04b008a16742cf88bf00ae22f2025c04b0fb2011445a847f03aa02b47198836808b012c3ec80ad106e0a240a188bd0b3e052c0a188bd09ba167c05688370512203402587d9087e01ec02288ab073633841ac889708ca0cbc1fd80f305350116406804b0fb201ec0a188bd09ba02b441b828907fa225c04587b1005e189c2c98c1704520adc022826b091604443a7414b910213d42418b2682870b8405688370512012c05287d9090a220427a8d610531024e12080c08097225c05688370512012c71986390c8a2c9417680928097050c27080ad106e3584719863f0c861abc025414382861384056883715b222f20a1c57905d22cc2056c2ff0e0e02b42b1814302962c342a28002829704dc3ec843f01ea052c62b860a829705540ac819b00f608f44064143801202b444b8591117e158c3838137116a050c3ec847f034213ec22041438266037a056cc6305fe325418c407182ca01c40bd400b81be00260e980ad18c6085c38382e105fe145c004850b051e050c0c3800b0ca207840bb814b0a9e04041518a0682ef24bc2d6414b89ee0a7c0bb814a830f1bac17085971ab6058c17d417784a60f445ce85b10c9d052e49d85ac815b002c63180090a1a194428b870705fe0b8404f80ad04ba0e7c15a8ddd029e0cdc00b8aeb0895002e63180090a16143432881e10286145c10b8219040e0a3c375870705fe0b8427b831b053e1a1409f849502960ef412e83db07ba0f4c13581d31afa100c0058187041a05dc5468a8b03662952106ca5114fe29f40d9c4bb15ae202a0bbc25303661b0c32582f7041a05dc52941b384a6148c29085b11506140c2788a66830f323c4958c188297061c0d980b080130a3c375870705fe002409f814b0a5604340b1827482970b846318219051e140c17f84210a2e143c2b5837280130b846318219051e140c17f814b0ad60dcc004414b85c2318c10c828f0a0619440f081430a2e085c375870705fe143c28e852b08f6052c2a7816301620cf425780cd0202074c15188f513fe2614500820504f911ee1708c6304320a3c28185170e0e0bfc6ee8dbb057d112e0f0854f0202074c15189ed13ee04944c2431986e60c62210c2ff05c20a3c210427d8fe21fdc13e87ec821311ec07b8447185204221b9c2e106bf0a3c2488372869312fc25684d082df0d24225403b82de05ac071803a816f02dc158435186a20d7a148c2911635147e034857a8a132a5c1e68a9e8a0f142c29b41e3886e078c05e44e5890e1392281cc950c3e0b5a273c4e7067513f626f840689f703d462f42a1886e0a8227cc7db01f2220a27ac88101f21f62274c7f108fe1ea2189c5170af20c4a273cbad06710c4e1f7844d0e0a300c18944e584a22caa270c47d11691366147882488ab0fdc2c58cc887470a3c187882481af035c1d144338b220c3c04743e38a2e10ca1efc0ab015a14da18cc2ff1aed039e0738318845708ac22a40ed81da0f7a1f0c3e107c61722269c02d1b7d1336163809089930d6417e44af836212ba17ec44d05f902a62b880a8882b0d6c20a44c780f633721f6c48507d909de2ce86d083db08140f641ad87ca06b20fcc09704ed05e612981f8818303040bc42d585aa1c1a1bfc59106fd07b61e081ec89630fec20341e78af2079a1e7c597096105d666d865d02ea2bfc0448c4f079d0bf63cb82fc89830ba41f944b785ca1eaa1a5c59106950dce147837305b102a6054850e856b318c3838c951bba0ad2259c0f9174a0d9a02bc2e1060a015a209c1b108250c4e2a584d7062612be0dc810c894b12141dd4499832602c224bc4850c8d124664a8c66888311042a642fb85f602c2247c619177208ea1ecc3d907ae172221dc7a900f61f821aac355196904e610a843b0271123628b8c968913121423b87cc887320044028439101511a61ad864888cb1194415858b106d11962c6858f112d118e03d880488ab)))) (q (q (ReplayFast.packedGroup 6 0x11aa06ac1d305450346505898913e2081420640cf859610ca062c5410b9103065c382c6817f2e9c5d4854a816f12842518162816b16a42b482dc815b0ba411d82d3098900061518000814f0b84107830105b500fe01f80e302c203fa04fc1ef001d02761158452812f074c43d4093834e020e24e805904ce171a03ec3e50b82175a032c613017e18ba01cc249095100761f280b0801f007452b80931346019404189dd0126268c05a804d00d200e454d801d14ae003c267807d037a2f340b8818b03122a7c5498a2b06f20e0c54b8509152a10c41a183690cc22d9c12982451542150c548407d82a2020c4ee8093134600c405a804d00d200e454d801d14ae14fc2a48aa11522091c04b807d0bc2178c31b827306362d8c131817104662a7a04bc21d03c22982049c03907262a6a041c01d14ae027c01c8a9b003a295c00786191346020c0de84cf153a1064097809d1411020e30c89a3003a295c0c48a2b0242025a01cc00f014e007452b80ad010600e40dd40838126186400e8a57031228ac05389a308320484504844d020100e605680a70126007452b81b10072268c05b8b470106282400b8121022e28aa05bc93d012608d453040ad8126186400e8a57001e029c0de81891456062c0df8093134604845048091168d029e049801d14ae027e0b3800f127a16b437a8a60813b00fc5804097810a2822049c111152a007452b838d13460194088809280cb2a7420c812f171a282200ec00f003a268c0328a2b023e1bc45044065803a268c0328a09025a2a741c58a9507222a6c1d9861913b9019600e89a3001e019200ec01d00ba066c0988a9d014e04ac50481c901c2025c04e809f0202106c6af8a9501fe03bc01f89dd07620ecc54c813d1535027e0ca82a8813b01740cd80ac812f01740cd8d030391007602e819b025628240e4828f16f1003e04e800f01822a52007c09f1346003c1c58a9c801f025c52b800f0ae615bc04d893d024e0074515409f80ba02760848097801e15cc2b7809b127a03344d18097152a00741c48418812f027c04e809b038602da007c00f1346025c54e8419025e282404d86ec801f034454d80c513ba003c1d98a94801f003c1bb8a96801f03144ee80cd14ae025c54e800f01a22a6c0608a95075e2a641a684bf01e21144523815302e6033c09d80db01ba2e4451540cf8c0a19fc14240c1818a02de06089dc812f02dc4ee8097152a030606883b31535025e1c5800f016e27740688a9b075e2a641d98a95085a025c04f809d0182295c10d80c7891a2f1a060c19b014d02de00780c5018e029e52b80d51345003e007809b013a027c0688a9b153e12ec52b81c313ba12e454e83b301270e2454a400f81a22a6c54f8143152e024c4ee80c114ae04dc05380d3152201a402980d115360f0c059809f01360ecc0a58a95151e0d3467d8241074a13dc007861b0c42179c679817f14561ffc523400f843e09041a680530416071c0078a61046e101406780b702fe060c52380e91455033e3308369086230245c68a2a818301a402980d11536030405380d11536048c4d180cf15220904547813701a22a6c0a5c3b305820d3454a412380ba066c09140a79542029c54880cf1346034c52b8123813602b2053c06900a6034454d83c30166091c18e86790bca0aec0c180a68127050c54b8a9f02462a640688a9b153e0eb454a8a9900de031c52b80c91522014c0688a9b0296024c547414b808608b4530412381a22a6c1e180b307d2031c062805301a22a6c1e180b30cf2052c0648a91013e24f4122824704822a4c5508a8f0a160e946c48803045e16f40914143828605dc54c834f02f6268c0678187152105ee0bb8a9903462a440698a5702f604ac50441a3869e061e123824115420b04547417b80ba026c37681c882ef034454d837519a9050e0688a9b153e0f0c0a189dd018a03240638a9102ee268c02680d115360f0c059867902970aec0a581c882ef03443bd8a9a8297340c523414381a22a6c1d98375152904de1d78a9882230ecc4ee40d5839204ac5c98a0881a3035406881098136268c52b80ad839204ac3768a08814f291c6818a2a8117337c630407983a61e3a025c147014d011616384e6806f03d43d34033809600cc05688b5006e1f6404588810906012c022885d09ea042445e83a3106e0d9c6e1864104d6183c16780791ba10426045803709ea011442e87d9116a069444084830096167c3708db503ae0bb441b8103826e341a056c8bf0b3a0114025885d006e1f6421f80ad116a069428d85a50dc2093430882ed106e341c14784d9026e0c8c45e8259040e140420483af0b62130a056c0330095022e2bc8c5100971fcc40680370fb2011442e826d02062034022885d04da00dc3ec86550c4a109201bc04b117e167401b84e10381012e0258517186e00dc45a80131102011442e85630211012e01b88b50026220461d88bc80930c3c2c884b706fe30bc58540378096022c4558477009222fc025808b115621dc2d0804510ba1ba434782e505da0bc441b828f05b204dc16b82f505e6116c22f85b10926011442e85a50c8618b410387930652102445e8215101a2b5c1138297053a09bc01b855d05160a345aa834517310126025808b11561684172889707f6012405687c71c1e04dc24386f6815b012c41b808b1156) (q (ReplayFast.packedGroup 6 0x136c00e85911042009c415401d83a60c9c2c8801d012600cc051809d03b6027c02b82c2803b025c44883f70b2220d401985af089203f42d080130b2220d404b83b9013205ba000c3050d960b840228021036e06e4000885b0b8a092c00e4001808a06dc0e98021005e0c140dc85b705c215b42b78b05023a053c00b802b16b20ea403382a30002016400f83d906c2108a02cc1d313d212241328059087a10aa033c021023a1c0a022c30505c2019c671885b014e16dc182806705c2338c0224067860a0b8401780670b220d7c0474067860a0b84033809b0b8a029e05384c080cf0c142db82e1008900be033830505c200bc6174067865a0ccc0338c2e815b0d2420e40a7866e00ba052c2611b72141a051c0791bf5020e4028083101d024e0ff882a80cb0c542c880b106420e04356400380060192048c00302f10226001810a800f000c0034085800617ba040c0030bc901fe0018b4880e30f942e0800c80470d6c077855d0abe13ac35880dc802701b40e980130046015c28983ef091a008c05b83051789008e1a581db00e1004e03681d3115a00cc63086b30c8601fc01180131141008e71988310046033a03fc8ad1b9e21d2038c0330fde0b0c04f883080df008c00582d480db074c458406b924e087c494406999860402033c591058e00be034859101d2003c19d833901a600bc0338091011207840e9803303de10ec4eb406781a61b2c2b6843505020a0c0b1402f80d200842c880e9001e0ce40e9802f1056019c2a2854e80d30ce419d86cb04f601a419c8487018901a62c880e9001e0cec048805103c229e457785bb07c20dba033c82101ee041c14e405183a600ca025c3d70931008e18b8d75060e338c1c0859105c2318c004828f076e001404982de803f2c44011400383a6000c3a4801f0e2e01ac025878b09fe181c347805100e21dfa028c01f0e2e000c3a4804b0f1613fc30686730c1e182c23f806f00d21bbc25285550ab20d6c3ac83fd0f61012e025877f00421e942ce801f0e2e01b4028805f0e55014602883570eb10146025877f00421e942ce801f026a1c5a025c0030e92007c38b806b00d211e404286990c22067c0ab401f80d601bc00f86230d1e1adc025877f18260b943ac8579166230ac3cf404b80a200843d2801f0c460b942ce86b70c5230ac702879f014a1d6200fc01f18921caa00fc06b00d2028c0a3801f11ca314a00fc0030146012c3cf8c2b0d7a1bfc02880210f4a0b8c3a48067010201fc00f84870936127c6d280b10e7a083c3d740a380a2019c03780690efe021423b86950ce61af4615879f042a047c051808107760d6c3ac844d01cd028e034806d11d2314a042c06b00de1dbc1fd847708bd01463c580510efe11cc2d08ae300d601c65c2876e80a301c4395804b0f3e014432a86b918550146028873d015e0bb4001874916661e2a038c78b00e21dfc0018749043a014439e806b00de01a403680df06961e94392845d04da1752038c0030e92014439e878b06d602bc3d282ed08fa16742e9872480a31e2c23e80510b561dfa028c003053e01ac0a38bd705922462008c085067d000e00180510f3e30ac35f80a30e56004406887588007000c038871680a3000c38b807105c20142038c4850e510146028872b0b5a01a403685790eb20044315822680a3000c38b806900da0b9c0f385190eb2085402885ad016a23a40a6810501f223e2028c71700d601bc034877f18261a64308825a8023000c38b806b00d2183c12d400380a2000c00881b705d20c0c18081330a3609fc2b480ad049e01fc26a80710a95014639580510f3e028e034806d188d014600182e900d601b459881e1124e0b4c48a4003802206dc11e8011000609ac0db82e900ce01ac037806900da1cac11080510c46157c143868f05b20ae417c813f04aa1dfc06b855108c100463c580110efe028c3ac80a70342004c38b40a780221e2c3bf806f01d61dba051c0f7088e1e1a008c0c900221c5c174812d00d601bc06f8147014e0d9409984010ad2246c2cb83dd0145032600887170f160e8423e8729028e0ba4033806b00de01a40368c19184215a448b891b11ca0f7408482c10192032c2a540118f1611fc09687a50b3a01ac03480110e561694377823f0c2219d43ac8159026209e2008c12d0f4a167409a80110eb104d60358069047d04b6096878a82630d640378496825b0b8418281f30ede04b438b814703ba0ee43b3843505b61714002809b0a1607aa096c06b00d211fc394854f0eb203e4591825a824f0efc1f4412381e6107a090c2c306a5047e016851909c6084c08bc511054a1452089c8fd0b5900760c6801c82232b1c0238ded083d042611282d881e3040430c8b43007503be24083e681db35c463840e983ee35cc19c40e3886e038a045c08b063d038e0a380e2806f03dc01b40e386c61e5a06ec4810829036e36c83e281a315e457d40cd88ea0fe204dc1b70359026624184b28127026c0fc4087813219da041c4df08a900be1ff8834804300bc3fc838f0041016623187c8805f32cc24e802f00b206d40ae840f08de15b404180ed0125016601781f5020100be089805901ba062c017808703a632cc24e852f04ce06741408209019a0b140fa84010402003c1518d0301a10166043849d01b6016206ec087093a171c06dc56d026a) (ReplayFast.packedGroup 6 0x1aac01d802900d6001c49a8031068e010a018c03111cd010e1e380630bb6196c5dd8451073900ee00b8385091a001c0c9802b0b4e152c00283890086057c26b83ca806b00ac003819300e615942d388db006a143c08683f111ba0ebc4618b89119d00d60148207002e15e42d3803506b20e142a5851d03a600e4341806a8073205c3fa403591b6235c4678b890762230a015c5a90ad2159400385a70a2a00ac03e82d68057001c0c98073004e00a400b85a70a960e141f8804b04d200ac0e981d9061218ec38882c3006a01644a5800f043a0522015c0170b4e152c1f78c05000d00a62bc802907de01e400b85650ac616a42d3802b0072074c0e28abf006600640e7806104722cd403487fb1002203c21c828906b6167c0414039805200de1f7800707ae15a42d483ce805700a41f783f1000e005c2b285630b52169c0158c950a22011411c80a1007202ac0cc85c5006d00e60328c04806f00a41f7800707ae159c0fe802d1c1600e2015c53f0053009c00b85790b4e152c5e08bbf04e2325400c802d038e233c49b8929126629c4493892b009a0f0412082af055624044978181056219841b0803b1262095c1a18088804f005c2d3802906f6152c0138bc1119d009e014837d11be0dec46e80170b5215e401388cd09ae12f4015833d0e82212a015c37d06f6009c26b80170b4e152c0388006804f009c014870f065a234a013c007031a005c2d3837b0a96158c2b4802b004e0afa015c029002e16a41f9871080530dec00b837506fa169c2a580290af21c5438f842f09a601ac0158327002e1aac01d806b00c6177c33f802b096a00dc027812712d9013e1d68129121d00de094890c805725bc4bd83ad12f100a600380170b4e065c1bd854b004f0af438a4007800e15e40e5800707de00ac00b85630af200dc01385c70052013c1c2832700a6015c4a7894d12a225641ad84270b6221b202bc04d0176081403f8943128224fc122805680ff005c64a80450e6624c449780571265014e00b8957127608144a38c950089013e29f80068053001c29f897f006e25d40138967002e255401580bb009a260404884f1128a32540228938804f158c01b800707d60fbc1f880270056013400b804f0a7e170c029897f12aa25d44c083d10176091c01489110862060c0428be68053159c1568c690051014e2bc829506160894161404f800e009c015804f07de005c2bc8385064e253c102893103f62502027c38512dd00de1bd8006804f001c01380070af2072c4b1402b800e15e401381cb11bd009e2bc83ef0179001e01380930ac6159c003896309a225fc4888b691a06171c014c46d011d001e00b802b0d5601340138579089e12d426a8029120e2414487891305960f0c19683e9121619e41228006805315e422780170b4e152c5c68b8f005235c45df806b11e600dc0db8de68057005c01380930af2234446e88e1118e237c04b83c306fa2364029844f1a06234c25a88cb16d20fa40bf88d50cf2091404040278126005c2d3854b0a3a00ac65181e11ae2134c5e0821d0e2a009c02781d300fe026c2948098813715e443580171ad21f2407c8145118a23ec47b835d0291026600b85a70a9614ac2b282230b52159c192811b028211ac08680a5052501fe2b3889b06820e642358686809f024c00b857912fa23844ab8977128e08140f687ed0fca13cc69d4027802e169c2a5802b09a61c540f0821d1782024c2bc804f12fa23844ab8977128e08140f681d309de009c3f4404f809e060c218801712e6254446c8943012e0f0c121820500fd00ae04980170b4e152c04c802b00d61c7c49d8431126500ae2bc81d300561fa204cc09903a61fb204cc017009e024c2d3854b00d6325438f89390712233c49b893b1252249c49989310d56060c1e182b10cc2095a04bc0170d56030c4684093886e13442bc80bc80d701ac4678205124901ae00b8928808b005c2d485a7039e0112034c01700d6239a02bc185079a02140e6403b8076233a022c04103c100ee01a8930802f005c01d8057066e011202bc0d3070e06ea01dc01700ae00ec165870f00d223ac5f48de680d30b2c049806912c5024e1c783890e422582034c5a90b4e04a40978907171a044a02bc579066e025a01dc579071a0e541c9861900760cdc0f1896280770b2c34640178b5215e400b80570c3200ea02bc01700d2015c4678067923e019c04940698b5215e45f487bc80af015c04c4017802e15e408080d50af223141ca839305de23fa02ec2c70089005e00b8579020216a42d3805d11e2044c09282c7055e23ba02ec57901a9005e02e8579020201a400b844f017a248c09588fe80d3158c2b487a101820b2a00bc5790202152426a8b910052005c0f281d3054623ca02bc8d3124216a42bc85a700ae04ac0c7811301c201a204cc9210b52169c469805702561bb40894097836e078c3454067923e0b1c2d485790256019c479818f022a01a2049c06702561bb4479408f83a6046a042c6670109019e2bc812b024a23bc076890080af015c48340458b5215e42d38101008901660f0892a80af234c0928920808b0354089402f9c2e01e4166401d805e007401085af002601442d0847508d100be2c881d3006637dc410401d83a6007200fc0010fa9007600f801c805700cc26d8026803f37dc019401d8066))) (q (ReplayFast.packedGroup 6 0x14004839b0006015c23b801d002e170c243869308b1005e0108005001214741cd83408007008400280170a3a14c4297852900a2002426d870510a2113424385c10b76101c258803707ea01240018047034e03fa00bc021000a11dc2d080170a2e002426e8851090e2b941fa85b2802f153c00b800905c2003a00bc015004200141cd84f7002e01442c8856d0a9e00841f7870510a20db465f8caf03c209c419a837505960dbc53240178b8a1c145ff836c801f003c29480210696005c00e81a90b8a015418882d10432080c016805103c20b0c1b840178a52145c010854f002e06a403a85c4802f145c0108529015215ac287844d0159003e0108138801300241ab800e8013008c022803f090a005c0218009009a169431684c7004d008e0118005001e00240178025086e11dc0468b19053a0a9c7104023801e038c012400f8046385c240801700860024017806100820bc4007803f009a0192030c00f007e01840028009002e010c0268063015e0bb4032c5d3004d018e2408e1680c3385c23a8009009a070201bc1d3006d017e0e984e880bb074c244405983a6110a02bc1d30815014e0e987b6809f074c159404d83a6310a025c1d30de501260e98770808b074c3ed404383a6217a020c1d3107100fe0e9880e807b074c443403383a61f7a017c1d31181005e00a81d3005e1f6c0f0880f002e22dc004807b00461134428817502221a044eb402383a6220c27c8022805f074c00b88b70756009421b8b6e804f074c3fa401783a6203c25a80df0fb6005c631820703a60024621805e802f074c41c81d3096a037c222800918862f5a004c1d30012217c00b8305000200cc11e8df7004e20e2004c1d3002e1f6c00488b7034a00cc00a880f03d21fd2004c02f061e164400b802100120c6c165402f83a6005c3ed8839007a220c27c83670c821a2401788b7004200141ad80cc805f00f425a802e807b074c41c8017007a22dc22281d3002e1f6c0e9828919b238cc2aa89e90c7e19041fe86af0c1e1a942758359189e1e5c07982a0807b074c41c8021000a005c3ed847913d22f5a00bc01503a6005c002889b07f627a401984db0aa6012441c40178042005a01dc3fd000900e66af8004806f107c38983f50ada00142e385c50066121c28e84fc806b145c005400380060392018c003162900b600183508057000c148402980060252013c00305a9005e00181f08027000c08c400f8006314a006c0031661002e0018c36800f000c198400583a6000c0038c530009001e0068005000e229400788310016215406f834b0806046c1188c6e8017003c418800700160012007c00d1c66190c0074007800e004c43a840300da0d6c00682770fae2e62009c003000a0b940038403166222b426e8017001b004c001802710620a242d7800505ca1b1c4ed8b310019009e00189db000a0a3c2d782e50d8e2cc445682fd06b231f43548acb0d6e2114019401789922e62002c1d30912004c00288550f9a03d40cf863d106216742d2861101f6005c0aa82ed0206201a00bc48902b500560018c5080130a3c087400583a600140018132800b000c3e6800500660024631806f115a081c03681ab0d762c642cd4005800a074c3e6883107da21d2007c3b5002500160e9883105121e0400280070626003617e8561115900164188815000a001e2d78012800b100c5eb400380060e4c00280170b4e152a002c0030b52169c002803d03c207940e8848e800b000c1ca8007127203cc0e980050af20a8c05e80030c321efc1654007800616a42bc80f111e5001600280030af20e5405e8962800b14fc001839509ae19a4001c56300060014003853f0b89001e01b8002800b001c00183ef01420fc41eb8005002e15942b185a90b4e159c0cc800d0792104410884ab01b611c4705802d0586010402c4003800a001c00b85a70ace152c0158471000617040cc8ba68007005401580170b520cf401487270e1e0b2c02689611296256c0078921077e081400140158ace00140158471000e005c2d3854b07ca00a40138579031a2bbc5e484cb0a6217041cb8015034e104c018402b800e005c2d3854b07ca001401480270af201dc01580350a6217042538021016202cc01c81c3017a113c4bd88df128a25544ba896711da24741028243078205f428f4039802e00d42d3854b000e01dc1f2802b094e14c40588021004e15e406c871b089e0e5a01ac0170b4e152c00280a5016900c602e8bc3074d00ae03b8007002e169c2a583e5000a15942b180290ad216a42bc802b177612a45d380a50156065c1ef8165057e045c02e8de902d100ae00380170b4e152c00285690b52170416c4005800e001423383dd0326005c2d380b9017e0fbc2468b5c800b001c0c98027002e169c01580310076152c1cb8005006a036400384cb0b9500d601a802b007200ec2d380170a96001c1f282610326070c681803f00ce1e8201dc02b000e064c2b1803a807300ac01880070326158c01c803b87ae0fc41f7853f0322171460240399712009c00380170b4e152c1cb83e5000a036406380071ae22e4400b85a70a960f945c48563005215a403e8457057e000409040318af21a0c014806b06b200ac10380170b4e0e142a5851d0062074c01c4031804e24cc00b8385091a13dc00381930056169c2a58005006a) (q (ReplayFast.packedGroup 3 0xa6004859d05ca11dc1cd86d10a022c6414b82070abe0a1c1ea4027807600e400e841d002e214a00fc477003d008e28b80de804303d4019401f8076048a002c46d000900762388004802f126c002400f828e0012003c0010991000e025805d0042013c1fe82fd0e060d64079805b00a1000600a800100060b9400680de8003003c00a800100060784028804b0586136c4968af48003007c0008d150a8a001a007c34b002a000c0288009001e33e46ba8dfb05da0164029808b00bd003e1a58009062a164428e8355040e003c1878e0f0f360c34563802b00520e9a007c2e10061000e001801d002e30cc00740178042) (ReplayFast.packedGroup 2 0xa000c00081c1010e16740104005801600540118007006a0012003c00105ca00340098009009a10dc6e7803d000e208c00f84ec800b00541728025086e00a40078027002215d4002801d0dbe006c6f4816c8023003c172879d05b20b743e1825f003205b4008816b035e069c127801709a1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22160 : (runProg 6 (evenMask 217) (s22160,get4 s22160 0) p22160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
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
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h12 h18 h26 h28 h30 h38 h50 h64 h76 h84 h90 h93 h100 h102 h107 h110 h114 h116 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u100 Z2698 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2709 100) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u54 := (R u62 (R u50 (R u38 Z2789 38) 50) 62)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s22160 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5275 u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z968 u84 84) u115 115),(R Z7084 u18 18),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,(R u121 Z2119 121),Z3446⟩,⟨⟨Z290,(R (R Z5781 u115 115) u124 124),Z290,Z290⟩,⟨(R u120 Z1224 120),(R Z7543 u18 18),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u62 (R u38 Z2365 38) 62),Z3707⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z6178 u18 18),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,(R u93 Z1581 93),(R Z2744 u54 54),(R Z3903 u84 84)⟩,⟨⟨(R u7 Z722 7),Z6698,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u116 (R u100 Z1854 100) 116),(R u57 Z3021 57),(R Z4644 u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5471 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1097 u18 18) u30 30),Z7199,(R (R Z1097 u18 18) u30 30),(R (R Z1097 u18 18) u30 30)⟩,(R Z2187 u110 110),Z3524⟩,⟨⟨(R u71 Z324 71),(R Z5818 u115 115),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1352,(R Z7596 u28 28),Z1352,Z1352⟩,Z2435,Z3759⟩,⟨⟨(R u12 Z548 12),(R Z6310 u28 28),(R u12 Z548 12),(R u12 Z548 12)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2848 u56 56),(R Z4158 u84 84)⟩,⟨⟨(R u12 Z771 12),(R Z6803 u18 18),(R u12 Z771 12),(R u12 Z771 12)⟩,Z1914,(R u62 (R u57 Z3130 57) 62),(R Z4716 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5609,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),Z7275,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u12 Z2249 12),Z3569⟩,⟨⟨(R u7 Z343 7),(R Z5871 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z2477 u64 64),Z3809⟩,⟨⟨Z629,Z6418,Z629,Z629⟩,Z1659,(R u120 (R u116 Z2911 116) 120),(R Z4434 u107 107)⟩,⟨⟨Z808,Z6892,Z808,Z808⟩,(R u7 Z1984 7),Z3257,(R Z5019 u124 124)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z5649,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u71 Z1171 71),(R (R Z7491 u18 18) u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2321,Z3645⟩,⟨⟨(R u65 Z415 65),Z6018,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u126 (R u93 Z1530 93) 126),(R u121 Z2550 121),Z3863⟩,⟨⟨Z683,(R Z6550 u28 28),Z683,Z683⟩,(R (R Z1763 u102 102) u114 114),(R (R u57 Z2948 57) u58 58),(R Z4594 u107 107)⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z6993 u28 28),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,(R u71 Z2021 71),Z3372,(R (R Z5071 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5294,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1044 u29 29),(R Z7097 u28 28),(R Z1044 u29 29),(R Z1044 u29 29)⟩,Z2147,Z3452⟩,⟨⟨(R Z297 u102 102),(R Z5792 u107 107),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z7558 u18 18),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,Z2402,Z3713⟩,⟨⟨Z493,(R Z6195 u28 28),Z493,Z493⟩,Z1588,Z2758,(R Z3967 u124 124)⟩,⟨⟨(R u71 Z736 71),(R Z6738 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u116 (R u100 Z1858 100) 116),(R u57 Z3031 57),(R Z4666 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5477 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),(R Z7208 u18 18),(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,Z2196,Z3531⟩,⟨⟨(R u71 Z329 71),(R Z5828 u115 115),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1365 u28 28),(R Z7734 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R Z2448 u107 107),Z3775⟩,⟨⟨(R u12 Z555 12),(R Z6358 u18 18),(R u12 Z555 12),(R u12 Z555 12)⟩,Z1635,(R u120 Z2853 120),Z4239⟩,⟨⟨(R u12 Z777 12),(R Z6844 u28 28),(R u12 Z777 12),(R u12 Z777 12)⟩,(R Z1922 u102 102),(R u126 Z3206 126),(R (R Z4919 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5615 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),Z7392,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u12 Z2258 12),Z3609⟩,⟨⟨(R u71 Z363 71),Z5963,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R (R Z1445 u76 76) u84 84) u124 124),Z2485,Z3825⟩,⟨⟨(R u93 Z637 93),Z6462,(R u93 Z637 93),(R u93 Z637 93)⟩,(R u1 Z1675 1),(R u120 (R u116 Z2923 116) 120),(R Z4463 u124 124)⟩,⟨⟨(R u1 Z823 1),Z6896,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1992 7),(R (R Z3261 u125 125) u128 128),(R (R Z5027 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5757 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1177,(R Z7501 u18 18),Z1177,Z1177⟩,Z2339,Z3661⟩,⟨⟨(R u65 Z424 65),Z6054,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u126 Z1542 126),(R (R (R (R u50 (R Z2582 u18 18) 50) u52 52) u54 54) u58 58),Z3873⟩,⟨⟨(R Z701 u110 110),Z6602,(R Z701 u110 110),(R Z701 u110 110)⟩,(R Z1787 u36 36),(R u121 Z2953 121),(R Z4606 u107 107)⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z7031,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,(R (R Z2055 u36 36) u56 56),Z3385,(R (R Z5155 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5309,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1054 93),(R Z7134 u28 28),(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R Z2157 u58 58),Z3458⟩,⟨⟨(R u7 Z315 7),(R (R Z5800 u107 107) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1277 121),(R Z7578 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2413,Z3735⟩,⟨⟨(R u12 Z503 12),Z6218,(R u12 Z503 12),(R u12 Z503 12)⟩,(R u93 Z1594 93),(R Z2767 u125 125),Z4090⟩,⟨⟨(R u71 Z745 71),(R Z6754 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u100 Z1862 100),(R u121 Z3057 121),(R Z4695 u115 115)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5486 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1113,Z7245,Z1113,Z1113⟩,Z2207,Z3546⟩,⟨⟨(R u71 Z333 71),(R Z5837 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1376,(R Z7751 u28 28),Z1376,Z1376⟩,(R Z2452 u107 107),Z3782⟩,⟨⟨(R u12 Z564 12),(R Z6370 u18 18),(R u12 Z564 12),(R u12 Z564 12)⟩,Z1643,(R u120 Z2860 120),(R Z4334 u107 107)⟩,⟨⟨Z794,Z6884,Z794,Z794⟩,(R u38 Z1931 38),Z3231,Z4962⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5624 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R Z7402 u18 18),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2295,Z3613⟩,⟨⟨(R u71 Z367 71),Z5986,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u93 Z1484 93),(R (R Z2501 u110 110) u128 128),Z3840⟩,⟨⟨Z652,Z6506,Z652,Z652⟩,(R u65 Z1700 65),(R u57 Z2940 57),Z4562⟩,⟨⟨(R u65 Z843 65),(R Z6903 u18 18),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1997 7),Z3328,Z5038⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5763 u115 115),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1205 u56 56),(R Z7517 u18 18),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R (R Z2346 u110 110) u125 125),Z3674⟩,⟨⟨(R u65 Z431 65),Z6110,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1560,Z2632,Z3877⟩,⟨⟨Z705,Z6626,Z705,Z705⟩,(R (R Z1817 u107 107) u115 115),(R u121 Z2961 121),(R (R Z4616 u107 107) u124 124)⟩,⟨⟨Z935,(R Z7043 u28 28),Z935,Z935⟩,(R u120 (R u100 Z2075 100) 120),Z3424,(R (R Z5176 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5465,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1067 93),Z7158,(R u93 Z1067 93),(R u93 Z1067 93)⟩,Z2171,Z3503⟩,⟨⟨(R u71 Z319 71),(R (R Z5810 u107 107) u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z7591 u28 28),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,Z2427,Z3741⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z6255 u28 28),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,Z1604,(R u126 Z2807 126),Z4118⟩,⟨⟨(R u71 Z751 71),(R Z6783 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1871,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4704 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5504 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1124,(R Z7253 u28 28),Z1124,Z1124⟩,Z2243,Z3563⟩,⟨⟨(R u7 Z339 7),Z5849,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1390,(R Z7765 u28 28),Z1390,Z1390⟩,Z2459,Z3803⟩,⟨⟨(R Z620 u29 29),(R Z6386 u18 18),(R Z620 u29 29),(R Z620 u29 29)⟩,(R Z1654 u128 128),(R u120 (R u116 Z2905 116) 120),Z4354⟩,⟨⟨Z804,Z6888,Z804,Z804⟩,(R (R u38 Z1948 38) u54 54),(R Z3235 u64 64),(R Z5012 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5637,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1163 71),(R Z7446 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2316,Z3619⟩,⟨⟨Z386,Z6002,Z386,Z386⟩,(R (R u93 Z1496 93) u125 125),Z2507,Z3859⟩,⟨⟨(R Z677 u30 30),Z6530,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1712,(R u57 Z2944 57),(R Z4583 u124 124)⟩,⟨⟨(R u65 Z851 65),(R Z6955 u18 18),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2013 71),Z3341,(R (R Z5049 u115 115) u124 124)⟩⟩,⟨⟨⟨Z247,Z5770,Z247,Z247⟩,⟨(R u120 Z1212 120),(R (R Z7528 u18 18) u28 28),(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u62 Z2358 62),Z3689⟩,⟨⟨(R u26 Z459 26),Z6122,(R u26 Z459 26),(R u26 Z459 26)⟩,(R Z1577 u29 29),Z2735,Z3881⟩,⟨⟨(R u7 Z714 7),Z6658,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u100 Z1849 100),(R u126 (R u121 Z2997 121) 126),(R Z4631 u115 115)⟩,⟨⟨Z943,(R Z7072 u28 28),Z943,Z943⟩,(R u57 Z2089 57),Z3437,Z5218⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5281 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z969 u115 115),(R (R Z7085 u18 18) u28 28),(R Z969 u115 115),(R Z969 u115 115)⟩,(R u121 Z2126 121),Z3447⟩,⟨⟨Z294,(R Z5784 u124 124),Z294,Z294⟩,⟨(R u120 Z1228 120),(R Z7549 u18 18),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u62 Z2367 62),Z3708⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z6182,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R u93 Z1582 93),Z2749,Z3915⟩,⟨⟨(R u7 Z723 7),Z6713,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u100 Z1855 100),(R u57 Z3022 57),Z4646⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5472,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),(R Z7202 u18 18),(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,(R Z2188 u110 110),Z3527⟩,⟨⟨(R u71 Z326 71),Z5819,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1358,Z7627,Z1358,Z1358⟩,Z2437,Z3760⟩,⟨⟨(R u12 Z550 12),Z6334,(R u12 Z550 12),(R u12 Z550 12)⟩,(R (R Z1630 u30 30) u64 64),(R Z2849 u56 56),(R (R Z4182 u84 84) u124 124)⟩,⟨⟨Z773,(R Z6808 u28 28),Z773,Z773⟩,(R Z1919 u102 102),(R u62 Z3182 62),(R Z4730 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5610,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),Z7287,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u12 Z2252 12),Z3570⟩,⟨⟨(R u7 Z344 7),Z5954,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z2478 u64 64),Z3822⟩,⟨⟨(R u93 Z631 93),Z6422,(R u93 Z631 93),(R u93 Z631 93)⟩,(R u1 Z1663 1),(R u120 Z2914 120),(R Z4450 u115 115)⟩,⟨⟨(R Z809 u76 76),Z6893,(R Z809 u76 76),(R Z809 u76 76)⟩,(R u7 Z1986 7),(R (R Z3258 u125 125) u128 128),Z5020⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5652 u124 124),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u71 Z1172 71),(R Z7494 u18 18),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2332,Z3647⟩,⟨⟨(R u65 Z418 65),Z6030,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u126 (R u93 Z1535 93) 126),(R u121 Z2551 121),Z3864⟩,⟨⟨Z689,(R Z6554 u28 28),Z689,Z689⟩,Z1765,(R u121 Z2949 121),(R Z4596 u107 107)⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z6995 u28 28),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,(R u71 Z2022 71),Z3378,(R (R Z5100 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5296 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1046,(R Z7118 u28 28),Z1046,Z1046⟩,Z2149,Z3454⟩,⟨⟨(R Z298 u102 102),(R (R Z5794 u107 107) u124 124),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z7560 u18 18),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,Z2404,Z3715⟩,⟨⟨(R u12 Z497 12),Z6198,(R u12 Z497 12),(R u12 Z497 12)⟩,(R u93 Z1590 93),Z2761,Z4062⟩,⟨⟨(R u71 Z739 71),Z6744,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u100 Z1859 100),(R u57 Z3032 57),(R Z4667 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5479 u107 107) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1103,(R Z7217 u28 28),Z1103,Z1103⟩,Z2198,Z3533⟩,⟨⟨(R u71 Z330 71),(R (R Z5830 u115 115) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1372,(R Z7737 u28 28),Z1372,Z1372⟩,(R Z2449 u107 107),Z3776⟩,⟨⟨(R u12 Z557 12),(R (R Z6362 u18 18) u28 28),(R u12 Z557 12),(R u12 Z557 12)⟩,Z1637,(R u120 Z2854 120),(R Z4247 u124 124)⟩,⟨⟨Z778,(R Z6845 u28 28),Z778,Z778⟩,Z1923,(R u126 Z3208 126),Z4927⟩⟩,⟨⟨⟨Z88,(R Z5618 u107 107),Z88,Z88⟩,⟨(R u7 Z1143 7),(R Z7398 u18 18),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u12 Z2261 12),Z3610⟩,⟨⟨(R u71 Z364 71),Z5966,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),Z2487,Z3830⟩,⟨⟨(R u93 Z641 93),(R Z6494 u28 28),(R u93 Z641 93),(R u93 Z641 93)⟩,(R u65 Z1689 65),(R (R u120 Z2928 120) u128 128),Z4466⟩,⟨⟨(R u1 Z825 1),Z6897,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u7 Z1993 7),Z3318,Z5032⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5759 u107 107) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R Z7503 u18 18),Z1182,Z1182⟩,(R (R Z2342 u110 110) u125 125),Z3663⟩,⟨⟨(R u65 Z427 65),(R Z6062 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u126 Z1546 126),(R (R (R u50 (R Z2585 u18 18) 50) u54 54) u58 58),Z3874⟩,⟨⟨(R Z702 u110 110),Z6606,(R Z702 u110 110),(R Z702 u110 110)⟩,(R Z1788 u36 36),(R u121 Z2955 121),(R Z4607 u107 107)⟩,⟨⟨Z921,Z7038,Z921,Z921⟩,(R u120 (R u100 Z2062 100) 120),Z3386,(R (R Z5158 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5312 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1056,Z7146,Z1056,Z1056⟩,(R Z2159 u58 58),Z3498⟩,⟨⟨(R u7 Z316 7),(R Z5801 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z7588 u28 28),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2415,Z3737⟩,⟨⟨Z519,Z6222,Z519,Z519⟩,(R u93 Z1595 93),(R Z2769 u125 125),(R Z4103 u115 115)⟩,⟨⟨(R u71 Z746 71),Z6760,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u116 (R u100 Z1863 100) 116),(R (R (R Z3069 u107 107) u115 115) u124 124),(R (R Z4701 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5490,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,(R Z7248 u28 28),Z1114,Z1114⟩,Z2212,Z3547⟩,⟨⟨Z334,(R Z5843 u115 115),Z334,Z334⟩,⟨Z1386,(R Z7754 u28 28),Z1386,Z1386⟩,(R Z2453 u107 107),Z3783⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z6374 u18 18),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,Z1644,Z2865,Z4338⟩,⟨⟨Z798,Z6885,Z798,Z798⟩,(R u38 Z1937 38),(R Z3232 u64 64),Z4981⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5628,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),(R Z7408 u18 18),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2304,Z3614⟩,⟨⟨(R u71 Z368 71),(R Z5990 u28 28),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u93 Z1487 93),(R (R Z2503 u110 110) u128 128),Z3841⟩,⟨⟨Z654,Z6514,Z654,Z654⟩,(R u65 Z1701 65),(R u57 Z2941 57),Z4564⟩,⟨⟨(R u65 Z845 65),(R Z6907 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2007 71),Z3333,(R Z5040 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5764,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1206 u56 56),(R (R Z7524 u18 18) u28 28),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u62 Z2351 62),Z3675⟩,⟨⟨Z440,(R Z6114 u18 18),Z440,Z440⟩,Z1562,Z2633,Z3878⟩,⟨⟨(R u7 Z707 7),Z6634,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u100 Z1846 100),(R u121 Z2962 121),(R Z4618 u107 107)⟩,⟨⟨Z938,Z7049,Z938,Z938⟩,(R u120 Z2076 120),Z3425,(R (R (R Z5185 u84 84) u115 115) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5466,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1072,Z7167,Z1072,Z1072⟩,Z2177,Z3505⟩,⟨⟨(R u71 Z320 71),(R (R Z5812 u107 107) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R Z7592 u28 28),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58)⟩,Z2429,Z3754⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z6270,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,Z1606,(R u126 (R u120 Z2813 120) 126),(R Z4130 u84 84)⟩,⟨⟨Z758,Z6789,Z758,Z758⟩,(R u38 Z1879 38),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4707 u115 115)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5505,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1126,(R Z7254 u28 28),Z1126,Z1126⟩,Z2245,Z3564⟩,⟨⟨(R u7 Z340 7),(R Z5852 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1391,Z7827,Z1391,Z1391⟩,Z2463,Z3805⟩,⟨⟨Z621,(R Z6390 u18 18),Z621,Z621⟩,(R Z1655 u128 128),(R u120 Z2907 120),(R Z4362 u124 124)⟩,⟨⟨(R Z805 u76 76),Z6889,(R Z805 u76 76),(R Z805 u76 76)⟩,(R (R u38 Z1949 38) u54 54),Z3254,Z5014⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5643 u115 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1165 71),(R Z7449 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2318,Z3620⟩,⟨⟨Z387,Z6006,Z387,Z387⟩,(R (R u93 Z1497 93) u125 125),(R u57 (R u50 Z2509 50) 57),Z3860⟩,⟨⟨(R Z678 u30 30),(R Z6534 u28 28),(R Z678 u30 30),(R Z678 u30 30)⟩,(R u50 (R u38 Z1729 38) 50),(R u57 Z2945 57),(R Z4584 u124 124)⟩,⟨⟨(R u65 Z853 65),(R Z6956 u18 18),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u71 Z2016 71),Z3351,(R Z5052 u124 124)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z5772 u124 124),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u120 Z1217 120),(R (R Z7530 u18 18) u28 28),(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u62 Z2360 62),Z3691⟩,⟨⟨Z473,Z6126,Z473,Z473⟩,Z1578,(R Z2740 u54 54),Z3882⟩,⟨⟨(R u7 Z716 7),Z6674,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u116 (R u100 Z1850 100) 116),Z3018,Z4634⟩,⟨⟨(R Z964 u84 84),Z7078,(R Z964 u84 84),(R Z964 u84 84)⟩,(R u57 Z2095 57),Z3439,(R Z5220 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5283 u107 107) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z976,(R Z7087 u18 18),Z976,Z976⟩,(R u121 Z2128 121),Z3449⟩,⟨⟨(R Z295 u102 102),Z5785,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1229 u84 84),(R Z7553 u18 18),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u62 (R u38 Z2368 38) 62),Z3710⟩,⟨⟨(R Z491 u90 90),Z6190,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u93 Z1583 93),Z2755,(R Z3939 u107 107)⟩,⟨⟨(R u7 Z725 7),(R Z6734 u18 18),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u116 (R u100 Z1856 100) 116),(R u57 Z3029 57),(R Z4654 u115 115)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5473 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z7204 u18 18),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2191,Z3528⟩,⟨⟨(R u71 Z327 71),(R Z5821 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1359,(R Z7648 u28 28),Z1359,Z1359⟩,Z2441,Z3762⟩,⟨⟨(R u12 Z551 12),(R Z6350 u18 18),(R u12 Z551 12),(R u12 Z551 12)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2850 u56 56),(R (R Z4183 u84 84) u124 124)⟩,⟨⟨Z774,(R Z6839 u28 28),Z774,Z774⟩,(R Z1920 u102 102),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64),(R Z4731 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5612 u115 115),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),Z7291,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2254,Z3572⟩,⟨⟨(R u71 Z361 71),Z5958,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R (R Z1443 u76 76) u90 90) u124 124),(R Z2479 u64 64),Z3823⟩,⟨⟨Z632,Z6434,Z632,Z632⟩,(R u1 Z1666 1),(R u120 (R u116 Z2917 116) 120),(R Z4451 u115 115)⟩,⟨⟨(R Z810 u76 76),Z6894,(R Z810 u76 76),(R Z810 u76 76)⟩,(R u7 Z1987 7),(R (R Z3259 u125 125) u128 128),(R Z5022 u107 107)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5753 u107 107),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1174 71),(R Z7495 u18 18),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2334,Z3649⟩,⟨⟨(R u65 Z421 65),Z6038,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u126 (R u93 Z1536 93) 126),(R (R Z2556 u114 114) u115 115),Z3866⟩,⟨⟨Z690,(R Z6559 u28 28),Z690,Z690⟩,Z1779,(R u121 Z2951 121),(R (R Z4602 u107 107) u115 115)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z6996 u28 28),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,(R u71 Z2023 71),Z3382,(R (R Z5148 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5305 u115 115) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1049 u29 29),(R Z7130 u28 28),(R Z1049 u29 29),(R Z1049 u29 29)⟩,Z2151,Z3455⟩,⟨⟨(R u7 Z304 7),(R Z5795 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z7565 u18 18),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,Z2407,Z3716⟩,⟨⟨(R u12 Z499 12),Z6210,(R u12 Z499 12),(R u12 Z499 12)⟩,(R u93 Z1591 93),Z2764,Z4082⟩,⟨⟨(R u71 Z740 71),Z6745,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u116 (R u100 Z1860 100) 116),(R u57 Z3033 57),(R Z4668 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5481,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,Z7220,Z1108,Z1108⟩,Z2200,Z3534⟩,⟨⟨(R u71 Z331 71),(R Z5833 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1373,(R Z7742 u28 28),Z1373,Z1373⟩,(R Z2450 u107 107),Z3778⟩,⟨⟨(R u12 Z559 12),(R (R Z6363 u18 18) u28 28),(R u12 Z559 12),(R u12 Z559 12)⟩,Z1638,(R u120 Z2855 120),Z4318⟩,⟨⟨Z787,Z6866,Z787,Z787⟩,(R u38 Z1925 38),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R Z4935 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5621 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),(R Z7400 u18 18),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u100 Z2279 100),Z3611⟩,⟨⟨(R u71 Z365 71),Z5970,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u93 Z1475 93),Z2489,Z3833⟩,⟨⟨(R u93 Z644 93),Z6498,(R u93 Z644 93),(R u93 Z644 93)⟩,(R u65 Z1692 65),(R u57 Z2938 57),(R Z4554 u107 107)⟩,⟨⟨(R u1 Z827 1),Z6898,(R u1 Z827 1),(R u1 Z827 1)⟩,(R u7 Z1995 7),Z3319,(R Z5034 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5760 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1193,(R (R Z7512 u18 18) u28 28),Z1193,Z1193⟩,(R (R Z2344 u110 110) u125 125),Z3666⟩,⟨⟨(R u65 Z428 65),Z6086,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1553,(R (R (R (R u50 (R Z2586 u18 18) 50) u52 52) u54 54) u58 58),Z3875⟩,⟨⟨(R Z703 u110 110),Z6610,(R Z703 u110 110),(R Z703 u110 110)⟩,(R Z1790 u36 36),(R u121 Z2956 121),(R (R Z4614 u107 107) u124 124)⟩,⟨⟨Z924,(R Z7039 u18 18),Z924,Z924⟩,(R u120 Z2064 120),Z3388,(R (R (R Z5163 u84 84) u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5433,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1058 93),Z7147,(R u93 Z1058 93),(R u93 Z1058 93)⟩,(R Z2161 u58 58),Z3500⟩,⟨⟨(R u7 Z317 7),(R (R Z5807 u107 107) u115 115),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z7589 u28 28),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,Z2417,Z3738⟩,⟨⟨Z531,(R Z6238 u18 18),Z531,Z531⟩,Z1597,(R Z2770 u125 125),(R Z4114 u124 124)⟩,⟨⟨(R u71 Z748 71),Z6761,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u116 (R u100 Z1864 100) 116),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z4702 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5492 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1119,(R Z7250 u28 28),Z1119,Z1119⟩,Z2213,Z3548⟩,⟨⟨(R u7 Z335 7),(R (R Z5845 u115 115) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1388,(R Z7755 u28 28),Z1388,Z1388⟩,Z2454,Z3789⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z6378 u18 18),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,Z1646,Z2866,(R Z4350 u115 115)⟩,⟨⟨Z799,Z6886,Z799,Z799⟩,(R u38 Z1942 38),(R Z3233 u64 64),Z4987⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5630 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1158 71),(R Z7410 u18 18),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2310,Z3615⟩,⟨⟨(R u71 Z369 71),Z5994,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u93 Z1490 93),(R (R Z2504 u110 110) u128 128),Z3854⟩,⟨⟨(R Z675 u30 30),Z6518,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u65 Z1703 65),(R u57 Z2942 57),(R Z4571 u115 115)⟩,⟨⟨(R u65 Z847 65),Z6942,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2010 71),Z3337,Z5041⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5766 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1207 u56 56),(R (R Z7525 u18 18) u28 28),(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R u62 Z2354 62),Z3677⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R Z6115 u18 18),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,Z1563,(R Z2635 u52 52),Z3879⟩,⟨⟨(R u7 Z710 7),Z6638,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u116 (R u100 Z1847 100) 116),(R u121 Z2963 121),(R Z4619 u107 107)⟩,⟨⟨Z940,Z7050,Z940,Z940⟩,Z2083,Z3427,(R (R Z5188 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5468 u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1076,(R Z7192 u28 28),Z1076,Z1076⟩,(R Z2183 u110 110),Z3506⟩,⟨⟨(R u71 Z321 71),(R Z5813 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R Z7593 u28 28),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58)⟩,Z2430,Z3756⟩,⟨⟨(R Z545 u107 107),Z6278,(R Z545 u107 107),(R Z545 u107 107)⟩,Z1614,Z2825,(R Z4138 u84 84)⟩,⟨⟨(R u12 Z765 12),Z6790,(R u12 Z765 12),(R u12 Z765 12)⟩,Z1897,(R u62 (R u57 Z3125 57) 62),(R Z4714 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5508 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1127,(R Z7256 u28 28),Z1127,Z1127⟩,(R u12 Z2246 12),Z3566⟩,⟨⟨(R u7 Z341 7),(R (R Z5864 u115 115) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1392,Z2472,Z3806⟩,⟨⟨(R Z625 u29 29),(R Z6410 u28 28),(R Z625 u29 29),(R Z625 u29 29)⟩,(R Z1656 u128 128),(R u120 Z2908 120),(R Z4363 u124 124)⟩,⟨⟨(R Z806 u76 76),Z6890,(R Z806 u76 76),(R Z806 u76 76)⟩,Z1977,Z3255,(R Z5016 u115 115)⟩⟩,⟨⟨⟨Z141,(R (R Z5645 u115 115) u124 124),Z141,Z141⟩,⟨(R u71 Z1167 71),(R Z7450 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2319,Z3642⟩,⟨⟨(R u1 Z398 1),Z6010,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R u93 Z1498 93) u125 125),(R u57 (R u50 Z2512 50) 57),Z3861⟩,⟨⟨Z679,(R Z6538 u28 28),Z679,Z679⟩,(R u50 Z1732 50),(R u57 Z2946 57),Z4586⟩,⟨⟨(R u65 Z856 65),(R Z6961 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2018 71),Z3353,Z5053⟩⟩,⟨⟨⟨Z268,Z5773,Z268,Z268⟩,⟨Z1222,(R Z7534 u18 18),Z1222,Z1222⟩,(R u62 (R u38 Z2362 38) 62),Z3694⟩,⟨⟨Z484,(R Z6130 u28 28),Z484,Z484⟩,(R Z1579 u29 29),(R Z2741 u54 54),Z3883⟩,⟨⟨(R u7 Z719 7),Z6678,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u116 (R u100 Z1852 100) 116),(R u57 Z3019 57),(R Z4642 u124 124)⟩,⟨⟨(R (R Z966 u84 84) u115 115),Z7079,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,(R u121 Z2115 121),Z3443,Z5243⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5290 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R Z7094 u18 18),Z1023,Z1023⟩,Z2136,Z3451⟩,⟨⟨(R Z296 u102 102),(R Z5788 u124 124),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1235,(R Z7557 u18 18),Z1235,Z1235⟩,Z2401,Z3712⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z6194 u28 28),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,Z1586,Z2757,(R Z3955 u115 115)⟩,⟨⟨(R u71 Z733 71),Z6737,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u100 Z1857 100),(R u57 Z3030 57),(R Z4655 u115 115)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5474 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R Z7205 u18 18) u28 28),(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,Z2194,Z3530⟩,⟨⟨(R u71 Z328 71),Z5822,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1364 u28 28),Z7727,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2443,Z3763⟩,⟨⟨(R u12 Z553 12),(R Z6354 u18 18),(R u12 Z553 12),(R u12 Z553 12)⟩,Z1633,Z2851,(R Z4235 u115 115)⟩,⟨⟨(R u12 Z776 12),(R Z6841 u28 28),(R u12 Z776 12),(R u12 Z776 12)⟩,(R Z1921 u102 102),(R u126 Z3204 126),(R Z4911 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5613,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),(R Z7322 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u12 Z2255 12),Z3579⟩,⟨⟨(R u71 Z362 71),Z5962,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R Z2480 u64 64),Z3824⟩,⟨⟨(R u93 Z635 93),Z6438,(R u93 Z635 93),(R u93 Z635 93)⟩,(R u1 Z1672 1),(R u120 Z2920 120),(R Z4462 u124 124)⟩,⟨⟨Z811,Z6895,Z811,Z811⟩,(R u7 Z1990 7),(R (R Z3260 u125 125) u128 128),(R Z5025 u107 107)⟩⟩,⟨⟨⟨Z194,(R Z5754 u107 107),Z194,Z194⟩,⟨(R u71 Z1175 71),(R Z7498 u18 18),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2336,Z3651⟩,⟨⟨(R u65 Z422 65),(R Z6046 u18 18),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u126 Z1541 126),(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),Z3868⟩,⟨⟨Z692,Z6586,Z692,Z692⟩,Z1782,(R u121 Z2952 121),(R (R Z4603 u107 107) u115 115)⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z7027,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,Z2030,Z3384,(R Z5150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5308 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u93 Z1051 93),(R Z7133 u28 28),(R u93 Z1051 93),(R u93 Z1051 93)⟩,Z2154,Z3456⟩,⟨⟨(R u7 Z306 7),(R Z5798 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z7568 u28 28),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,Z2408,Z3733⟩,⟨⟨(R u12 Z500 12),Z6214,(R u12 Z500 12),(R u12 Z500 12)⟩,(R u93 Z1592 93),(R Z2766 u125 125),(R Z4086 u107 107)⟩,⟨⟨(R u71 Z742 71),Z6753,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u116 (R u100 Z1861 100) 116),(R u57 Z3034 57),Z4670⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5484,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1110,Z7224,Z1110,Z1110⟩,Z2204,Z3545⟩,⟨⟨(R u71 Z332 71),Z5834,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1375,(R Z7743 u28 28),Z1375,Z1375⟩,Z2451,Z3780⟩,⟨⟨(R u12 Z561 12),(R Z6366 u18 18),(R u12 Z561 12),(R u12 Z561 12)⟩,Z1640,(R u120 Z2859 120),Z4330⟩,⟨⟨Z788,Z6878,Z788,Z788⟩,(R u38 Z1928 38),Z3211,Z4956⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5623 u107 107) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z7401 u18 18) u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R (R Z2291 u76 76) u107 107) u124 124),Z3612⟩,⟨⟨(R u71 Z366 71),(R Z5974 u18 18),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u93 Z1476 93),Z2498,Z3837⟩,⟨⟨Z647,Z6502,Z647,Z647⟩,(R u65 Z1698 65),(R u57 Z2939 57),(R Z4556 u107 107)⟩,⟨⟨(R u65 Z840 65),Z6900,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1996 7),Z3326,(R Z5037 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5761,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1196,(R Z7513 u18 18),Z1196,Z1196⟩,(R (R Z2345 u110 110) u125 125),Z3670⟩,⟨⟨(R u65 Z430 65),Z6102,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1559,Z2629,Z3876⟩,⟨⟨(R Z704 u110 110),Z6614,(R Z704 u110 110),(R Z704 u110 110)⟩,Z1791,(R u121 Z2957 121),(R (R Z4615 u107 107) u124 124)⟩,⟨⟨Z926,Z7042,Z926,Z926⟩,(R u120 (R u100 Z2073 100) 120),Z3390,(R (R Z5170 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5464 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1064 93),Z7155,(R u93 Z1064 93),(R u93 Z1064 93)⟩,(R Z2162 u58 58),Z3501⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5809 u107 107) u115 115) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R Z7590 u28 28),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58)⟩,Z2425,Z3739⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z6246,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,Z1598,(R u126 (R u120 Z2800 120) 126),(R Z4115 u124 124)⟩,⟨⟨(R u71 Z749 71),(R Z6779 u18 18),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u100 Z1866 100),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4703 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5501 u115 115) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1121,(R Z7252 u28 28),Z1121,Z1121⟩,Z2242,Z3550⟩,⟨⟨(R u7 Z337 7),(R Z5848 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1389,(R Z7763 u28 28),Z1389,Z1389⟩,Z2458,Z3801⟩,⟨⟨Z599,(R Z6382 u18 18),Z599,Z599⟩,Z1649,(R Z2877 u115 115),(R Z4351 u115 115)⟩,⟨⟨Z800,(R Z6887 u18 18),Z800,Z800⟩,(R (R u38 Z1945 38) u54 54),(R Z3234 u64 64),(R Z4989 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5636 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1161 71),(R Z7413 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2313,Z3616⟩,⟨⟨(R u71 Z370 71),Z5998,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R u93 Z1495 93) u125 125),(R (R Z2506 u110 110) u128 128),Z3858⟩,⟨⟨(R Z676 u30 30),Z6522,(R Z676 u30 30),(R Z676 u30 30)⟩,(R u65 Z1704 65),(R u57 Z2943 57),(R Z4582 u124 124)⟩,⟨⟨(R u65 Z849 65),(R (R Z6949 u18 18) u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2012 71),Z3339,(R Z5047 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5767,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1210,(R (R Z7527 u18 18) u28 28),Z1210,Z1210⟩,(R u62 (R u38 Z2356 38) 62),Z3679⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z6118,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,(R Z1574 u29 29),Z2719,Z3880⟩,⟨⟨(R u7 Z713 7),Z6642,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u100 Z1848 100),(R (R u121 Z2964 121) u125 125),(R Z4630 u115 115)⟩,⟨⟨Z942,(R Z7068 u18 18),Z942,Z942⟩,(R u57 Z2086 57),Z3428,(R (R Z5192 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5469,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1079,Z7198,Z1079,Z1079⟩,(R Z2185 u110 110),Z3519⟩,⟨⟨(R u71 Z322 71),(R (R Z5816 u107 107) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1341,(R Z7594 u28 28),Z1341,Z1341⟩,Z2431,Z3757⟩,⟨⟨(R u12 Z547 12),(R Z6294 u18 18),(R u12 Z547 12),(R u12 Z547 12)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2836,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u12 Z770 12),(R (R Z6796 u18 18) u28 28),(R u12 Z770 12),(R u12 Z770 12)⟩,Z1911,(R u62 (R u57 Z3129 57) 62),(R Z4715 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5608 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1129,Z7258,Z1129,Z1129⟩,Z2248,Z3568⟩,⟨⟨(R u7 Z342 7),(R (R Z5868 u115 115) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1393,(R Z2475 u64 64),Z3808⟩,⟨⟨(R u93 Z628 93),Z6414,(R u93 Z628 93),(R u93 Z628 93)⟩,(R Z1658 u128 128),(R u120 (R u116 Z2910 116) 120),Z4366⟩,⟨⟨(R Z807 u76 76),(R Z6891 u28 28),(R Z807 u76 76),(R Z807 u76 76)⟩,(R u7 Z1981 7),Z3256,Z5017⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z5648 u124 124),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u71 Z1169 71),Z7483,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2320,Z3644⟩,⟨⟨(R u1 Z401 1),Z6014,(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R u93 Z1499 93) u125 125),(R u57 Z2518 57),Z3862⟩,⟨⟨Z680,(R Z6546 u28 28),Z680,Z680⟩,(R u100 Z1740 100),(R u57 Z2947 57),(R Z4590 u107 107)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6976,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u71 Z2019 71),Z3359,(R Z5056 u124 124)⟩⟩,⟨⟨⟨Z287,(R Z5779 u115 115),Z287,Z287⟩,⟨(R u120 Z1223 120),(R Z7536 u18 18),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u62 Z2364 62),Z3696⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z6154,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R u93 Z1580 93),(R Z2743 u54 54),Z3884⟩,⟨⟨(R u7 Z720 7),Z6690,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u100 Z1853 100),(R u57 Z3020 57),(R Z4643 u124 124)⟩,⟨⟨(R (R Z967 u84 84) u115 115),(R Z7082 u18 18),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,(R u121 Z2117 121),Z3445,Z5273⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22160 ok22160)
