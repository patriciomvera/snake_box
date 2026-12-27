import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s29160 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008926169741606923) (lf 90117) (lf 90117)) (node (lf 125905692565637) (lf 1035951066443415604) (lf 125905692565637) (lf 125905692565637)) (node (lf 7181393995) (lf 134700241387542) (lf 7181393995) (lf 7181393995)) (node (lf 2056381) (lf 891803991053746214) (lf 2056381) (lf 2056381))) (node (node (lf 3020136461) (lf 85769021210652) (lf 3020136461) (lf 3020136461)) (node (lf 7449600047) (lf 900825484362317888) (lf 7449600047) (lf 7449600047)) (node (lf 48934106488855) (lf 134701583761450) (lf 48934106488855) (lf 48934106488855)) (lf 3260711)) (node (node (lf 14295474325) (lf 12885770304) (lf 14295474325) (lf 14295474325)) (node (lf 12819325099) (lf 9150611997831264501844) (lf 12819325099) (lf 12819325099)) (node (lf 15369789635) (lf 828750301493461000) (lf 15369789635) (lf 15369789635)) (lf 3359067)) (node (node (lf 10537312397) (lf 8265096202707324796972) (lf 10537312397) (lf 10537312397)) (node (lf 5704851525) (lf 137997836943368) (lf 5704851525) (lf 5704851525)) (node (lf 1949872) (lf 7453340366678639755276) (lf 1949872) (lf 1949872)) (lf 1026906483658555403))) (node (node (node (lf 1335431) (lf 116558702215196) (lf 1335431) (lf 1335431)) (node (lf 126455045701766) (lf 7822284278442500816950) (lf 126455045701766) (lf 126455045701766)) (node (lf 5436465227) (lf 1103486373048336416) (lf 5436465227) (lf 5436465227)) (node (lf 3285391) (lf 1071961177267748926) (lf 3285391) (lf 3285391))) (node (node (lf 81605370723245044590002182) (lf 100067101294636) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 8486484164185122619456) (lf 12282388627) (lf 12282388627)) (node (lf 123709622493385) (lf 16443179088) (lf 123709622493385) (lf 123709622493385)) (lf 3309873)) (node (node (lf 12416376981) (lf 14630469718) (lf 12416376981) (lf 12416376981)) (node (lf 4362592287) (lf 136347495776342) (lf 4362592287) (lf 4362592287)) (node (lf 9003074083391570215076) (lf 7305766411889671651336) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457383)) (node (node (lf 1319071) (lf 8486529189186280128556) (lf 1319071) (lf 1319071)) (node (lf 1026937276696404100) (lf 1103489670241091596) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2056439) (lf 891794097059708948) (lf 2056439) (lf 2056439)) (lf 15301640203))) (node (node (node (lf 11074084997) (lf 954848888547082268) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 981884780365398070) (lf 1417261) (lf 1417261)) (node (lf 6510223377) (lf 1103486373316771876) (lf 6510223377) (lf 6510223377)) (node (lf 3244301) (lf 7453367415764194721854) (lf 3244301) (lf 3244301))) (node (node (lf 3288604689) (lf 704564) (lf 3288604689) (lf 3288604689)) (node (lf 101717107957927) (lf 981894675970048072) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126020867820241098) (lf 1103500669115629636) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3473723)) (node (node (lf 14564139169) (lf 15301689444) (lf 14564139169) (lf 14564139169)) (node (lf 175926223028256) (lf 1117015860944126048) (lf 175926223028256) (lf 175926223028256)) (node (lf 1071983720075411622) (lf 5534689831825006821388) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3391859)) (node (node (lf 15100813471) (lf 105558888153140) (lf 15100813471) (lf 15100813471)) (node (lf 1646665) (lf 1130494775867523092) (lf 1646665) (lf 1646665)) (node (lf 2040053) (lf 7305676353091263610912) (lf 2040053) (lf 2040053)) (lf 119852807651339))) (node (node (node (lf 1368199) (lf 8412580074508629049372) (lf 1368199) (lf 1368199)) (node (lf 130304007577741) (lf 9150449853951027707962) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544308436063486623812) (lf 138001058676774) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3293463) (lf 909835983359918150) (lf 3293463) (lf 3293463))) (node (node (lf 14161191059) (lf 12214681654) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 1117002666804592712) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288977) (lf 16442523728) (lf 6510288977) (lf 6510288977)) (lf 3457357)) (node (node (lf 14698373267) (lf 8043600165833586163756) (lf 14698373267) (lf 14698373267)) (node (lf 5033730115) (lf 1103475376321282056) (lf 5033730115) (lf 5033730115)) (node (lf 1941733) (lf 7453160222693544607756) (lf 1941733) (lf 1941733)) (lf 3473789)) (node (node (lf 11476967587) (lf 1008922871206674484) (lf 11476967587) (lf 11476967587)) (node (lf 57729259970569) (lf 1130491477466808342) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781943) (lf 7305793448880598712356) (lf 16577781943) (lf 16577781943)) (lf 1026926274868150283)))) (node (node (node (node (lf 155659) (lf 1026943867054456843) (lf 155659) (lf 155659)) (node (lf 125355399856260) (lf 125351439925300) (lf 125355399856260) (lf 125355399856260)) (node (lf 14631420107) (lf 134700241584150) (lf 14631420107) (lf 14631420107)) (node (lf 1941725) (lf 882798992432857130) (lf 1941725) (lf 1941725))) (node (node (lf 774704907479523460) (lf 9150566931048665137180) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1369129474381430800) (lf 954868679890862144) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1777753) (lf 1130507971886301232) (lf 1777753) (lf 1777753)) (lf 3195179)) (node (node (lf 1237015) (lf 119860189937736) (lf 1237015) (lf 1237015)) (node (lf 12685107357) (lf 1026940568519524438) (lf 12685107357) (lf 12685107357)) (node (lf 1876069) (lf 738665112659066888) (lf 1876069) (lf 1876069)) (lf 3162463)) (node (node (lf 88521223348365) (lf 9150539918246993887276) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111478853827) (lf 1130484879725854732) (lf 117111478853827) (lf 117111478853827)) (node (lf 974947) (lf 909804095912099852) (lf 974947) (lf 974947)) (lf 425991))) (node (node (node (lf 1597603) (lf 125354795368476) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 8486367065097252634678) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 1130512368859136032) (lf 5302214727) (lf 5302214727)) (node (lf 3449251) (lf 972885284000301124) (lf 3449251) (lf 3449251))) (node (node (lf 1302663) (lf 11543429164) (lf 1302663) (lf 1302663)) (node (lf 1387172460461703204) (lf 1008911876761583680) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14564368585) (lf 16845832296) (lf 14564368585) (lf 14564368585)) (lf 3424565)) (node (node (lf 14563942551) (lf 868438) (lf 14563942551) (lf 14563942551)) (node (lf 106115691405495) (lf 9150593986731289870426) (lf 106115691405495) (lf 106115691405495)) (node (lf 61029942616103) (lf 7305793433487435923464) (lf 61029942616103) (lf 61029942616103)) (lf 3309929)) (node (node (lf 1564831) (lf 1116987273641803820) (lf 1564831) (lf 1564831)) (node (lf 98531217785703672605851654) (lf 134699570298892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056419) (lf 7305631311597431685142) (lf 2056419) (lf 2056419)) (lf 16643981323))) (node (node (node (lf 13221601413) (lf 1116978477548339228) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 100062672371766) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 1103490771363348516) (lf 6107603027) (lf 6107603027)) (node (lf 3211535) (lf 972881979022901310) (lf 3211535) (lf 3211535))) (node (node (lf 10805715085) (lf 15435874356) (lf 10805715085) (lf 10805715085)) (node (lf 135802505339063) (lf 8265123239698251857992) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101305045) (lf 138001997496390) (lf 15101305045) (lf 15101305045)) (lf 3350935)) (node (node (lf 972878685320429716) (lf 864785690750517292) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115691389105) (lf 1103458883646619656) (lf 106115691389105) (lf 106115691389105)) (node (lf 66527500755045) (lf 6272559594774731063308) (lf 66527500755045) (lf 66527500755045)) (lf 3375481)) (node (node (lf 106113677893777) (lf 1035933474257109044) (lf 106113677893777) (lf 106113677893777)) (node (lf 40136939708425) (lf 1103486372243030036) (lf 40136939708425) (lf 40136939708425)) (node (lf 991351) (lf 891813892027105312) (lf 991351) (lf 991351)) (lf 7113965579))) (node (node (node (lf 9740205138888510980100) (lf 8486403079600620503068) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707709976289488486540) (lf 8043735281518988918842) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119311307530437) (lf 1103500667102363686) (lf 119311307530437) (lf 119311307530437)) (node (lf 3490077) (lf 1071965570348154950) (lf 3490077) (lf 3490077))) (node (node (lf 1728659) (lf 12482953274) (lf 1728659) (lf 1728659)) (node (lf 136902151184567) (lf 116555346788436) (lf 136902151184567) (lf 136902151184567)) (node (lf 1585320401054597152) (lf 7305541231908302716936) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3244369)) (node (node (lf 119859250954386) (lf 9150404810258172526636) (lf 119859250954386) (lf 119859250954386)) (node (lf 13624713411) (lf 138001058430984) (lf 13624713411) (lf 13624713411)) (node (lf 7449960551) (lf 7969732107153134878732) (lf 7449960551) (lf 7449960551)) (lf 3383707)) (node (node (lf 12013854883) (lf 1117009263874179124) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745161) (lf 1103475377260806166) (lf 57730333745161) (lf 57730333745161)) (node (lf 1693419988264583256) (lf 891802893152731172) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 109958276907019)))) (node (node (node (node (lf 548883) (lf 125351439925259) (lf 548883) (lf 548883)) (node (lf 56628540137507) (lf 136347495776308) (lf 56628540137507) (lf 56628540137507)) (node (lf 5436432397) (lf 1130493677161185312) (lf 5436432397) (lf 5436432397)) (node (lf 974911) (lf 882806693846089776) (lf 974911) (lf 974911))) (node (node (lf 139275) (lf 9150593952646429409308) (lf 139275) (lf 139275)) (node (lf 105564995944592) (lf 8486457142587358347328) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332287348809) (lf 1130534360165761072) (lf 53332287348809) (lf 53332287348809)) (lf 3375405)) (node (node (lf 84023517546408279781031942) (lf 136352864600136) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 864795044787617948) (lf 1026943867054456918) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 13134604255219359170596) (lf 765686710423339016) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3490145)) (node (node (lf 8117414157133615890572) (lf 1116987273641639980) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 117111478853765) (lf 1130491476795719692) (lf 117111478853765) (lf 117111478853765)) (node (lf 811059) (lf 828753600833699860) (lf 811059) (lf 811059)) (lf 13422362631))) (node (node (node (lf 1409359877) (lf 774704901304713244) (lf 1409359877) (lf 1409359877)) (node (lf 58827831894059) (lf 8265042165009354391606) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731143) (lf 137999447359520) (lf 7449731143) (lf 7449731143)) (node (lf 3178761) (lf 972886383511928902) (lf 3178761) (lf 3178761))) (node (node (lf 1187857) (lf 126455380754476) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 9150620994035402981440) (lf 1499191) (lf 1499191)) (node (lf 16711950553) (lf 1130514569895690302) (lf 16711950553) (lf 16711950553)) (lf 3359031)) (node (node (lf 10805747849) (lf 126458467762266) (lf 10805747849) (lf 10805747849)) (node (lf 864796144299327646) (lf 1035947768177016922) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 131407143526599) (lf 891787498379329544) (lf 131407143526599) (lf 131407143526599)) (lf 3457387)) (node (node (lf 35736342732817) (lf 1116992771199516724) (lf 35736342732817) (lf 35736342732817)) (node (lf 127007083520195) (lf 1103512759985618956) (lf 127007083520195) (lf 127007083520195)) (node (lf 1859763) (lf 7305766419586253045782) (lf 1859763) (lf 1859763)) (lf 94565113888779))) (node (node (node (lf 7231862348606289805445) (lf 7822239228152575868956) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351106279510409228) (lf 8486511180285328752694) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14698586323) (lf 134701180911652) (lf 14698586323) (lf 14698586323)) (node (lf 3326223) (lf 7969885260326791331908) (lf 3326223) (lf 3326223))) (node (node (lf 11879587985) (lf 105565330604086) (lf 11879587985) (lf 11879587985)) (node (lf 105015642841255) (lf 8412724213885960978504) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510305367) (lf 134703731048522) (lf 6510305367) (lf 6510305367)) (lf 3506497)) (node (node (lf 10671595667) (lf 981879282806980652) (lf 10671595667) (lf 10671595667)) (node (lf 106115557105825) (lf 1103464381204840456) (lf 106115557105825) (lf 106115557105825)) (node (lf 1621353597059760200) (lf 7231790286609372577804) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3506553)) (node (node (lf 15100813457) (lf 109956934729780) (lf 15100813457) (lf 15100813457)) (node (lf 57730333745223) (lf 1130512368053829652) (lf 57730333745223) (lf 57730333745223)) (node (lf 974951) (lf 7305793446681575456800) (lf 974951) (lf 974951)) (lf 864793387331960843))) (node (node (node (lf 13490004101) (lf 8265096193911231774748) (lf 13490004101) (lf 13490004101)) (node (lf 3288719399) (lf 1116994970223034426) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834406084) (lf 1130507971483648042) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3244321)) (node (node (lf 29139004465157) (lf 136351925076026) (lf 29139004465157) (lf 29139004465157)) (node (lf 1531963) (lf 8486484175180238897236) (lf 1531963) (lf 1531963)) (node (lf 15101296800) (lf 7305577260705321746440) (lf 15101296800) (lf 15101296800)) (lf 3375445)) (node (node (lf 1279039888305586188) (lf 9150422824656682041388) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161600707) (lf 1103490769484300296) (lf 14161600707) (lf 14161600707)) (node (lf 7449927727) (lf 7305676342096147333132) (lf 7449927727) (lf 7449927727)) (lf 10469212171)) (node (node (lf 8338730055520019054755) (lf 7114244148) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119310502109321) (lf 138001058545686) (lf 119310502109321) (lf 119310502109321)) (node (lf 1121531563521802424) (lf 855785095410728998) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1026937269984591883)))) (node (node (node (node (lf 1204357) (lf 10469408796) (lf 1204357) (lf 1204357)) (node (lf 10847144912193109417990) (lf 8264979114614571089974) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 182524299526156) (lf 1130496975696117792) (lf 182524299526156) (lf 182524299526156)) (node (lf 3195139) (lf 891817192172601406) (lf 3195139) (lf 3195139))) (node (node (lf 385035) (lf 1035913683316555804) (lf 385035) (lf 385035)) (node (lf 3557187603) (lf 1008911876090413120) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769429) (lf 134703463465030) (lf 66526963769429) (lf 66526963769429)) (lf 3178801)) (node (node (lf 100615985488019) (lf 125358553464916) (lf 100615985488019) (lf 100615985488019)) (node (lf 35738356244511) (lf 1035953265466703958) (lf 35738356244511) (lf 35738356244511)) (node (lf 130307497435301) (lf 891813890416492552) (lf 130307497435301) (lf 130307497435301)) (lf 3457381)) (node (node (lf 270367) (lf 8412724198492798189612) (lf 270367) (lf 270367)) (node (lf 954873085387358340) (lf 1130496974353940492) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 2056437) (lf 882786896194338836) (lf 2056437) (lf 2056437)) (lf 704519))) (node (node (node (lf 2483200005) (lf 8486276978811053899804) (lf 2483200005) (lf 2483200005)) (node (lf 11544125602) (lf 8265096208204882935862) (lf 11544125602) (lf 11544125602)) (node (lf 16040714439) (lf 1130534359092019232) (lf 16040714439) (lf 16040714439)) (node (lf 3293449) (lf 111063023288394) (lf 3293449) (lf 3293449))) (node (node (lf 5435957261) (lf 12482723892) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503578662) (lf 8412670170690432434248) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6107586635) (lf 1130534361105285182) (lf 6107586635) (lf 6107586635)) (lf 3522871)) (node (node (lf 14563844233) (lf 126458870415456) (lf 14563844233) (lf 14563844233)) (node (lf 105015844192414) (lf 1026943867457142880) (lf 105015844192414) (lf 105015844192414)) (node (lf 131407143297191) (lf 972852292208951304) (lf 131407143297191) (lf 131407143297191)) (lf 3309935)) (node (node (lf 10625756967207516225552) (lf 1026922976333217844) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8486430125394151096454) (lf 1103469879568367636) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 991349) (lf 82470352060438) (lf 991349) (lf 991349)) (lf 105557411659787))) (node (node (node (lf 319495) (lf 7084387479601361141788) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 864793388808405050) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 1130534359360454692) (lf 14698569875) (lf 14698569875)) (node (lf 3162391) (lf 107759119499332) (lf 3162391) (lf 3162391))) (node (node (lf 5570207763) (lf 119858981978166) (lf 5570207763) (lf 5570207763)) (node (lf 135802505322647) (lf 8486529204579442917448) (lf 135802505322647) (lf 135802505322647)) (node (lf 794655) (lf 134703731245130) (lf 794655) (lf 794655)) (lf 3227975)) (node (node (lf 14698373277) (lf 1116987273641361452) (lf 14698373277) (lf 14698373277)) (node (lf 869299194305052832) (lf 1103472077786349576) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1630363545429098538) (lf 7969660049559096819724) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3375485)) (node (node (lf 2617548835) (lf 109958276907060) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874309) (lf 137998642053140) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798647) (lf 828753601907441700) (lf 7986798647) (lf 7986798647)) (lf 954868679756480523))) (node (node (node (lf 352267) (lf 9150539909450900865052) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 9150611983537613340730) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834291348) (lf 1130514568553513002) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3227941)) (node (node (lf 10537312403) (lf 119859653066816) (lf 10537312403) (lf 10537312403)) (node (lf 172627486793770) (lf 1008922871877861460) (lf 172627486793770) (lf 172627486793770)) (node (lf 6913040483) (lf 828744803935240200) (lf 6913040483) (lf 6913040483)) (lf 3490133)) (node (node (lf 1279039888305586188) (lf 9150449846254446313516) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8338874188302428700867) (lf 137997836746760) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040960177) (lf 909828289194442764) (lf 16040960177) (lf 16040960177)) (lf 864776894657298443)) (node (node (lf 55528894275589) (lf 1035947767908483124) (lf 55528894275589) (lf 55528894275589)) (node (lf 118760746287240) (lf 1103490770423824406) (lf 118760746287240) (lf 118760746287240)) (node (lf 2056379) (lf 101166210482214) (lf 2056379) (lf 2056379)) (lf 123154362794070))))) (node (node (node (node (node (lf 155653) (lf 1026940568519524363) (lf 155653) (lf 155653)) (node (lf 94569074278532) (lf 123152416636980) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979639883) (lf 137998776270870) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007277) (lf 7305703380186586021930) (lf 2007277) (lf 2007277))) (node (node (lf 80999653353768227677749252) (lf 1116978477548617756) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 8265042170506912530496) (lf 1450033) (lf 1450033)) (node (lf 5839151127) (lf 138000118644778) (lf 5839151127) (lf 5839151127)) (lf 3309863)) (node (node (lf 14295408773) (lf 136352327729216) (lf 14295408773) (lf 14295408773)) (node (lf 9224227824150620029098) (lf 9150621005030519259220) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15369789603) (lf 7305631303900850290696) (lf 15369789603) (lf 15369789603)) (lf 3391835)) (node (node (lf 14832345237) (lf 8412670155297269645356) (lf 14832345237) (lf 14832345237)) (node (lf 6778593349) (lf 1130534357481406472) (lf 6778593349) (lf 6778593349)) (node (lf 1933488) (lf 7453376395475658784780) (lf 1933488) (lf 1933488)) (lf 85769020735499))) (node (node (node (lf 1597575) (lf 10469687324) (lf 1597575) (lf 1597575)) (node (lf 1035927981061849222) (lf 864791189785149494) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465223) (lf 1130507970812559392) (lf 5436465223) (lf 5436465223)) (node (lf 3293443) (lf 891820490707484740) (lf 3293443) (lf 3293443))) (node (node (lf 1187975) (lf 105564659515436) (lf 1187975) (lf 1187975)) (node (lf 12550824099) (lf 9150566950839874437184) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930389) (lf 16845832272) (lf 136904298930389) (lf 136904298930389)) (lf 3326257)) (node (node (lf 14563860629) (lf 15033172054) (lf 14563860629) (lf 14563860629)) (node (lf 4228341815) (lf 8412724223781565628506) (lf 4228341815) (lf 4228341815)) (node (lf 1099008066820014244) (lf 855758701360300040) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3539303)) (node (node (lf 10805829783) (lf 1026915280154820652) (lf 10805829783) (lf 10805829783)) (node (lf 1630279) (lf 1103490769752735756) (lf 1630279) (lf 1630279)) (node (lf 2023651) (lf 909808493958610964) (lf 2023651) (lf 2023651)) (lf 15436144742))) (node (node (node (lf 13221568645) (lf 1026906483658752028) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 1008906378532274230) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502259728) (lf 1130507971080994852) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3260685) (lf 891817185193279550) (lf 3260685) (lf 3260685))) (node (node (lf 5436088337) (lf 14630469684) (lf 5436088337) (lf 5436088337)) (node (lf 101717107957911) (lf 1008916274136924232) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305051) (lf 134703328591940) (lf 15101305051) (lf 15101305051)) (lf 3506491)) (node (node (lf 14564139145) (lf 136354743648356) (lf 14564139145) (lf 14564139145)) (node (lf 1441187619047604256) (lf 1117018059967381604) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1108012517094375590) (lf 5903624713299868942348) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3424627)) (node (node (lf 10805813393) (lf 981890277923356724) (lf 10805813393) (lf 10805813393)) (node (lf 44535120453701) (lf 1103475377126588436) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007269) (lf 7305703374689027883040) (lf 2007269) (lf 2007269)) (lf 123151745187851))) (node (node (node (lf 1630343) (lf 8486367050803601473564) (lf 1630343) (lf 1630343)) (node (lf 6936768500368374268044) (lf 900822185827434554) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12544308436063486623764) (lf 1130507971215212582) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3326231) (lf 972886377069412422) (lf 3326231) (lf 3326231))) (node (node (lf 1237139) (lf 136351656640566) (lf 1237139) (lf 1237139)) (node (lf 9076653869361651826838) (lf 981901273039814740) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288929) (lf 138004682096720) (lf 6510288929) (lf 6510288929)) (lf 3490125)) (node (node (lf 102265185861778) (lf 8264961094718503436332) (lf 102265185861778) (lf 102265185861778)) (node (lf 5570601027) (lf 1130496974085505032) (lf 5570601027) (lf 5570601027)) (node (lf 1941677) (lf 7305631306099873546252) (lf 1941677) (lf 1941677)) (lf 3506557)) (node (node (lf 12013838499) (lf 1026937269984591924) (lf 12013838499) (lf 12013838499)) (node (lf 57730333810761) (lf 1103472078725873686) (lf 57730333810761) (lf 57730333810761)) (node (lf 136356019617974) (lf 882795692287361060) (lf 136356019617974) (lf 136356019617974)) (lf 105560230330375)))) (node (node (node (node (lf 286731) (lf 123154362876000) (lf 286731) (lf 286731)) (node (lf 1026915284114751620) (lf 1117018059967332404) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14631395522) (lf 137998776467478) (lf 14631395522) (lf 14631395522)) (node (lf 1941693) (lf 891806190077001770) (lf 1941693) (lf 1941693))) (node (node (lf 85771571798148) (lf 8412724189696705167388) (lf 85771571798148) (lf 85771571798148)) (node (lf 12953460909) (lf 8043735284817523802176) (lf 12953460909) (lf 12953460909)) (node (lf 53332287348821) (lf 1130514568956166192) (lf 53332287348821) (lf 53332287348821)) (lf 3244331)) (node (node (lf 10256632915856606773254) (lf 123158724870216) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953559213) (lf 1035947767908483158) (lf 12953559213) (lf 12953559213)) (node (lf 57731139264549) (lf 828753600028393480) (lf 57731139264549) (lf 57731139264549)) (lf 3244383)) (node (node (lf 103914654638221) (lf 981879282807259180) (lf 103914654638221) (lf 103914654638221)) (node (lf 125907571876035) (lf 1103464381473275916) (lf 125907571876035) (lf 125907571876035)) (node (lf 974931) (lf 7969903243938975268876) (lf 974931) (lf 974931)) (lf 425995))) (node (node (node (lf 873787397950718084) (lf 126454307012636) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 58827026571307) (lf 9150449851752004452406) (lf 58827026571307) (lf 58827026571307)) (node (lf 647243) (lf 1103492970118201376) (lf 647243) (lf 647243)) (node (lf 3514795) (lf 107764488405060) (lf 3514795) (lf 3514795))) (node (node (lf 1695879) (lf 119858310889516) (lf 1695879) (lf 1695879)) (node (lf 1387172460461703188) (lf 9150593972437638709312) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16711885013) (lf 134706147819630) (lf 16711885013) (lf 16711885013)) (lf 3473717)) (node (node (lf 12416376969) (lf 16643981398) (lf 12416376969) (lf 12416376969)) (node (lf 106115691405471) (lf 8486529214475047567450) (lf 106115691405471) (lf 106115691405471)) (node (lf 57731273252903) (lf 882780299124572168) (lf 57731273252903) (lf 57731273252903)) (lf 3359083)) (node (node (lf 12819095703) (lf 900819985864507444) (lf 12819095703) (lf 12819095703)) (node (lf 98531217821732469624815622) (lf 137998105182220) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056403) (lf 828753600967917590) (lf 2056403) (lf 2056403)) (lf 94563771711499))) (node (node (node (lf 11074183301) (lf 6863008536317934354460) (lf 11074183301) (lf 11074183301)) (node (lf 1351106279510458404) (lf 8265123229802647207990) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5704933443) (lf 1130512369127571492) (lf 5704933443) (lf 5704933443)) (node (lf 3244303) (lf 104460584615998) (lf 3244303) (lf 3244303))) (node (node (lf 11879456909) (lf 868404) (lf 11879456909) (lf 11879456909)) (node (lf 101717107859607) (lf 8412697192288196706376) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101304989) (lf 1103500669249847366) (lf 15101304989) (lf 15101304989)) (lf 3375425)) (node (node (lf 972878684649324680) (lf 900814488306352172) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115691389089) (lf 1130480481410842632) (lf 106115691389089) (lf 106115691389089)) (node (lf 57731273498697) (lf 6493920523659648335884) (lf 57731273498697) (lf 57731273498697)) (lf 3408249)) (node (node (lf 123705863938193) (lf 105560230330420) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933703852103) (lf 1130507970007253012) (lf 48933703852103) (lf 48933703852103)) (node (lf 8121147495) (lf 7305766425083811184672) (lf 8121147495) (lf 8121147495)) (lf 136347495333899))) (node (node (node (lf 9740205138888510980100) (lf 9150485866255372320796) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707709974640019669132) (lf 9150539925943575281722) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510599237829) (lf 1130534359494672422) (lf 121510599237829) (lf 121510599237829)) (node (lf 3522845) (lf 118754235842640) (lf 3522845) (lf 3522845))) (node (node (lf 1220629) (lf 123157785346106) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 1117009263874195540) (lf 16711622839) (lf 16711622839)) (node (lf 123709890961569) (lf 5534689829625983565832) (lf 123709890961569) (lf 123709890961569)) (lf 3260753)) (node (node (lf 119859250970770) (lf 7084387488397454164012) (lf 119859250970770) (lf 119859250970770)) (node (lf 14161584323) (lf 1103486371437723656) (lf 14161584323) (lf 14161584323)) (node (lf 7449960527) (lf 828753600296828940) (lf 7449960527) (lf 7449960527)) (lf 3408255)) (node (node (lf 15235080355) (lf 119852807929908) (lf 15235080355) (lf 15235080355)) (node (lf 119310502125765) (lf 1130496975025029142) (lf 119310502125765) (lf 119310502125765)) (node (lf 1693419988130267224) (lf 972867686445547556) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 1117002667811340360)))) (node (node (node (node (lf 548899) (lf 1117018059967332363) (lf 548899) (lf 548899)) (node (lf 10846928735012479320070) (lf 7379535399074901999670) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5033730061) (lf 1103473178908606496) (lf 5033730061) (lf 5033730061)) (node (lf 909375) (lf 7305766433879904206896) (lf 909375) (lf 909375))) (node (node (lf 253969) (lf 8486529180390187106332) (lf 253969) (lf 253969)) (node (lf 1466419) (lf 954868681233039424) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 134702926594110) (lf 66526963769431) (lf 66526963769431)) (lf 3457325)) (node (node (lf 10671546515) (lf 14227783764) (lf 10671546515) (lf 10671546515)) (node (lf 1564735) (lf 1035951066443415638) (lf 1564735) (lf 1564735)) (node (lf 13134604253569890156580) (lf 7305703361494888349704) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3514795)) (node (node (lf 1302559) (lf 8265123224305089069100) (lf 1302559) (lf 1302559)) (node (lf 125907571875973) (lf 1103472078054785036) (lf 125907571875973) (lf 125907571875973)) (node (lf 679987) (lf 909828289731313684) (lf 679987) (lf 679987)) (lf 13422878792))) (node (node (node (lf 2483101701) (lf 7822194192156302082076) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 8486403093894271664182) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 909391) (lf 1103500666699710496) (lf 909391) (lf 909391)) (node (lf 3211529) (lf 108864000032838) (lf 3211529) (lf 3211529))) (node (node (lf 1140957193) (lf 11543593004) (lf 1140957193) (lf 1140957193)) (node (lf 30239992635415) (lf 1116998268758081600) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885001) (lf 138001460625470) (lf 16711885001) (lf 16711885001)) (lf 3408183)) (node (node (lf 12416458901) (lf 14630600794) (lf 12416458901) (lf 12416458901)) (node (lf 105565935583414) (lf 9150621008329054142554) (lf 105565935583414) (lf 105565935583414)) (node (lf 131407143526567) (lf 7969885227341442498568) (lf 131407143526567) (lf 131407143526567)) (lf 3506539)) (node (node (lf 53330676293661) (lf 900822184887795764) (lf 53330676293661) (lf 53330676293661)) (node (lf 127007486189767) (lf 1130534357749841932) (lf 127007486189767) (lf 127007486189767)) (node (lf 1728691) (lf 7969849206241004863510) (lf 1728691) (lf 1728691)) (lf 1116987273641295883))) (node (node (node (lf 1105927) (lf 8412535038512355262492) (lf 1105927) (lf 1105927)) (node (lf 97318390292645) (lf 1008906379203444790) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916739) (lf 1103500666968145956) (lf 14295916739) (lf 14295916739)) (node (lf 3178773) (lf 891820485338775620) (lf 3178773) (lf 3178773))) (node (node (lf 792721505079361672) (lf 109963377180726) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 105015642841239) (lf 8486511190180933402696) (lf 105015642841239) (lf 105015642841239)) (node (lf 794715) (lf 138002265931850) (lf 794715) (lf 794715)) (lf 3522881)) (node (node (lf 12550660253) (lf 1008900880973856812) (lf 12550660253) (lf 12550660253)) (node (lf 106115288670369) (lf 1130485978969063432) (lf 106115288670369) (lf 106115288670369)) (node (lf 61030076604459) (lf 7305577262904345001996) (lf 61030076604459) (lf 61030076604459)) (lf 3539321)) (node (node (lf 15101075617) (lf 1008916274136809524) (lf 15101075617) (lf 15101075617)) (node (lf 48933166964745) (lf 1103492969312894996) (lf 48933166964745) (lf 48933166964745)) (node (lf 974935) (lf 891800692518862880) (lf 974935) (lf 974935)) (lf 102260353220619))) (node (node (node (lf 13490069641) (lf 8412670146501176623132) (lf 13490069641) (lf 13490069641)) (node (lf 4228259887) (lf 8265123232001670463546) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834406036) (lf 1103489672254357546) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3277089)) (node (node (lf 46731190509573) (lf 109964048269376) (lf 46731190509573) (lf 46731190509573)) (node (lf 34638576115755) (lf 9150566961834990714964) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101264032) (lf 666607517010395144) (lf 15101264032) (lf 15101264032)) (lf 3391829)) (node (node (lf 156132798865428) (lf 8043645201829859950636) (lf 156132798865428) (lf 156132798865428)) (node (lf 15235342531) (lf 1130512367248523272) (lf 15235342531) (lf 15235342531)) (node (lf 13503516619794991923246) (lf 7453250294686092181516) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 85770967089180)) (node (node (lf 1351717) (lf 136347495612468) (lf 1351717) (lf 1351717)) (node (lf 118760746303684) (lf 1103486372377247766) (lf 118760746303684) (lf 118760746303684)) (node (lf 1121531563521802424) (lf 882806693175001126) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 116555346771979)))) (node (node (node (node (lf 1335429) (lf 100066027552796) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 8486340043499488362550) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 182523896823820) (lf 1130500274231050272) (lf 182523896823820) (lf 182523896823820)) (node (lf 3227907) (lf 909831590682116158) (lf 3227907) (lf 3227907))) (node (node (lf 385055) (lf 9150620974244193681436) (lf 385055) (lf 385055)) (node (lf 3959873587) (lf 1035933474257289280) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865737) (lf 138001998348358) (lf 66526426865737) (lf 66526426865737)) (lf 3211569)) (node (node (lf 819742003734659206) (lf 126458065109076) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362592315) (lf 125351439925334) (lf 4362592315) (lf 4362592315)) (node (lf 1099008066820260036) (lf 101164197216264) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3506533)) (node (node (lf 4228112407) (lf 8486511174787770613804) (lf 4228112407) (lf 4228112407)) (node (lf 1026930679425286276) (lf 134702523580428) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2007267) (lf 882786897804951572) (lf 2007267) (lf 2007267)) (lf 1106006))) (node (node (node (lf 4630814725) (lf 774704904928591900) (lf 4630814725) (lf 4630814725)) (node (lf 12483657899) (lf 8412670160794827784246) (lf 12483657899) (lf 12483657899)) (node (lf 130855776895174) (lf 1103475378200330276) (lf 130855776895174) (lf 130855776895174)) (node (lf 3326217) (lf 118759604551760) (lf 3326217) (lf 3326217))) (node (node (lf 2214731785) (lf 12885426228) (lf 2214731785) (lf 2214731785)) (node (lf 11437512784544503578646) (lf 8486457146985404858440) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 190221619183690) (lf 1103490773510832196) (lf 190221619183690) (lf 190221619183690)) (lf 3359035)) (node (node (lf 14564139157) (lf 15033253984) (lf 14564139157) (lf 14564139157)) (node (lf 1581121) (lf 9150612004428334268512) (lf 1581121) (lf 1581121)) (node (lf 135805189808295) (lf 74773770665992) (lf 135805189808295) (lf 135805189808295)) (lf 3342703)) (node (node (lf 10805829789) (lf 1116994970222805044) (lf 10805829789) (lf 10805829789)) (node (lf 1035937878814244998) (lf 1130491477332590612) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 958565) (lf 7305649331493499338784) (lf 958565) (lf 958565)) (lf 109955995041803))) (node (node (node (lf 581639) (lf 8043618171436002656284) (lf 581639) (lf 581639)) (node (lf 103915728511141) (lf 8043645209526441345082) (lf 103915728511141) (lf 103915728511141)) (node (lf 981901281160872082) (lf 1130496976098770982) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3211543) (lf 1071964470836330564) (lf 3211543) (lf 3211543))) (node (node (lf 5570224147) (lf 123157516910646) (lf 5570224147) (lf 5570224147)) (node (lf 7010591510958326464662) (lf 1026930673317609544) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 745559) (lf 1130534361910591562) (lf 745559) (lf 745559)) (lf 3260743)) (node (node (lf 12550660243) (lf 7379517379178834346028) (lf 12550660243) (lf 12550660243)) (node (lf 869298094524989600) (lf 1130493675550572552) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1630363545428901930) (lf 666609717644263436) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3391869)) (node (node (lf 2885984291) (lf 1117002666804314164) (lf 2885984291) (lf 2885984291)) (node (lf 44535120437257) (lf 1103500665894404116) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986667575) (lf 7231889378995314442276) (lf 7986667575) (lf 7986667575)) (lf 105558888153099))) (node (node (node (lf 614411) (lf 981870486714236956) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 9150620990736868098106) (lf 7449468971) (lf 7449468971)) (node (lf 48934106587159) (lf 138000118448170) (lf 48934106587159) (lf 48934106587159)) (lf 3162407)) (node (node (lf 14295408787) (lf 123158187999296) (lf 14295408787) (lf 14295408787)) (node (lf 172627285393450) (lf 9150593983432754987092) (lf 172627285393450) (lf 172627285393450)) (node (lf 7181475939) (lf 7305586267904576503816) (lf 7181475939) (lf 7181475939)) (lf 3539285)) (node (node (lf 10805813397) (lf 8043681230626878980140) (lf 10805813397) (lf 10805813397)) (node (lf 1613893) (lf 1103500665089097736) (lf 1613893) (lf 1613893)) (node (lf 1949932) (lf 101164465651724) (lf 1949932) (lf 1949932)) (lf 85767678558219)) (node (node (lf 10773132750418740527108) (lf 119853881704500) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1663051) (lf 1130512368188047382) (lf 1663051) (lf 1663051)) (node (lf 3113076) (lf 972878685722574886) (lf 3113076) (lf 3113076)) (lf 123151745466379))))) (node (node (node (node (node (lf 286725) (lf 119853881704459) (lf 286725) (lf 286725)) (node (lf 125355869642914) (lf 1117015860944044084) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829979607107) (lf 1103500666028621846) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007261) (lf 855785095679164458) (lf 2007261) (lf 2007261))) (node (node (lf 95118293082253) (lf 8265123215508996046876) (lf 95118293082253) (lf 95118293082253)) (node (lf 11215908654132681342992) (lf 8486403099391829803072) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839052823) (lf 1103512761998884906) (lf 5839052823) (lf 5839052823)) (lf 3326247)) (node (node (lf 117108525670533) (lf 116561655005256) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953559227) (lf 1117009263874359380) (lf 12953559227) (lf 12953559227)) (node (lf 15504007363) (lf 720650712538939400) (lf 15504007363) (lf 15504007363)) (lf 3473755)) (node (node (lf 12684861581) (lf 8486457131592242069548) (lf 12684861581) (lf 12684861581)) (node (lf 55531042054213) (lf 666609718516678668) (lf 55531042054213) (lf 55531042054213)) (node (lf 958563) (lf 891789697402585100) (lf 958563) (lf 958563)) (lf 1116978477548142603))) (node (node (node (lf 1335443) (lf 119857237147676) (lf 1335443) (lf 1335443)) (node (lf 126456052375686) (lf 8043645207327418089526) (lf 126456052375686) (lf 126456052375686)) (node (lf 663631) (lf 1103489671583268896) (lf 663631) (lf 663631)) (node (lf 3318163) (lf 909834889216999492) (lf 3318163) (lf 3318163))) (node (node (lf 1302673) (lf 109962706092076) (lf 1302673) (lf 1302673)) (node (lf 12550824083) (lf 8412724209487914467392) (lf 12550824083) (lf 12550824083)) (node (lf 15101272277) (lf 134704671424600) (lf 15101272277) (lf 15101272277)) (lf 3375413)) (node (node (lf 10805764233) (lf 15301640278) (lf 10805764233) (lf 10805764233)) (node (lf 4228341807) (lf 8486511200076538052698) (lf 4228341807) (lf 4228341807)) (node (lf 1892455) (lf 7969849198544423469064) (lf 1892455) (lf 1892455)) (lf 3211625)) (node (node (lf 12819112095) (lf 9150611975841031946284) (lf 12819112095) (lf 12819112095)) (node (lf 56630687899719) (lf 1103492968776024076) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023635) (lf 972858889278717972) (lf 2023635) (lf 2023635)) (lf 15435874315))) (node (node (node (lf 10000375941) (lf 1035913683047710748) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 1026920777310191670) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 1103489671851704356) (lf 1728595) (lf 1728595)) (node (lf 3293453) (lf 7969885257028256448574) (lf 3293453) (lf 3293453))) (node (node (lf 5436219409) (lf 15033172020) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091751) (lf 109958277021768) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853205) (lf 1130514570432561222) (lf 14832853205) (lf 14832853205)) (lf 3522875)) (node (node (lf 828750302433935496) (lf 136354877866086) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1441187619047604256) (lf 137997837049864) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1108016365720617126) (lf 6051198665889813790732) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3506547)) (node (node (lf 12953329821) (lf 1008911876090232884) (lf 12953329821) (lf 12953329821)) (node (lf 48933166964805) (lf 1130496974890811412) (lf 48933166964805) (lf 48933166964805)) (node (lf 2007253) (lf 855785095008075808) (lf 2007253) (lf 2007253)) (lf 125351036878855))) (node (node (node (lf 1122313) (lf 9150449837458353291292) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486564) (lf 8043681238323460374586) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12544308434414017740820) (lf 1130512369261789222) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3440925) (lf 108858631127110) (lf 3440925) (lf 3440925))) (node (node (lf 12013723795) (lf 105565599039546) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 1008922871206690900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510223393) (lf 134704670769240) (lf 6510223393) (lf 6510223393)) (lf 3539277)) (node (node (lf 119857371906194) (lf 8412535047308448284716) (lf 119857371906194) (lf 119857371906194)) (node (lf 5033746499) (lf 1130500272620437512) (lf 5033746499) (lf 5033746499)) (node (lf 15906676909) (lf 7453205258689818394636) (lf 15906676909) (lf 15906676909)) (lf 3539325)) (node (node (lf 15235063971) (lf 1035944469373550644) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852041) (lf 1103473178237517846) (lf 48933703852041) (lf 48933703852041)) (node (lf 2039929) (lf 8781532974780047196196) (lf 2039929) (lf 2039929)) (lf 1116998268757737483)))) (node (node (node (node (lf 548875) (lf 123152416636939) (lf 548875) (lf 548875)) (node (lf 125355869642884) (lf 126450951569460) (lf 125355869642884) (lf 125355869642884)) (node (lf 119860593516738) (lf 1130534358420930582) (lf 119860593516738) (lf 119860593516738)) (node (lf 1810621) (lf 891806191687614506) (lf 1810621) (lf 1810621))) (node (node (lf 94567664820356) (lf 8486511165991677591580) (lf 94567664820356) (lf 94567664820356)) (node (lf 11879686289) (lf 8265096213702441074752) (lf 11879686289) (lf 11879686289)) (node (lf 48934106603593) (lf 138000521101360) (lf 48934106603593) (lf 48934106603593)) (lf 3309867)) (node (node (lf 10256777031044682629126) (lf 125357748158536) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953559197) (lf 119853881704534) (lf 12953559197) (lf 12953559197)) (node (lf 57731139018789) (lf 7305658325498614562824) (lf 57731139018789) (lf 57731139018789)) (lf 3318163)) (node (node (lf 121506840682637) (lf 1008900880974135340) (lf 121506840682637) (lf 121506840682637)) (node (lf 125908377182403) (lf 1130485979237498892) (lf 125908377182403) (lf 125908377182403)) (node (lf 974899) (lf 8781559983183671934988) (lf 974899) (lf 974899)) (lf 12214255627))) (node (node (node (lf 1089541) (lf 10469851164) (lf 1089541) (lf 1089541)) (node (lf 58826892337187) (lf 900819986804178998) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449731147) (lf 1130514567882424352) (lf 7449731147) (lf 7449731147)) (node (lf 3547567) (lf 909835988728627270) (lf 3547567) (lf 3547567))) (node (node (lf 1695903) (lf 123156845821996) (lf 1695903) (lf 1695903)) (node (lf 11363716796102272647188) (lf 1026926275271098432) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136904298930377) (lf 138004682702958) (lf 136904298930377) (lf 136904298930377)) (lf 3506485)) (node (node (lf 14563860617) (lf 123159932829786) (lf 14563860617) (lf 14563860617)) (node (lf 106115691372703) (lf 1026940568922259546) (lf 106115691372703) (lf 106115691372703)) (node (lf 61029808136231) (lf 7969876220142187741192) (lf 61029808136231) (lf 61029808136231)) (lf 3391851)) (node (node (lf 1318945) (lf 954863182198259764) (lf 1318945) (lf 1318945)) (node (lf 98531217821735768226848774) (lf 1103500665357533196) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056371) (lf 882806692101259286) (lf 2056371) (lf 2056371)) (lf 1008900880973791243))) (node (node (node (lf 13221666949) (lf 7084369465202851627036) (lf 13221666949) (lf 13221666949)) (node (lf 1351106279510458380) (lf 8412697182392592056374) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5704933395) (lf 1103492970386636836) (lf 5704933395) (lf 5704933395)) (node (lf 3260687) (lf 7453376426261984362564) (lf 3260687) (lf 3260687))) (node (node (lf 10805715081) (lf 16643981364) (lf 10805715081) (lf 10805715081)) (node (lf 135802102669479) (lf 981894677043822664) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832803997) (lf 134703462809670) (lf 14832803997) (lf 14832803997)) (lf 3408193)) (node (node (lf 972878685320429704) (lf 954857684640104492) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115691323553) (lf 1103463281693196296) (lf 106115691323553) (lf 106115691323553)) (node (lf 66527500755017) (lf 828743704692031500) (lf 66527500755017) (lf 66527500755017)) (lf 3424633)) (node (node (lf 123708011454621) (lf 1116998268757737524) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729796874311) (lf 1103489670777962516) (lf 57729796874311) (lf 57729796874311)) (node (lf 8121147479) (lf 855771895499833376) (lf 8121147479) (lf 8121147479)) (lf 900819985864507399))) (node (node (node (lf 1188989884648439812) (lf 954848888681562140) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8707709976289488437388) (lf 981886979388653626) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311307415701) (lf 1130500274902138922) (lf 119311307415701) (lf 119311307415701)) (lf 3178785)) (node (node (lf 29139004465171) (lf 125356808634426) (lf 29139004465171) (lf 29139004465171)) (node (lf 16711688377) (lf 8265123246295321624660) (lf 16711688377) (lf 16711688377)) (node (lf 15101296856) (lf 828743704423596040) (lf 15101296856) (lf 15101296856)) (lf 3293521)) (node (node (lf 1286173) (lf 8043618180232095678508) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 1130507969201946632) (lf 15235326147) (lf 15235326147)) (node (lf 7449960495) (lf 7453232280287582666764) (lf 7449960495) (lf 7449960495)) (lf 3441023)) (node (node (lf 12013887651) (lf 123151745466420) (lf 12013887651) (lf 12013887651)) (node (lf 110514274869385) (lf 1130500273559961622) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905708437720) (lf 828755801064947750) (lf 136905708437720) (lf 136905708437720)) (lf 116557292945492)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347495776267) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 837769592020877366) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436383245) (lf 1130494776672829472) (lf 5436383245) (lf 5436383245)) (node (lf 210014640652350) (lf 891809488611885104) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 647185) (lf 1026906484061798428) (lf 647185) (lf 647185)) (node (lf 3691421747) (lf 9150539929242110165056) (lf 3691421747) (lf 3691421747)) (node (lf 66526426882121) (lf 138001461477438) (lf 66526426882121) (lf 66526426882121)) (lf 3506477)) (node (node (lf 12282159251) (lf 119860995244116) (lf 12282159251) (lf 12282159251)) (node (lf 35738356244535) (lf 123152416637014) (lf 35738356244535) (lf 35738356244535)) (node (lf 13134604255219358924836) (lf 855785093397463048) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3391845)) (node (node (lf 2214846487) (lf 8486484153190006341676) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182341) (lf 1130494775330652172) (lf 125908377182341) (lf 125908377182341)) (node (lf 13651122103079349665842) (lf 7305793440084505690132) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 13422362635))) (node (node (node (lf 4630585349) (lf 774704903586414620) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 900819988146356278) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 1130522264463933472) (lf 13893198023) (lf 13893198023)) (node (lf 3227913) (lf 111063023091786) (lf 3227913) (lf 3227913))) (node (node (lf 2214731789) (lf 136350985551916) (lf 2214731789) (lf 2214731789)) (node (lf 34638307581975) (lf 954873077937373256) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454554312) (lf 1103500668712976446) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3424567)) (node (node (lf 14563942549) (lf 136354072559706) (lf 14563942549) (lf 14563942549)) (node (lf 105565935583390) (lf 1117012562409242714) (lf 105565935583390) (lf 105565935583390)) (node (lf 127008828350631) (lf 891787499989942280) (lf 127008828350631) (lf 127008828350631)) (lf 3539307)) (node (node (lf 10625612834976808796176) (lf 102260353220660) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 127007486173379) (lf 1103464382010146836) (lf 127007486173379) (lf 127007486173379)) (node (lf 9224480056518695862450) (lf 891795194960723990) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 100059182432267))) (node (node (node (lf 73735) (lf 8486322014807327686684) (lf 73735) (lf 73735)) (node (lf 103915728511147) (lf 9150593966940080570422) (lf 103915728511147) (lf 103915728511147)) (node (lf 14295916691) (lf 1130522264732368932) (lf 14295916691) (lf 14295916691)) (node (lf 3195157) (lf 909834883848290372) (lf 3195157) (lf 3195157))) (node (node (lf 1204243) (lf 116560447045686) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 1008916274808094792) (lf 100617327796375) (lf 100617327796375)) (node (lf 794711) (lf 1103500669518282826) (lf 794711) (lf 794711)) (lf 3547567)) (node (node (lf 12550643859) (lf 1026915279751774252) (lf 12550643859) (lf 12550643859)) (node (lf 869299194305118384) (lf 1103469878763061256) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 58830516477995) (lf 7453151215494289850380) (lf 58830516477995) (lf 58830516477995)) (lf 3187075)) (node (node (lf 8265006124671624773776) (lf 1026930672914726964) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 57729259986953) (lf 1130514567077117972) (lf 57729259986953) (lf 57729259986953)) (node (lf 974903) (lf 891800694129475616) (lf 974903) (lf 974903)) (lf 1026922976333217803))) (node (node (node (lf 900799099506311300) (lf 8486457122796149047324) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449485359) (lf 8412724206189379584058) (lf 7449485359) (lf 7449485359)) (node (lf 9002984002601856041108) (lf 1103490771766001706) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3326241)) (node (node (lf 46732801187861) (lf 116561118134336) (lf 46732801187861) (lf 46732801187861)) (node (lf 1414164371814629418) (lf 8412724220483030745172) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123709823844512) (lf 7969660047360073564168) (lf 123709823844512) (lf 123709823844512)) (lf 3424597)) (node (node (lf 156132798865420) (lf 8412580083304722071596) (lf 156132798865420) (lf 156132798865420)) (node (lf 14161633475) (lf 1130514566271811592) (lf 14161633475) (lf 14161633475)) (node (lf 16040911055) (lf 855785093665898508) (lf 16040911055) (lf 16040911055)) (lf 85765396856843)) (node (node (lf 55528894275619) (lf 1008926169741606964) (lf 55528894275619) (lf 55528894275619)) (node (lf 110514207752328) (lf 1130507970141470742) (lf 110514207752328) (lf 110514207752328)) (node (lf 136905573990584) (lf 891813892429758502) (lf 136905573990584) (lf 136905573990584)) (lf 1117009263874179083)))) (node (node (node (node (lf 1597573) (lf 105563585773596) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 9150422830154240180278) (lf 127005875298467) (lf 127005875298467)) (node (lf 182524299477004) (lf 134702523744288) (lf 182524299477004) (lf 182524299477004)) (node (lf 3252619) (lf 104465953325118) (lf 3252619) (lf 3252619))) (node (node (lf 647199) (lf 1116978477548781596) (lf 647199) (lf 647199)) (node (lf 12550856883) (lf 105560230510656) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769417) (lf 134703731900490) (lf 66526963769417) (lf 66526963769417)) (lf 3244337)) (node (node (lf 10805764245) (lf 14227947604) (lf 10805764245) (lf 10805764245)) (node (lf 35738356211759) (lf 1117018059967332438) (lf 35738356211759) (lf 35738356211759)) (node (lf 1099008066820260004) (lf 972878683709308936) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3539301)) (node (node (lf 253975) (lf 1008900881645305900) (lf 253975) (lf 253975)) (node (lf 8412670170696942895236) (lf 1103486371706159116) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2007251) (lf 891794095449096212) (lf 2007251) (lf 2007251)) (lf 15033491552))) (node (node (node (lf 9463472261) (lf 9150359765465805717532) (lf 9463472261) (lf 9463472261)) (node (lf 102266125508770) (lf 954863183674900534) (lf 102266125508770) (lf 102266125508770)) (node (lf 6510223439) (lf 1130496975964553252) (lf 6510223439) (lf 6510223439)) (node (lf 3178765) (lf 12348883024) (lf 3178765) (lf 3178765))) (node (node (lf 3288473609) (lf 13422362676) (lf 3288473609) (lf 3288473609)) (node (lf 11437512780695877238806) (lf 954873079279550536) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832853195) (lf 1103492972534120516) (lf 14832853195) (lf 14832853195)) (lf 3391803)) (node (node (lf 12416458889) (lf 136354475212896) (lf 12416458889) (lf 12416458889)) (node (lf 35738356162593) (lf 1035951066711900256) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720846534) (lf 972852293282758664) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3482023)) (node (node (lf 123705863954589) (lf 900825483422728244) (lf 123705863954589) (lf 123705863954589)) (node (lf 1035941177416278150) (lf 1103472078591655956) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 958549) (lf 828753601639006240) (lf 958549) (lf 958549)) (lf 116553870114827))) (node (node (node (lf 1122439) (lf 9150422815860589019164) (lf 1122439) (lf 1122439)) (node (lf 97318390243469) (lf 8265006138411358617658) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 1130500274633703462) (lf 1744981) (lf 1744981)) (node (lf 3227927) (lf 972885278631592004) (lf 3227927) (lf 3227927))) (node (node (lf 1220755) (lf 125356540198966) (lf 1220755) (lf 1220755)) (node (lf 9076653869361651925158) (lf 9150611991234194735176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12913153246644708950046) (lf 134704670638160) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3293511)) (node (node (lf 14698143891) (lf 7822239236948668891180) (lf 14698143891) (lf 14698143891)) (node (lf 1597507) (lf 1103473177297993736) (lf 1597507) (lf 1597507)) (node (lf 1630361895557480490) (lf 8781316788803793485836) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3416479)) (node (node (lf 2886000675) (lf 116554004594740) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745221) (lf 134700107366420) (lf 57730333745221) (lf 57730333745221)) (node (lf 16712130791) (lf 855785095276511268) (lf 16712130791) (lf 16712130791)) (lf 981890277923356683))) (node (node (node (lf 1155085) (lf 1008892084881113116) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 1116994970223198266) (lf 4228243495) (lf 4228243495)) (node (lf 5973401671) (lf 1103500667370799146) (lf 5973401671) (lf 5973401671)) (lf 3211559)) (node (node (lf 117108525670547) (lf 125357211287616) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819341499) (lf 8486529211176512684116) (lf 12819341499) (lf 12819341499)) (node (lf 7181492323) (lf 675614716265152520) (lf 7181492323) (lf 7181492323)) (lf 3227993)) (node (node (lf 10805813389) (lf 8265042159511796252716) (lf 10805813389) (lf 10805813389)) (node (lf 4899512387) (lf 1130522262853320712) (lf 4899512387) (lf 4899512387)) (node (lf 15973843120) (lf 972878683977744396) (lf 15973843120) (lf 15973843120)) (lf 981870486713761803)) (node (node (lf 10773348923200854310916) (lf 1117012562409111604) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7181295691) (lf 1103492969447112726) (lf 7181295691) (lf 7181295691)) (node (lf 2056429) (lf 101166210678822) (lf 2056429) (lf 2056429)) (lf 7114244107))))) (node (node (node (node (node (lf 548869) (lf 1117012562409111563) (lf 548869) (lf 548869)) (node (lf 1026915284114751620) (lf 1035953265466703924) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13826089154) (lf 1130522263792844822) (lf 13826089154) (lf 13826089154)) (node (lf 2007229) (lf 8781505956480817807402) (lf 2007229) (lf 2007229))) (node (node (lf 95118293049477) (lf 8412697168098940895260) (lf 95118293049477) (lf 95118293049477)) (node (lf 1369121227842879504) (lf 9150485886046581620800) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 7986667543) (lf 1130534359763107882) (lf 7986667543) (lf 7986667543)) (lf 3162411)) (node (node (lf 954848892909928580) (lf 13422477384) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12685107373) (lf 1008926169741606998) (lf 12685107373) (lf 12685107373)) (node (lf 15504007331) (lf 720650714149552136) (lf 15504007331) (lf 15504007331)) (lf 3490139)) (node (node (lf 14832345229) (lf 954857686116761644) (lf 14832345229) (lf 14832345229)) (node (lf 6778691653) (lf 1103463281961631756) (lf 6778691653) (lf 6778691653)) (node (lf 958547) (lf 891789699013197836) (lf 958547) (lf 958547)) (lf 11543085067))) (node (node (node (lf 1597587) (lf 123155772080156) (lf 1597587) (lf 1597587)) (node (lf 1035927981061849222) (lf 8265006136212335362102) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449747535) (lf 1103490771094913056) (lf 7449747535) (lf 7449747535)) (node (lf 3350935) (lf 107764488208452) (lf 3350935) (lf 3350935))) (node (node (lf 1695889) (lf 116559775957036) (lf 1695889) (lf 1695889)) (node (lf 837769598262853778) (lf 8486511185782886891584) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 136903762026697) (lf 16443179112) (lf 136903762026697) (lf 136903762026697)) (lf 3391797)) (node (node (lf 12416458903) (lf 15435874390) (lf 12416458903) (lf 12416458903)) (node (lf 96111964126363120197550110) (lf 1008926170412744794) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029942616135) (lf 855758702970912776) (lf 61029942616135) (lf 61029942616135)) (lf 3228009)) (node (node (lf 1302679) (lf 1035922479409578028) (lf 1302679) (lf 1302679)) (node (lf 98530627489893313900199942) (lf 1130514566540247052) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023603) (lf 81370840432660) (lf 2023603) (lf 2023603)) (lf 868363))) (node (node (node (lf 11074117765) (lf 85769020932124) (lf 11074117765) (lf 11074117765)) (node (lf 24741897609229) (lf 1035927976699150390) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 1130511269615927332) (lf 5839167571) (lf 5839167571)) (node (lf 3162383) (lf 891817186803892286) (lf 3162383) (lf 3162383))) (node (node (lf 9731940489) (lf 15301640244) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091735) (lf 1117002666804428872) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853149) (lf 134703462613062) (lf 14832853149) (lf 14832853149)) (lf 3309887)) (node (node (lf 972865490509791368) (lf 16643981418) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 175926222913568) (lf 138001460928574) (lf 175926222913568) (lf 175926222913568)) (node (lf 9076870067985174806694) (lf 6124985642184786214924) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3252619)) (node (node (lf 15100813469) (lf 1026926274868150324) (lf 15100813469) (lf 15100813469)) (node (lf 57729259987013) (lf 134702523645972) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023543) (lf 882806692772347936) (lf 2023543) (lf 2023543)) (lf 125351036878859))) (node (node (node (lf 1188959098322862084) (lf 8265042150715703230492) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8707655931444491223180) (lf 9150485882748046737466) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12544308436063486509076) (lf 1130514568285077542) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3473693) (lf 972886378143219782) (lf 3473693) (lf 3473693))) (node (node (lf 14161207443) (lf 109963645616186) (lf 14161207443) (lf 14161207443)) (node (lf 12953526455) (lf 1026937269984608340) (lf 12953526455) (lf 12953526455)) (node (lf 53332287299617) (lf 5460866824533992112136) (lf 53332287299617) (lf 53332287299617)) (lf 3178833)) (node (node (lf 119859250970780) (lf 8486322023603420708908) (lf 119859250970780) (lf 119859250970780)) (node (lf 13356277955) (lf 134702523547656) (lf 13356277955) (lf 13356277955)) (node (lf 1957999) (lf 828752500785184780) (lf 1957999) (lf 1957999)) (lf 3359103)) (node (node (lf 11476983971) (lf 116555346772020) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874249) (lf 1130494776001740822) (lf 57729796874249) (lf 57729796874249)) (node (lf 1693419988264583272) (lf 891802891542118436) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1008916274136809483)))) (node (node (node (node (lf 286739) (lf 1117015860944044043) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 1117019159478976564) (lf 1368103) (lf 1368103)) (node (lf 5436432453) (lf 1103472079396962336) (lf 5436432453) (lf 5436432453)) (node (lf 1126034063100707004) (lf 855785096081817648) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 94568470126724) (lf 1008892085552283676) (lf 94568470126724) (lf 94568470126724)) (node (lf 12953460881) (lf 8412670166292385923136) (lf 12953460881) (lf 12953460881)) (node (lf 66526426882133) (lf 1130522265537675312) (lf 66526426882133) (lf 66526426882133)) (lf 3326251)) (node (node (lf 10256777044239291965446) (lf 126457259802696) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12684992669) (lf 1117012562409111638) (lf 12684992669) (lf 12684992669)) (node (lf 13134604255219359170628) (lf 7305676339897124077576) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3342687)) (node (node (lf 121506572181645) (lf 94565114232876) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377215173) (lf 1103469879031496716) (lf 125908377215173) (lf 125908377215173)) (node (lf 811091) (lf 972854492306014220) (lf 811091) (lf 811091)) (lf 12885426187))) (node (node (node (lf 872488965) (lf 136349911810076) (lf 872488965) (lf 872488965)) (node (lf 58827831877675) (lf 8043681236124437119030) (lf 58827831877675) (lf 58827831877675)) (node (lf 647239) (lf 134700912476192) (lf 647239) (lf 647239)) (node (lf 3383707) (lf 108863999836230) (lf 3383707) (lf 3383707))) (node (node (lf 113260302041222) (lf 125355869110316) (lf 113260302041222) (lf 113260302041222)) (node (lf 1387172460461588500) (lf 9150611986836148224064) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101272265) (lf 1130512370872401982) (lf 15101272265) (lf 15101272265)) (lf 3522869)) (node (node (lf 14564139159) (lf 125358956118106) (lf 14564139159) (lf 14564139159)) (node (lf 105015911309471) (lf 9150612001129799385178) (lf 105015911309471) (lf 105015911309471)) (node (lf 108203214755541699262988326) (lf 882780300735184904) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3441003)) (node (node (lf 35736342749213) (lf 1026920777309929524) (lf 35736342749213) (lf 35736342749213)) (node (lf 98531217821735768159698950) (lf 134699570495500) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859795) (lf 972878684648833046) (lf 1859795) (lf 1859795)) (lf 1035922479140667399))) (node (node (node (lf 13221798021) (lf 7379517370382741323804) (lf 13221798021) (lf 13221798021)) (node (lf 1351104630041640972) (lf 9150566945342316298294) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6107619411) (lf 1130514568150859812) (lf 6107619411) (lf 6107619411)) (node (lf 3293455) (lf 891820483728162884) (lf 3293455) (lf 3293455))) (node (node (lf 11879456905) (lf 102266795671606) (lf 11879456905) (lf 11879456905)) (node (lf 135802102669463) (lf 9150566955237920948296) (lf 135802102669463) (lf 135802102669463)) (node (lf 1008927827197329564) (lf 1130534361642156102) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3440961)) (node (node (lf 972878685320413320) (lf 94563771777068) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115557171377) (lf 1130484879457419272) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500738633) (lf 7010429357724455305228) (lf 66527500738633) (lf 66527500738633)) (lf 3449251)) (node (node (lf 12953329809) (lf 954873077803057204) (lf 12953329809) (lf 12953329809)) (node (lf 44535120453641) (lf 1103490770289606676) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121147447) (lf 7969849211738563002400) (lf 8121147447) (lf 8121147447)) (lf 900819985864507403))) (node (node (node (lf 1188989885118226438) (lf 8043735265026314502172) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 3288719403) (lf 1008908577555529786) (lf 3288719403) (lf 3288719403)) (node (lf 121510330671253) (lf 134702523826218) (lf 121510330671253) (lf 121510330671253)) (lf 3211553)) (node (node (lf 46731190509587) (lf 126456320278586) (lf 46731190509587) (lf 46731190509587)) (node (lf 136352328261814) (lf 8412697198885266473044) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709823844512) (lf 7231790284410349322248) (lf 123709823844512) (lf 123709823844512)) (lf 3342673)) (node (node (lf 18143888187405) (lf 837764095804915756) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 1103489669972656136) (lf 13624729795) (lf 13624729795)) (node (lf 7449927759) (lf 7010528436916257636364) (lf 7449927759) (lf 7449927759)) (lf 3539327)) (node (node (lf 15235113123) (lf 125351037157428) (lf 15235113123) (lf 15235113123)) (node (lf 119310502125705) (lf 134702523662358) (lf 119310502125705) (lf 119310502125705)) (node (lf 136905708437688) (lf 828759099599880230) (lf 136905708437688) (lf 136905708437688)) (lf 116554004594699)))) (node (node (node (node (lf 1106053) (lf 94568469331996) (lf 1106053) (lf 1106053)) (node (lf 10847144912192639614982) (lf 8043618185729653817398) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 182524299526212) (lf 1103475377931894816) (lf 182524299526212) (lf 182524299526212)) (node (lf 3187075) (lf 882809992917844030) (lf 3187075) (lf 3187075))) (node (node (lf 253963) (lf 9150611967044938924060) (lf 253963) (lf 253963)) (node (lf 3959857203) (lf 981890277923536960) (lf 3959857203) (lf 3959857203)) (node (lf 53332287332425) (lf 134703329247300) (lf 53332287332425) (lf 53332287332425)) (lf 3522861)) (node (node (lf 12282224791) (lf 123159530176596) (lf 12282224791) (lf 12282224791)) (node (lf 35738356244527) (lf 1117015860944044118) (lf 35738356244527) (lf 35738356244527)) (node (lf 125909316706469) (lf 882806691161735176) (lf 125909316706469) (lf 125909316706469)) (lf 3424613)) (node (node (lf 4228128799) (lf 9150566939844758159404) (lf 4228128799) (lf 4228128799)) (node (lf 1026937276696404162) (lf 1103475376589717516) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 2023669) (lf 7453367392674450538516) (lf 2023669) (lf 2023669)) (lf 14227767307))) (node (node (node (lf 1409392645) (lf 8412490002516081475612) (lf 1409392645) (lf 1409392645)) (node (lf 102815948431523) (lf 8043735279319965663286) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714443) (lf 134700912672800) (lf 16040714443) (lf 16040714443)) (node (lf 3260681) (lf 972888582535184458) (lf 3260681) (lf 3260681))) (node (node (lf 3288473613) (lf 12214255668) (lf 3288473613) (lf 3288473613)) (node (lf 65424633159703) (lf 8265096218100487585864) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 1130522266477199422) (lf 1794139) (lf 1794139)) (lf 3473719)) (node (node (lf 12416360585) (lf 125359358771296) (lf 12416360585) (lf 12416360585)) (node (lf 105565935550622) (lf 8486529217773582450784) (lf 105565935550622) (lf 105565935550622)) (node (lf 135805726941351) (lf 909801898499457032) (lf 135805726941351) (lf 135805726941351)) (lf 3285391)) (node (node (lf 10625756950164884652048) (lf 981886979388424244) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 927851487757353094) (lf 1130485979774369812) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2007157) (lf 891795196571336726) (lf 2007157) (lf 2007157)) (lf 102258474123275))) (node (node (node (lf 188423) (lf 9150404801462079504412) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 7379562422871689527354) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569923) (lf 134701181108260) (lf 14698569923) (lf 14698569923)) (node (lf 3227925) (lf 972885277557784644) (lf 3227925) (lf 3227925))) (node (node (lf 1543675923) (lf 12214517814) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 9150593976835685220424) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510272543) (lf 1130522267282505802) (lf 6510272543) (lf 6510272543)) (lf 3162439)) (node (node (lf 14698127507) (lf 94565113954348) (lf 14698127507) (lf 14698127507)) (node (lf 869299194305118368) (lf 1130491476527284232) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1630363545429098570) (lf 666609716033650700) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3219847)) (node (node (lf 1335331) (lf 1035937872303685684) (lf 1335331) (lf 1335331)) (node (lf 48933703852101) (lf 134700107169812) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798679) (lf 87967910199328) (lf 7986798679) (lf 7986798679)) (lf 1116994970222805003))) (node (node (node (lf 106507) (lf 954848890023739420) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 9150593969139103825978) (lf 3154468903) (lf 3154468903)) (node (lf 9003002017000365523092) (lf 1130512369530224682) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195173)) (node (node (lf 10182981046450943836164) (lf 12885606464) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 172627486793778) (lf 8486511196778003169364) (lf 172627486793778) (lf 172627486793778)) (node (lf 1859683) (lf 666607518621007880) (lf 1859683) (lf 1859683)) (lf 3473749)) (node (node (lf 156132597465100) (lf 864785693569187884) (lf 156132597465100) (lf 156132597465100)) (node (lf 15235375299) (lf 134699301863432) (lf 15235375299) (lf 15235375299)) (node (lf 16040902862) (lf 882806691430170636) (lf 16040902862) (lf 16040902862)) (lf 837755296490422283)) (node (node (lf 55528894341157) (lf 1026940568519524404) (lf 55528894341157) (lf 55528894341157)) (node (lf 118760746303624) (lf 1103489670912180246) (lf 118760746303624) (lf 118760746303624)) (node (lf 2056411) (lf 909828290939273254) (lf 2056411) (lf 2056411)) (lf 119852807929867)))) (node (node (node (node (lf 1204359) (lf 109961632350236) (lf 1204359) (lf 1204359)) (node (lf 100066766635142) (lf 7379562420672666271798) (lf 100066766635142) (lf 100066766635142)) (node (lf 1695823) (lf 138001058627616) (lf 1695823) (lf 1695823)) (node (lf 3260675) (lf 104465953521726) (lf 3260675) (lf 3260675))) (node (node (lf 647215) (lf 11543150636) (lf 647215) (lf 647215)) (node (lf 12282388643) (lf 8265123235300205346880) (lf 12282388643) (lf 12282388643)) (node (lf 12691792317210438565960) (lf 138002266783818) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3260721)) (node (node (lf 10134659209) (lf 136353669906516) (lf 10134659209) (lf 10134659209)) (node (lf 4362592311) (lf 126450951569494) (lf 4362592311) (lf 4362592311)) (node (lf 1099004218327990436) (lf 101164197412872) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3408231)) (node (node (lf 516127) (lf 9150593961442522431532) (lf 516127) (lf 516127)) (node (lf 1026937276495052932) (lf 1130507969470382092) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007219) (lf 7969885233938512265236) (lf 2007219) (lf 2007219)) (lf 15033171979))) (node (node (node (lf 10000343173) (lf 819740897712701468) (lf 10000343173) (lf 10000343173)) (node (lf 12483649698) (lf 9150539923744552026166) (lf 12483649698) (lf 12483649698)) (node (lf 6510223433) (lf 134702523777060) (lf 6510223433) (lf 6510223433)) (node (lf 3195149) (lf 118759604682840) (lf 3195149) (lf 3195149))) (node (node (lf 5435957257) (lf 14227767348) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091763) (lf 9150539933640156676168) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698569931) (lf 134703328395332) (lf 14698569931) (lf 14698569931)) (lf 3440955)) (node (node (lf 14563942537) (lf 126459138850916) (lf 14563942537) (lf 14563942537)) (node (lf 175926223028272) (lf 9150621011627589025888) (lf 175926223028272) (lf 175926223028272)) (node (lf 1108016365720846502) (lf 1071931485487693832) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359091)) (node (node (lf 12953329823) (lf 954868679756480564) (lf 12953329823) (lf 12953329823)) (node (lf 1035941177349128326) (lf 1103473178103300116) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 958517) (lf 7305658338692754096160) (lf 958517) (lf 958517)) (lf 5771788299))) (node (node (node (lf 1237127) (lf 7379562406379015110684) (lf 1237127) (lf 1237127)) (node (lf 103915728511117) (lf 8486367067296275890234) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933972254741) (lf 134702523793446) (lf 48933972254741) (lf 48933972254741)) (node (lf 3277079) (lf 1071964470836527172) (lf 3277079) (lf 3277079))) (node (node (lf 12013707411) (lf 126456051843126) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 9150620998433449492552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 138003205521488) (lf 1843297) (lf 1843297)) (lf 3342663)) (node (node (lf 14698373279) (lf 819749695953223724) (lf 14698373279) (lf 14698373279)) (node (lf 4765294659) (lf 1130494775062216712) (lf 4765294659) (lf 4765294659)) (node (lf 13355938164155175485482) (lf 6272568601973985820684) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3441021)) (node (node (lf 11208532131) (lf 981901273039798324) (lf 11208532131) (lf 11208532131)) (node (lf 48933166948361) (lf 1103469879702585366) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712130743) (lf 882806693040783396) (lf 16712130743) (lf 16712130743)) (lf 1008911876090232843))) (node (node (node (lf 1946263557) (lf 1026906483659030556) (lf 1946263557) (lf 1946263557)) (node (lf 7449468967) (lf 7822320312737077985344) (lf 7449468967) (lf 7449468967)) (node (lf 5973401623) (lf 1130522265135022122) (lf 5973401623) (lf 5973401623)) (lf 3227943)) (node (node (lf 10537312389) (lf 126456722931776) (lf 10537312389) (lf 10537312389)) (node (lf 105015911276715) (lf 1026937270387376212) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504023779) (lf 675614717875765256) (lf 15504023779) (lf 15504023779)) (lf 3277145)) (node (node (lf 14832378013) (lf 900814490588217388) (lf 14832378013) (lf 14832378013)) (node (lf 5704818755) (lf 134699302060040) (lf 5704818755) (lf 5704818755)) (node (lf 15973843120) (lf 101164465848332) (lf 15973843120) (lf 15973843120)) (lf 1008892084880637963)) (node (node (lf 125905692565667) (lf 1026943867054456884) (lf 125905692565667) (lf 125905692565667)) (node (lf 7181262915) (lf 1130514567211335702) (lf 7181262915) (lf 7181262915)) (node (lf 2056413) (lf 1071957877524906022) (lf 2056413) (lf 2056413)) (lf 136347495612427))))))
set_option maxRecDepth 524288 in
private def p29160 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d6e2dc8f5a9f0715d47c0c5fd0af53dfe30085ff0bee17e414880a50196059c7becedd01ba06427bdc6010bfe17dc2fc80190096011c0b4816b034206427bcc31b067d3dde2fc8cac9eeb08342d685a1028a3d0c16f4f738ed61af63ae86bc9ee3015405d8195036a042c7b7cf170ce13db60d483349ed712242774f598bfe3d62322c68d0e1a19127b4c0cb04ba0a42784c0cb04ba3c227b3c74d0d9d188e34680150e1a188a7b2c61318193d8e2fd874b0eba1d6a623c0a1188e01a27b0c019007a06440b44f5f8c0204c409b83569ebb159c2a34f5b8b92179a7abc5f70bf205ac0b386010bfe009400c80dd1eae080a7acc4e308fe13bc58a4f5784ba0642381c75d0e053d562b3857c8e9b1d3c3a64f538c9e02827a8c20d17e924ce2fb893309b624a2379c75d0de53d3e2df8297055525be2fc896f063625da7a6c29705513d2e0d483389e930684751420d834e08327a2c5f70bf23d127a3c5f70bf200bc0188b9f17963d1606e818102d13cd6217842b1e693d0e06e8f069e6316fc7984f41985a06545ff4f31852e3cc279fc193183206541068bea8d0f1d543434f3d8bee31e47548c769e771d1c33f40b7817a02dc5a54f398ce218d63a386349e6f01647974f3598ce3aa46324f3380ae028478a81109e630aa476382f68d771da435d469b818202f45ab46898d121a6c1434f2f8062019a793c7570c7d3bb677682869d0f16542fd8e870e7d3c2602380888cfb01e402c81dd1e4e08d433e867b8eae1a22313cf090cfd189636f80a10c4e194230bc67b0d06185c31286310dba3bfa796c64b0141187605086470c96185c30e86310db23bfe77f806a9e5702841d4864b1e531d1c36c4f2783ba0852792c5f708113c8e1b28485075d3c86012823e9e3f19740854f1d80ce000c085469b8eae1a6a78dcf150141188631080a09e2f1d1c32e4f158cba3c263a3864a8c43188432646a18c4a1a8277fc00707513bae3aa86589db7015c01980bb1923019c0508c479dd618c25adc061058a087a1a5cc4716b60f2462542858c0217f42fc834b1db60a146488265195b079c11f4c91850a32446564ef5867606d2648c5f906920b1419942859db6316463581d900b20d2c12085f91dfe024c04d81931dea30e47868c9106720cd4158833b05093bfe6358f0919223c5c1a58f1504ae321c13b807900b217e477480a10c96187433f8ef305623bfa78bcf0919223c3461c80c319c53bfe77f83328c43188432f810a9e133b6c1a586010bfa17e41418f0904c93b6e78a834b048217e412c825d190e324403c826f1e2e064c0d581a5181a30e4774805701820284325861d0cfe3b6c6358eef1de60cec15883329e033c0433d4edb80c2077c76d821e9e2f3c5478b8c391d4705f434f4285850a3a8c1094f198eaa19ea78bc1ad1e2a0d2c12e86010bf20ce419a82e706b53c560d4834b1e2617e477f83349e133c2411f4f138c0217f42fc826904da078411f4f118eaa1b5a787c7570c913c360d285f9069a0cd21a5c34b19593c2e0da80a11dd619b234fc5f90bee059a1a5c5f906961a7c64883491dcb0cd45d9c0a505210d2e2fc81a506960cd234fcefd190e3b941218c59048a2ecc02385f90bee30e434f816d011202940b3469f835209bc2fc833506761a7a784c0251e0f06a476e469f81823bd40da86730c421a7c14446818cbe1cdc3404f058216019c781c6591e031d5431846558eae195277fc34919593bf62fc823a9df718943414ef98ed61cb63ae872c9def1a0c05086250c9d08362fc85f71de10816102801b04193bd60c985f90bee06547788c0c9de707741094ef181c605aa777c2851ddb028434c8eeb8eaa191a774c5f7085e10ac667cccf1d52336a773cee318b13b962fb88ab09b622a2771c1df043d3b86031836707753b7e01482028ecf1744317c6150ece18bc3acc7590bf53b762fc85f702d539f62e48e7c9db70b1465646b98bf215dc05683348c5b18b435c4ec79d8e1aea76cc1e903d616d276bc5c105da17ba76ac5c1094e17b2353c75d0d4d3b4e141833e9da3177c2e082eb0bdd3b3e2ef85c105d217c2315c7110c561b441a04ecd83c600aa365c6cb0d631da43584ecb89663af2354c6090af518a635483410c521b3a764c7671d8f1da43524ec5855607962fd81e50d5117a62dc85e88e871d0c2ca4ec38cca1bd63a786f49d831bc4380c7690e013afe06882909d7b17042f64ebb8cca3ae63a786a89d6f0a3c0574eb5861a183a759c5c30a3618242384eb18baa0c7c15c4eaf8b7a123422384609d5b006401383989d57078411c4ea9886a0dbc2064ea79d4e34e41e68d329d4f3a8469d83d11a613a961438ea38cf61d5434c4ea187c60f2c69a43b780c60eda74fc6db1d3b1cdc32f4e9b815600aa28ac5bb0a2a3a662fd871703cb1d3c3af41e383c607942da4e9780c610d41db45f38bba17ca74ac027020d1c263aa87088beb12b42fa4e938b8217d2748c05d019e01d2747c6d71d1b1d543734e8b8bf60cfc3ad875d0d993a26187860e9d0f1da43ac4e858802156a38ac75d0e293a0e2fd86930e7a1d82740c401097539fe29c8e6e9cfb179c73dc6151cf31d2473bc7690ecd39d607481649ce716e42e785e888a7114c22a802a9ce316e42f4858d055139be0f382269cdb39b4516849d148539b624984951461) (q (ReplayFast.packedGroup 6 0xea4050835d06ca09e42068c7898871394746461d87aa187261ecf251989187602a861c987312147994c298c8e028260acc4f04e631c25fac5f7085610bc6588ea9195d2f065e0827f0502318a5e0cc6b04fa32e25cfcef704291d063ae87410b292e5618d88ce94b7137c2214a15863e285250bc31f142d28962fb85f9144a0c8c52d406780aa019a5c6c28b06b1189e31a869c80cf00cc03342318a4a15da113c05500cd06d60c980ad0bee16b42d085f9041a06a40d0862717ea089c11882e51f26318c60a8c431896316c77e823f048200940148169081a05b4633807b036a0cf450b8c5d173e3e5c39b8b950c86020a0dacc431f2606d47b886731f221cdc5e086431e8a020c5ca423197ea068405685f71eee1a6461482308d3317fc03c807b18323cf424284f118f613943fd42319eee089c5fa81a10352064c02a823118e2306405d8b8d0142192c34c874700063c7a5c6cf77183202b42ff85f90502321c2bb853909e231ec63b84e5090a0c94537469997ea06847bb8c19017606a463882270326029402a85f70bf2191c32587550e8e18f4336865d02162e3406a833b067a05a4636816d052231641208082846330e41138bf50352064c02a823100063d1c08582791e3508c661c822717ea06a40c980ad015201542fb85f9046205a4012802701aa1034085865f0e6e193436d80a104f209ec1108cb11972149429c8f23195d08c60d0806504621a640d48231189e05b41138bf50342064c02a80a10c8e192c62c87550e8e30f4336865d048a043c7738c1a989f09e41378c88846305b45fa8933034206a40c980ad00aa17fc2fc8c4f18723164050827904f608c46118cb90aee14e42788cb3195e13942428a6e98b3089c5fa81a103260154323864b0eaa1d1c336865d0216043c06b8c591dcf13540db4c5997223d145dd4c39834230e2627c16d1eee24cc0d0819300aa01f40598c3d048208ac12380a10c8e1d543368ef503be3dec1014c3d8166089c5fa81a9032602b4054805501063e2c320863f07821d1c3ab865d0c92043c050848504f209ec6578cb90a720ef218ec5390aed089e31381a10352064c05680550bee17e41138f9318c6305461e8c431896316c77e823f048200940148169081a05b4633807b063a1d5c31f8083172a3e5c62e833d04e63bba18ec6490cde028418e81b49897189c6218c3d0352318c7c9819300aa01e413c8c90988700bc0188b951e8a2f0261ec5f71e69089e05685f7044e30a62158433085e3ba42bb853908123312113c1a10352015411386d70eaa18c46148033187a310c6114c3d985200cc11386d70eaa18c47bb81a100aa30f460c8c438176019a61ec2270db21d1c32581a10326015403c8279014230e605d80bf186130a611386d90e8e192c15881a10352064c02a8c29187a310c608807904f202ec050434b867a0a22113c2b117ea02a41138c391dc602b402a80650bee313c754840d18960d741b4848506960e9a61ecf77185230f261cc2271eee0ac45fa81a10352064c05680a90bee087c014840d185a32c463c80791dfd089e7bb82b117ea24cc0d081a9032601ec113855318e230641408c291db630f2614c0a91dc5089e1588bf50152015461482270a4a3c8c61c85391dc6312a61cc2b101523b9a113c0ad0152089c2bb81df18b130a603d8f7717ea06840d48193015a30e42bb807b1eee01542928f230a7232bc6148eff18ed30e665c8c39190e3bfe13c8eda97eb08347ce81a917ea189c5f38f7717d609e40d08be10176064c02a80790142192c3a386d90c8e1d543188f65015a01542bb85390a4a2fec60583d51dfd2ede27284428d3302ec34d8c1a8d07015434c870d0d06084c00780051e091a6602a86390cc23c72313c699176d086631382188d331a6410681a90b5a168410782e5034217fc26d84d309e2290a5dbc699041a06a42d685a1041e0b942fb88d8942f17dc2fc831b142d2e7e339865f032601542fb85f90216043c06a84d102d205b40db4b8d832601542fb85f9021606d406a8fa08d332e7c0d081a9041a015430085f917c22fd405d827d171a0d647cd833d0d320c8c3e84699841a06845f081a917ea0cf47ce81930142191c3aa869905112e361068bb7171a00bc7ce81a917ea09f40d08be10176064c02a8fa319213cbe1208290976f08347ce81a917ea09f40d08be10176064c02a8fa30142191c3aa86311e8a3cbc5db4fa380f201dc5f58f9717193e762fb842b085e2ffc7548bfa973f06840d480550bee17e415a8f47184602ec03386310c661d543ab86470cb218fc7ce809904e209dc6448c711dfa3e5c11f8241173e00940418fa182da05a27cec1a90342308c05d819300aa17dc7ce8bcb01ae04342428caf1d5232c403d8f9f885602827cec1a90342308c05d8193015a01547a28b9f00ee02842158f2519613e6e64482b517d93bd60c980a50c0217f41358c111dea0a427ccc5f91e953c3e00a80a11e1e186236fc6c90dbd3e5e2fc825704753e560f082029d1b02842218e8d0c8d3e4e05d80b3182a3d245ca4f9181ae08345f34f8f8bee17e408580d502d13e367b3834696b7077c5ad4f8b80aa02cc04180690c6a19027c2c0d11f093e262fc8f6c9f0f01847714f8583423b7400f8025041a16b42d08f0d1f0a0b92119c07904653e160578f830441) (ReplayFast.packedGroup 6 0x197408582b518b6154c635464f8c9e1984050810b01ae2eec0618bd886f308342d685a105ca2d7c49986010bfe17dc2fc83790bdb3e5c11f802502d206447af813718310de610685ad0b420b945af80cf00ba2e0449986010b5217f42d58bc50cfe01e45bc81f10bda0d5c1488a1704d63d1401e814900ea0fc41f78379033e3bbc74d841f01aa25b44b0810b0cbe1cdc32680a10802313a4b0c2b518c117b65af85990b42050c4b085ed05dd25865af8143026e08345c0833b12c2319c7a08c2d189e2ffc6698bd519ae0ad406b84e71ede042a4b0cb5f019e2584539c03d1f4925b603c8b8117ce300c5f08c0b17f60774061852b173d25862ff8b5f028613d433f89330c0217f41358961045e100453949618bee17e4200896d064625825bcc20d0b5a168417289330c022de41ab8c19864a327a5bccb5f0b42050c5bc8c159d7a0bba5c0c05700b22f9a5bcc0411d2216642d485fd1eae02b477783ed0516146c102467f841a31e462d8c191e7e2fac63d807b00b20ad421080c30142192c3a3865d0cfe042c02c80d5001e3b7410d80ad04612d7e10681b516be2dd45ab8b5304fa065c15a885900f601640da85f916f2305421080a10c961d1c33f8b810436075c0ee823f16c52e060da85250aee10e45c0852b16e5320e0d180ae9757077c104420783be081a216c421085a338a5c8cbab186202e45c84bab818602d45d54c778852332236bc31d1eee306463d8ef5190631dc06183cd00b60d941d486d70eaa1b9c22184e7028631fa786c1b516c630545bc8b73170209e4210805b06ca0f34795431d88720c72636c5d51d0d319602e804100e9306e21080a1018a030c60d4c5996da04f464a48598c262e0a425c48501723cca308c84b063e216225cc61105e612e2627ccd3018630b261cccb30186308a60ac1b516ae030c5bc4bc5978a09e413b8c62978b3e4463843258802285a0dac325178a06d42fc8339058a0cd4300869f182a07141ad4c158bf206d4192833900ca3c347ba4c0d9f123e641a482e0978b3bdc19281b50b5a16842fc833506720d2410682e094db09041434405880a303225cc4b91d0d0c961928ef68c4b313c60a8c6c864b0c947c044058aa62faa192c1b50c0217fc2fb85f9178a0c94659869f02d6007c06e8f251ea23d1c02a841f086e10e46588caf06ca3eba192c3250c4a0c9420281b50b5a168477780631d6e285c10682e48c4b01840da8f351d6e03441468f7e864b10145e281b50bee17e420f8437033e31643128cd3041a05ac03d8c0301aa12145368325187131660cf8439083e02ac5e281b500aa17dc2fc8fad00f209e4106816b01422fec06a864b0e8e19740858c59056a3192312c19f086e107c2028bc5036a17dc2fc86251f5601e413c820d02d62ffc06a848514da30e61918f328c4b30e47bb819f083e02ac5e281b500aa17dc2fc820d02d6009406a82210a4a3bfc31286db04f21cdc5f5865f1f4d30e60cf8437083e2f140da85f70bf23cf46338fab04fa01e461c4f3d833e107c0da85f70bf208340b58025047e3cf413c8f9184fa316a79ec36500f60f3c5e280550c4a028432587470db23e441d34405978a06d430085ff0bee17e42028cb30d3e05ac00f80dd1e4a3d447a3893300aa107c21b843919623ec46574405978a06d430085ff0bee17e4202869f02d6007c06e8f259f6602ba5e2c1b5017602cc05f8c311d462eaa202c19f087210dc20f80ab178a09e403c80550142192c3a3865d080a3c9462cc1b500aa17dc2fc820d02d62fec01280d518b2042a792c1b500aa17dc2fc8a25041a05ac5ff80d51f4d10165e2807904f2067c20f8055014219243ab8619087210dc7928079126606d402a85f70bf23194662816b03ba101406a80dd002a00c45e84f25833e10dc20f81b50bee17e45128c67187308340b58bff01aa0ad461c4bc5836a18042ff85f70bf23c9479e8f7718f630f434f816b01ba2f1479a8fb3819603440c84bc5841a2fac2fb85f9036a05ac06e8bc5006224cc02a843708723eac7d68fb1880a3ebe1e7848500d20e9c7cecf110c613cf679281b51f5e3bbc2bb8063074614947ce8f3d18f6316c641807b084209f41f3819f00d53ebe21b8a251f553c9605980bf1e493eb60da85f70bf2321c63b4fab836a17dc2fc8c79190f3c840b54a25880224ca312c05500f6189477f4a17942e289261ec41f0846109c2108c87063a30f27b7cf6f03713ea626a8b0c94e717dc2fc8a7309aa29b27d3c48502193e96145808c9f47308c13c8c189cfb16e473e421984320282779c2771de53e86373844280d7015405086470eaa18c40358005173d3e762fc823b1f370a340574f9389aa110a7c8cf910a5612145f34f91890a302a78ac0a11e2a04327bdc2d706713dc60658f349d1f108c2bb85251d1d3d962fb840c9d1f0eb474784429e6b01840574f2597563e5c63d4eef8b5216847774e8d80aa3a3278fc2b50d053bd677a8cc5199310846644ef58852108c6694cb99dea1032142c28519713c7631a868a9dff108402a83651dfd3c1602a8eff879e0ea230ec0bd085e14ac30e4ef78bfa160a77ac023015d3bbe2a185769dd30c746644ee78c26336a746c00700d1194632880a0999f30342168bfe990f17dc6674c5d80aa043262cc2b1043d312e2fb86e90dde1d1c36486d90ca2))) (q (q (ReplayFast.packedGroup 6 0x1cdc33946198eae186232cc7570ced17ee3b285fa8c9b1d8c2fd464b8eb617ea324c7610bf5191e3af85fa8b2b1d142ca461f8e7e165200ac61f0029186e30d80148c33186400a463f80b23bca312c5bf1e9917f62ee8ed48be717042f9451d8b8614722f8c0611cfd087e030821e84470184111422180c20882112c061044911ce2e28472898317dc26043b980c60ee208dc05f0235146e2e1851a8a47170c291451f8b86147a290c5c30a4111e62e2847888eb171423a44718b8a11c223bc5c508ed01d602e80748bdf17042f745ed8b8217c2181c5f906050eee03183ba877b018c1de428587f60a122d5c5dd1d7916661b78e968aab010474844b980c239ba0dac1b516f910b60da8b74880b06d45b944038e7a1a4a1dfc0bd1e6d0c9603183be856f1c343634285814216b42d0820d181902de26a898a8143028464f8285014216b42d0820d05be24cc3008355064a3252050c285036a028409e8b7516da01ec0d0869f02f605b4751820d036a2d945a980b716962d3c1398057033600dc15b80830c7e1d5c3248f9e856f06d412082451dfa2d8a050c285036a10b47bb862501423d445b68cb11846322402b8195026e01ec0608bcb01ae050c65b842b0b310286300828506b208340da85ff01422dd46458c2d17fe0cf40a18cd709de11fc2718a9881430a142168f770c4a18041ac80a1026e050c15b8057033610ac2018bbb186a035c23f8404880717fc277819b0972030419e805700f617dc2fc840302d205b478544b98bf2323c23f84e315320c6c537440380ae018401280d5043e0ac4201810a880b0434201c65f0e6e193420142b780f60a147bb86250c020d641068be117da0cf420282b70852333c18e8bfa880b3ddc02d87e317f60c7420240a180f608340da8b650d362d4c5ab805703360cf425c8b4f01ae10ac05086470c961d543a3866d0cba06e4085810d0562134450b44b9836a2d8c5b28b450c0217dc2fe85f91e8a2d2c134824512de25cc4b58555097110b6142820d036a2e042168f5116da32c46318c231912065409b807b018209c45e580d7028632dc5fa859988fe3c52216c20d17020a140da842d16ea319c6458f41185a2ffc09b82b501820cf45ea82b30286196466b87550cda06e42738cd2885b0a1410685ad0b420b943008359144a285a201c07b1836028464680c118610ade1068be117da065c060833d0142191c3aa866d0372138c60342b381ae042a142c2b300c217dc2fc8285034205ac0128f85043d0a1615982b7196232547a881b516da19fc03080cf026e2f2c06b8143196e01d41e08c23032a015c7bb8c71196630e421084e7080624cc10f8553004a0a1476e831d015a32bc2428e8e8807015c158810b0cb21d547d042b785663ddc030820d0c0216b42d085fd085a0d5c16f8f7f12663b8c10f822504d60adc00d80250a4a3d1406580751dba05241e080ad03260fbc64f8933142e01ec201859900ae307c6518c9b0186312c5db4599841a300c5f08bfb01862edc02d8c4a885b0acc030842d043e009476e8933056e006c0528143026e00a47718f810bfe16ac2cc847300c201d42d485fd063a0fcc28e839e856f0acc7bb81b516ea2d8c15b8553170510b61598f77041a0ac421681370bda3d0463c8bff17aa09e402b80d70216197c39b864d041a2ffc02b8f7718f201e47a08c4f19a630f4050464f8a1a2c422f6c5fd0af610b433f82b300c2033c0a185ff09ea01ec1738f7f048204dc2cc85ab08e601d41e082b1041a16a42fe831d18ee0fcc0cf896d10961b647b4851d12c202b42bb85ed0a4a015c32786d70e1a1a3411a81db18223d6462a496d841a10b415981431eee09e47d18beb18fe138c385c47f12451b662ff820d0b560c7463b807b0b3211cc2d485fd10963da428e8961015a15dc29285ed00ae0e7c1ae86d90e8e192c38580a1168e30d4618847f09c225b25a3c31d18ee030c7748cdf090a138c4b6c40109b91b6602b86d90cba0ea408580d717a117b66018be1018617b24b0c5f70bf205ac42cc027073d212e10686010bfe06445c8869f015a17b402b8f1b1f1d17b66018be1180e2fec271805b08fa3a3a216c2b3036a2dd442c82b7836a2d5c0cb807b1eee01842fb85f9063a3c342928577044202b4012816a856717dc2fc82b3034205ac01282b70bf208fa15bc2b3041a16b42d082e5036a2f1462c85f70bf206840b580d50d3e03447518933041a0adc0e2842d0bda2e041928c7919b62ffc6698ba700f2066c085842701723c6a2f6c5f70bf205ac06a801f12660834057841f0872067c1928c7917fe334c5d38cc500f2212a216c96117e10de60da8b68856f0d4c09e8a17036a10045ba42b386f232c40da8b6d0c0217fc2fb85f905663e5c11f802502d2064409b8c94856701ec6118f51032a318c1068b8112662f146388555196630e421080a10c961d1c32e8c95032a06d45b68b47026e050c5e58cb701ae042c08682b3056e11ec7434379841a16b42d082e516be24cc30085ff0bee17e42f6820d0b5a1684172837917821804216835712d929ce06e802a8cff00fc33f496d983224ca33fc6010bfe17dc2fc8f60885b2d7c0a181370b4210b460a80cf14e510b630085ff03221a7c0c98933041a18042ff85f70bf22e440c8816901aa3b9c5c0807b080a10b4050864b0e8e) (ReplayFast.packedGroup 6 0x3eca7dfc5f9060a183a646c6f70df61a6c3578c8c9eeb13ec287458b8b1616347ba4fbd899613c27ddc4ff0a353ee62a584f90a1e105c7dbc6d70e3531fe28e851b009e31fa20ec0810c921a7c20e4fb587160e4c0154fb382f23b0c2324859803221627d8c31f06813ebe2528c6a811f01240474f898b7e3e227d6c6471d720aa22f6c4ab0bd92d7e5af80689f57103c6f94fa78bb213f47434fa58bba17ba7d1c4b10bd93e7e2ca86d908c13e7624c8be69f330aac35787530bd13e5e25084709f2314447c7c69b0d553e2e14a82aa993f327c2fd4f8983ca18927c2c74b0d4e18927bfc4010aad3dde200855c9eeb118c7b7c2ab1ed71abc37d4f61864e09aa7afc6c90d813d66324869b0a1d3d5e364855897ff2ffc2ac4f51852e3b127a6c1c506ad3d1e61686469e8b31dc2304f4183ce088279fcf0302153cf648c838312091d9e2b487669e6f08bc3ac86bb05e907b60f681ef0b693cae0ef82209e4f03441a982909e4b01ec21586d49e4706a418081629e3b174430a4f1b81a23c560d280ae9e1b10e41de423d84a6078411e4e718d9a1b3c353874d1ce13c2e27d85129e0b10442078d509e0316e47b18e7297032e041d34efd8192355a77ac423079e2e041d646898aa61a22779c6e30c993bbe02b8f149dd33c741194ee7848a3b8e0ee82329db7013c0154eb383b6091c1194ea58a0a3a8e2f085b49d4310c429383a89d2f029c110801b00e93a560d380e302353a460d48e8f86020cc273fc301047939be2ac831304520c0a671c2610196023266fceb90d9d336e194829d0605335e2588e9299a713242774ccf888e122c2314cc98962331626584ee996f13243074cb381ba058a658c5af0a3532be1898356994711442384c9f8cd605da64dc6fd0e5d323e63b8466991b0ab42c88512991715842c14c898ac2183a641c5c107430c3c2b1860e872f0e5c00e83a098ff0da41cc4c7b9d7a168c28e4c79852a1abc1544c778db21932638c1ad09dd31ae262845108e5319e228847698c70c6c17c4c5d8eb21a4c2ad4c5b893217a262cc295063e0aea62ac6490d921572627c5af0a3a146c027836b07311a4634986908d7f1afc75c8f4e9897123c6188462987b19a43264c3986f611c261ac38f1d6530c636c87510bd130b637a8462985317242f44c238a0614040154c1f88a2130260dc1ad1ed53066183860e83973d9c1a041bd839606f40574c15894a13b2608c4890bd130360d684f0981704042394c0781ea05da601c48f17cd2ffe364864897f71d6414b86bb05f52fd6145857e97e30a5c17d4bed80f601e45ea4be79ec617a25f0c07717b306cc0ba4bd589f615725e8c44909752f2e02c86dd1e523bec796800b04292f1606480ae978300641014bbb86ce0fac1db4bb78092022a38bc057090a1c5c74f81108c7b00dc02b80b5173e0acc775863c973f05bc04143278b86082215bcf53056e0c9a5c8c4cb03212e0e1d48b819f3a01a25bec1a701c6058a5bcc5270ae52dd625784f28cdf020c33781b696e7066c15a810a96db012404645798af2183a5b4c60b0af52d9612f860e96c71334307437386e60dc42da4b5f9e0208525abc68102152d4e1b6839886a30d443074b4f83b2019c78082129697109436a434f869e183a5a3c3e500d22d1631d8677088529be02f8c82944b005c0454a17808a022a4c5c0cb008e0974046497386be0e9a4b7c04f073119be793866e92db085400983a885b30b6416985b492d7195407b4961852e0bd2499c64910971a7c20d47e385521a9c366833e8ed3139c0db4765821a3a7400a476386ce0eda3b0c36707311d7e2e0860e8ebb182c2c1475b84e214a43abcea504291d5624281108e9f0d9c19246458c8a020a3a3c02104051d1631a80688e8710e41b383b88e7f0d7c1d4473d807a022a133c439015d098e133860b04c51cee74c85128e73020c32087378c6a089a398c367073906362fd86d30681062e0c5818d0c1d0db61b6836b0b691cae35886a48d1309bc12181db0d1208d233cc1fb0cf21a2a171c12505b70b6c2d382e28e5301645cf421980b20862393c04d1d291876138861c8c2f016c30b4721832a3b6a38cc425176d0d2e139834a8e2f10ac791471380ee3e2a159c19505651c460ca8c5c8e1f108c782467d84ee19f2386c04b04051c1e1f28ea08beb17042fa406d80aa01b2034c05500d101be02a806e8a2716ec289421380b2084a11ac07904690eae02d83aa8753016c1d4408380ee020a1d3c05b074d0ebe02d83ae875b016c1d6421780b2085a10dc0590435085602c82148223015c088410d80ae0432087c057021d042e02b810a855b16fc15642ab8b7e0aaa157c5bf055d119e2de846688cb16f423244638b7a118a154c5bf0551179e2dc85e68bd716e42f544618b7a1182287c5bb0a1d14462dd85108dff1d3c3a146b58e9e1ad237ec74f0e2d192e3ae864a8c371d1c30d46f98e8e1c9a377c7470df919e63a386788caf1d1c32b46d58eaa30a2369c6d50da51b1636a86c48d5f1b5435746978daa1a5a335c6d50cd51b8e38987108dc31c4c38346d98e261be236bc7130dc519a638986688d931cf439846c78e7a1c8234fc73d0dc11a6e39e87188c3f1da430f46938ed21caa346c6c90e7519fe364870e8cef1b2437746738e1a1ce2336c70d0e51197e39b86fe8cbb)) (q (ReplayFast.packedGroup 6 0x6540608eee8c83080c290440585623a421dfc349066d0df63188eeb01050d3e22d85b484c3367c00b42458b4a3af207bc34709d21b8c36840a3836a183a044c3790c1d020e0ce84850219005e1228063002e38cc1f38e2e802f005c8128244802f050400b405380a60f6c1f08e6480a7393c1f38e52802f09143fc80630cae37240448dc300a6020c13080a3002e022c0318c2700ba10141a784cb0f3a10fc6e940838146005c046405380c6017c6d480d700c236fc01883c100a6008c00b8d6300ee02cc1df867b0c82020c12086531b76019c0ec86330c3219541be80f71ba211741cc467b80c6358c05980310e6d0efe0318d630166017c6d480611b7e00c40b683bf1b96066c80643bf803e02a40b182f10146018c1a48f231b823cbc03080631b7e077413b80b304661cdc34540898ff2018c02f86571b52035c0308dbf048a02a400f83bf04e218c43438eeb16e6372c33d816d0112358c79181631b820bc477340898ff2091432b80630cf605b40308dbf077e18e43508271017a028c00b8a6d011119ee031805f1b52035c0308dbf077e18cc32a8031078203dc22e90170702374232bc747087e09141f383db0cf61fe405d80310782018c01180170fda035c0ca81b70ce2195c07b845d0732394a3f6c06300be36da3a3c67b048a1fe402f80631b6a035c05d80310782008c00b8e6507c2393c11383990c6611744b5467b848a1fe405d80a90146018c030805f003e005c0b6816f0e8e38046da8d85032a02240b1824105e219ec78482571bce382c03381d904ee3ba233dc01f0152058c178805f00c636d40308e011c2a19ec1df8f1f0c62390c3438f231dc6382a3a3c7f902da09141f3816f00c628946c3467b80c6007c138827d04ee384c7918e028ca7005c3a3424580ba018c02f8cfb0ff234645b282451a06065406b810d1e2e19c469880c3087e06dc0b6816f19d20174031805f19f6065406b810d0cc21a8405180170112090433d86531a1d19ee02e806300be33ec0ca80d7021a196c33d80611a1a02a400f827703ba08cc17881628ca7028c00b808904820184031805d1a1a095c689827101820a1a122c06300ba09140a08d32848b017403183c10046005c122845d08be0e64694424580ba018c02f848901d602a400f87ed048a33a40b2817d028d091601b805d00c6017c67d80d700c23434054801f02ca05ac0b680f70ca6195c775864116e604346908093032a0c040418d031a1e09041228f271a251fb62448c6b0fd92d9602e80631a622d943838d3299df31ac1cc4b6599de12941e08023002e0e645b24cef80ba018c6988d1900be33ec23f8d330282340c272879c96cb018c02e8b651a5234c41ec8d3496cb33dc69783c31a751fe65b287f900c6017467790151a3133be5b28cf300c60174677813b19e133de1e6901099df1fe45b28cef19e533d6054801f1db933be67a805d078e33ba67ac05d027633da677c13b19dd2d9667a83e116ca365468080631b4136563fc80631c5533d65b287f919e6018c711813b1b2933ae2b08fba96cb0f541e487f919e6018c715813b1b351fe667983c10046005c3fc839908da2d941e783d51b4d2d9602e83c10046005c1cc846d00be367c675434f81460d3c5b282908ff3018c3fc8d9d00c6017467a8cf0a03305f404547f98ff2340609d8cf299f30c240b24ced8d5e0aba3fcc05d20321fe468d83d51c791fe680c902100ba33cc1e78ced026a340427284f100ba017c3fc8cf8a033018c717805d00c6406468c5021878233cc011801708d60e6280dc5cd0bd133ce031901b19e6409c09990212045409e09984f2a04b018c8094da5817a09c436a8eef0c62000c1134d9f890a1e6a679c06319e636946cf83e51b3936961e983cf1b4933ce031805d19e633c280dc063203640941e983cf1c75409671883e51c5d4086031805d203a3a9c81083cb1a75408e80990228ff312143fc502380c6017c02e8d031a66138c67d847f0ff14086031805d1d4e34f280fc1dd0e5140761e983d5079e39aa80dc06300ba346468e83cb1a3510b679d8214850b0a14216501980c60f3c1f38e32a02f008c00b8398a02b347c1e38d168b1b16341555013a0260f941f38e66a027398c1f48e6499eb0f9c6d04cf399ea0f2c6795011878e34aa807c4ff0a39403613e8f1e8a8b1a9c15745418a8a168c2a0500b832a3502715ce2b07c20f247194e2b9c460f5471550098792389a512c0a31449401e775810aa00b170c64450038156008c20350018e961a9c1544fff9fee34625c1c013000a2e0a67fc06300be017467f83cd19f53ff614885829ff7158428d4ff986160a2c1ad4ff7879e0f6c7114ff58bbe0ba42f74ff38aca183a7f8c44708c11f8e14a87e29fdf3e3c1544fed86260b92340c21b0d0204427f5c33f1fd31b4c3b74fe78c1e13341cc4fe584a60a427f1c4c70c1d3f867b58f4e9fbf15942914fdd80c601847edc4ff0a853d863038f609d1b18dc36d83cf1d1a0e9a7ecc2710e51185e30b82149faf21fc249888a8e8b1d143744fd5803a008c014845308e93f4e21c83b89fa3029c2bb4fcf86d210327e6ced9043d3f2e02b819d1ea51a3e0f382388d1b031c03a4235846a1a3c34685729f9310dc1bb84069f8f19247e2c6c90aad1c16364870499b70c1466d4fc38e961c542874fc18102) (ReplayFast.packedGroup 6 0x2b9c69985d315fa315462e84f70ace408c5808a490912124c7a88af4949316fc5f3458998b616fc1148159060e17e41fd85890ebe130c58a84890b562c8471583871492223c2458880949312242df80f518ee3af42fd85df0d5e3e2c5244b21964234cc58d848b16712c8659b848b16312c562df8229162a38ac590906b11012c862df8dc8962b2c5458d84d516712c561148b151116135443f4b158b7e03d4616458998b616fc114815907f616247158c4b162a227459080f5070e31de2238c76962b122458a8f51898613b2625ce2b0b7e312c6e4c0f5070e323a625c5bf113a3724440458998b605641fd85890986312c7a3c48909d9312e2df8c4b01ea225c6e4887e989716fc2c58b1d088e3d1a2c4cc4b0b7e08a42c48b151ea22cea625cb431636312c44a45898452162407a8fb90b1716fc2c545898b12222a2c5c58b17cd316e11483070bf20fec7468c5b0ebe130c8314c5b87f608a4746906120ba41942618c190b2e166c2de9069141227c462d906b888e0e1c7a250698b7a379c62e85670ad214f450350678bf20a74752506587f608a47469063919616f46f389ef93fe13544f7506186de417e21a8406962b12642478b151bce2c427dccfb91ef73dec5a04fb98b7e379c7dc8b3aa0bb282c7158a10a0b715a478e505987e6010c1fb5057863e28da82ac48f10f9414e2e18c188a233a642885001852a40027e3c4fb1f8d414671587c6a09f153449f504d964e124c586504b8b8a30662fc8c18a09302b419b4a7388e211cc1b48a72a08f1354584504586d241127bac72f0dfa3dd2822c4ab08e10c562dc85bb1415072e18a81ca8fd7005c3f550438366410618f81ca9b6f17346db5039815a40e281fc569165540f618982b8a077123c5884f5189162c723d8c59305511c162ea831f0c2906ee0dd80ae8b0f16fc7a844bb8f6216142c3855d0e0a12ea3d8c75918aa1c043d841ef83de078428e5039847e00a42065037891e2c5281acec90c2940ce0d380e302c940c62f4874b0d4e1bcc701502f9ed6118a816c6291f1530b662a8c2d0c8d40ae247888098b7123c4f84c2d8b1e30b23e4c7c90e5d16262df8de70c96315444b874b0b12316a814c4db1629409e0d981789d4f3a9c2314c7798ee1192812c21f0a81408e2ee853ca04326f418f89aaa03b12cc1f9501b89a6337e26a8ae2956b124c24e8ab48a8b15143a5498181ea337a383c9810e0d3b062248ec117a1405e75384649d833b04230501589b62c4a66fc1b31f16337c1a3501389a62cd27b3c3471ece179a625c4471895404600e82089fb3165c3074fc3886e15fa763cbf11d8e18922afc4fd0ad2157a625c0f50b9a312a7dcc4d516393e5e37d86af1f153dee26a8b209ee717242e989f28397072c7394f63840214827b0c48908ce118407a844711013cc62dc85bd13d13cbe0d080ae9e07191c75c8f8a9deb192c3a58f5a9de7122c5904ee986363cc275dcebb055d3b9e0a483f102893b8e07a84671d4f3dac1574e8d93c6279c715c5bb1bcd388e0d981729c2b125c24589d0958f125c24c848b158d384e0d081d49c173dcc30a4dbf89c236fa701c4631c03164c1554de789f6315264fc5bd01ea327a6e8c5c917cd372e7b185ea9b9317345f34dc38366343a6e0c499091627ca6dfc4e5186536ee1778ca49b73111c7d34db789262f9a6dac1b30ca919be05a866e92d702fc4b545cb8a92172a6d4c6031ec1369e05f8e8c9b430e0c7dc4d9f817606da6cec0bf1de91c5e0ce871696f310c45bc4cf787aa33da664c1c719912e7e01b8b9e8e33030c38c434b81820d2a389c02f0e2536562648f969b0f06ac7bd42b380ae0aca686c5f70bf205a40138167015a10340d480a08d1b00f43464811811601246ca47f39b0a1ccc04647e98812101c228836908ed1cce00d82388d2b14b430b46918e66158c34886948f63163c25d474587b61d1438c46958c1201ec03b80790f62158440881f7049e1a5436b841b06f60e1c1c187f30fd2361c40684a908e211446864d9b80f22fc26cac01d008a319c2054d878c1233f26c2c0a71ac708e401484068d23158403b80790f421e1c34887a103ee1e1a699c4fd18a9344e08084768f63158c3d84d0f8bf619ac0ba4d0d8ffa13444024d0183ee093a67fc0eb055d33f625084ec8f931d342f347c3839a3ef23dec6490d3e1062348c24f0d222fb23ddc29d05b91cce304807b00ee15843e487c717da1ccc36b86e108360e0c3dd8cfd0f861ef43e084d10f7d1ef630487c90ac21f1c5f687330dae01ec03b841b07061eec1c387bd06f61cbc3a6845108e2122425387cb20361efa67ec07b06f60e1c3de84a108e2111422884bb0f8133ee012801904112e0e5c1821699e716c42a14cf19e0601a230bcb830c2d33a60258106984f0e1c7854b73899211ca5b2c0d109e529b61e78052944b178427f853c930326047534707930234ec3838d3c930340748094739805e1ce24b5c3e509ce110a39ec0c70e791fe64cc838713011fb62da836d0e8f141c015473981661ce239bc817105207dc40c46e38ac60a421d0c4cb07411b463688a8d091e2aaa368c48b09262a522e5c5cb09f23f0c2f34261852a3a1a00bc05f00ba098400b86d119fa098467f46d180be0f3c1ea8db88d1718c4113467b8892118232bc1d91fb1195677984e88ca7)))) (q (q (q (ReplayFast.packedGroup 6 0x191c6f386d70dfa106c1238c2684570d0c3e283430456303407a85bd20c20fec4c780811266193436b86d908360dec1c08adb07e62c6c244844708c524ce2de83871265263e2de89a3070e193436c8465088e263a60dcced0bf530361fd87c5164108ae1a187c504552f5632486c906fd1b968078541144a3e1a126c1f3201d08ae1158343049912f620d86e50cd6301a126c4bd153209323f9c679080d093607a85bd0c921b2432686d90bf61abc1fd824d134a0dfc6d089a0897b12f43f98a998102327a3f9c5c90fe61fe67a38a488fe716f432686d90bf61abc07a8c5b05561fe4838422b868608ac3e2cf9d0c8300a400e86408cf3029c779437f89fa15a42ab422b897a08ac1a185f90b7a0fec32686d706fe0c143af8a0b12b20e1c2c4c08108350dfe1fd8589049b16f4125cfc70ace15ea115c4bd04960d0c17883fb049a1fcc1828fbf0b3e0c0c189867900f216f44aa87c50b9208ac11680810bf61934325866b0dae1dac0ba81770836106430a8199018603cc077837f084e3c3a3f9c3fb049a0bc42c48679870e16f432686471f8e1b5c37e827b0836309c040807f03b619e475945898b7a271c4aa8081056f17ec3358bd902ea30344ff424d8b7a379c62e85fb12aa159c34b8081049a0a0c2bf424b8686306c54c85f904960adc3f98bd510ee131c184875f0b112f5611483fb1c56056443947f382b2210215bc24b0686306c54c822917aa16fc3f985bf0d1e08a483083fb056d2f561fd83430452306c54c824b1d191fce4c38ed315fd0ade7158d3318ba2bf42b3854084970d0c60d8a99045241842fc83fb1ac60c1415b815904961fcc4d6889c95cf31e42fd47f382b2326c3f985bd1c562b9a5e7c737184d2b9e62a8c5d1a6613dc2b3902311251fce44b8bd51079092e6b18159056e16f41a18c1b15321a3c11490610fe6211c41d889503ee17ec34b824b11170a0c2c147f384520fec3f984c3098e38ac2de8c4b11151fce2de8fbf0b2e166c0ac8e2b1a6631747ae8892856f358c1a18c1b15321ccc0b681070d1e08a483083fb15ce03d42de87f30d1e418425e833b05e23efc5e78bbf170e17ec02d842f00ee0c0433586af02e62f247c58199016a09f415b4ae7964216f462e8de70ace15045734c9b8b7a379c0ac884297ab13ec1c38bd503ee326c2894d63868636146b18ef385223f0a769c1f71a1f0204741824e964316f45904c1b804a08e2590c95714120e1c58ac08112652a663998a99005219061bb83690c812a6620381ef1d3527164ab80811a1d0d0e18385f9068626b625e875e8e3b124c43646d1836606321a1c9c50686279c2c4cb050b9229245908ae8868705644e28343108221e42e48a49091221b42498f5110e10d0e4e2858920ee41841fd871d0b7e1b4454a85fb06862bec58a85970b36170c5808fc70ace15a429e8b028da316fc83083fb135a192c3a586d1162a165c2cd85c3151e3f1c2b385690a7a2a42368c5c90bd21b4454449ad8b7e0c1c60d85bf0bf6245c1a1c6af0da60c1c0d98343068e0a4c1418fb905511c764df8f310bf61c744f08b150b2e166c2e189e31f8e159c2b4853d13c91c7636981b306860a747d889ac8e371c6c38e86af0db241c415649c58b12056483c89c51da62a6444e902b20d13b4e0ac90770b7a272c55484c3162a170c55683870c9a1b647b084ec95330c1c2de8a9918372c542cf8303062617ec2c186d31da52a665a08a0301ea40dc2c549c5a0f205642c4907707f6271440e85bd060e2a642618b150b3e170c18183130c9a192436b869b1836225c1c39064983716f42fd86d320d2306c1a04a998b7a22442e4905517cd271683b85bd1de62714261903111752716779907920ee271455580f50b161b4454c4ef3860e16242de8ef309862c542e18f03206303d42fd866b181a05ca781c5bd07f641bc7a38dd09de741e42c490770b7a0fec779907f01ea3c0c2fd86490d5e1b2415582af0b2207cc2ab900f0ad22cfa781c0f50b7a1724818848f20c63c0c52150638b7a0c1c14e83030626327c8318e8aa0ff16f4502907d8b922f9c24789eca0f341dc26f90791de541ee26a888098b703d462d50798b8612f460c50778516160a83ac4d5110541ce2e48a48a05b0c7c81643438cd61b4c0d9830706060c4c5ec834320c701f414182689de716f42c4815907f63bcc8318b39111e280c1c380f503cb19340f282ab0db241c62c98464a0c716f4183907120c62cea838d07120aa41a2838c5bd060e41c42fd80f50d5e0abc0f9826b00fa327a838c5bd20c627fa779c5bd02b241c48368b431422227407a83870c9a1b647798466a0e316f42c48159060e0fec836907120c6225a838c5bd060e41c48318aaea0e316f4183906f0bf603d43358e22a0df16f450590638c9a19241c386d70d36106c8318f0aa0db1264834506b85060d0a834c5bd1ba14196613841b20c707cc82ec07d04d53ee60f982649c0715a47e34da18b56122470145899b4216227cec4071b9310dc2bd4da18b06094c28e8fc90af531de35882b898b712642c54c4b8b923e72616c3691d36101a58ac4c318312bd621f8da090ff123c43f4ae7941234cc503458998b608a483083070bf20fec2c48ae71c562ba458a8af5164312242498f5115f12c562e98a4915eb2c143af84c309aa2be2573c5bf15fe) (ReplayFast.packedGroup 6 0x134c59c458ba03a21fa2a3c07f0456102c1bb8409086e3aa412590230ac600a411c856106d2182c1fd8547203a091c311858b09a6266a311c993132a2bd44bd4547a03a1fe4224858b166e2b641c0849711150ade0e28190849701fc115840b06d21584754824b10a211242698b4116720e1c3f9888b0cf22b52125c3fb00fe3aa4115860b0ac61584204843708160da401482390c8a02b4301824b0a8e336c3118247056d188e2e486230892134c12384fb0b7a09844b14623a0da091c4c94547805208e41bb83751d5220cc83383370606169c226c21f0a8d092e125862309a61132322c645048e254c269895090ff28245018a0d15ea2762439cb2d164e2cc457a8acc90a316f459a8c4b164d20e61c3888a8b1711242de84fd0ad217441bf88510e5e1dac37f858b0c291fe65918acb0ff22caa419c3fb0b7a20cc41c84d317aa2cfa41ccbd5166520ce1fd88330b7a20dc41c86490d920dfc80a48518e062f4241ccbd5164920de24c9072906716f441984d317aa2802419cbd513f11fe62b48381087e396a3d7c44911151cce26d8b108c8b27dc26989fe8c47188c4cb82470495188e839883109361264564458b86260a4c181444da0e620c424d8ad0883306cc81642b7932e134c4cf424b9676134c597422b80fe3724204407f80fe08ac2b1860907f6056412582b710ee261c04085bf0c92193434f8669083205d40d684f109ca2be215bc24b0456056403f82b70ac221cc2df83fb1f8e11342b48874889b15844398563106607dc2df83fb0c8e3f1c75c8567181a3c0c42842b7856e092c2df822b00fe15841fd8919097a11322b6c5bf1f5911362df90610ac2158c30583fb1312192c6f38fc71ac61acc11485672046150478185b1041e257418182950baa40f215bc24b00fe08ac2df85610ac60fec15b844d097b07dc04086491f8e100c56d444d8ac6229a15bd06107f6260c2e48ab8849722fc03fc22b0ac2158c1fd815900fe092c44a8847113220ea125c5610ac6182415b8b21049603d44c742b78b7a28244d1808101ea193433486d902f22c6c0d68ccf1b9501fe1fd807f048e0ada225c4b31d250bc67b78466856f08ac2b0856302b20bc415b807f0b7a0fec32486470d923ae41bf88930896225c2ee85ef05d6214c14a87370551112e1fd887e85e30adc54c807e83eb03d438d8f0a80ff0adc03f81f505e20fec1c385bd1f8e19246f3856d0d361a7c613841b082e07e475980b90c8907d603f82b701ea0e1c0f2c5bd03c901fe115856302b20adc03f86090ac220dc2de86471d72193436c80f503ea36844d241f58b1617243fc407f8ac21a442b183fb0e6601fc4e3883880ff0e1c2b182f107f603d425e807f070e16f47e386491bce19342b685690d361b643d78c2708ca07d4759844b089a188a4d7c29d19b60ca42ef82e90d1e0b72399c5bd0ac2158c5ea89a0856f08ac0ac90610ac218241fd8e8d0e6626bc123884301020adc5038f451415281e2ea85bd0c92191c34f874d08360dec1c089d518220fca15bc5bd056d26be12389ae938f0dfc39786fd179d26be2de856117aa281a399ce8d045615841fd8f0f0e66091c4d747339d1a08ac0ac83fb048e180c2b1900302c212fc2b088430102271a25fc5e10bf2336c25f873303da419c01549c78ac216f430482b7856e271a787cf0f1d1b3a341154f458bba3b5a787c22b0ac20fec78783fb04563d1427e85570d9216f43244f458ac215a4787c247140d3c0e83085630a823c0c3478cda9e07178483085630a7a0ddc2038ef3814e0a442c04e8d8ac6227a701c48d088e40ba6e5c4f11671361614a85d90c3d358e4c18e03130931e67c782ae98b7124c4ee4afd8ace17ec369861320d61602547c5e105c128ee7cb8cce935b111c8178f8a9267123c24d8ac2911716f47a2483fa00239ca410c6470e9a39cc0ac883e8b1703d462d903b0b151fce2de849b0a9e372a3e2c48917cd1a5e32087f28687106c7db851284970204499422b82b208ac41083430f8a0d0c115824b130e02044f38aff03ee16fc2fd869711160942418c5c9149219e624483f284970d0c3e2822b06860fec830883118f216fc2fd8697049619e44d681f71f8e159c2be8283010209424d6c3050bf226b458046798b7e0fec32486c906fe092c325876b0bf61a5c6b1906116022bf454785c10cf2101c1ba837720ce408c64d8a3a84970fec125898298f3278c2dd824a906320c42e488a7157316e432686d70bf61a5c040841b18f20dec2dc864b0e9629242f3848907ba0fcc55c4d63810231e60fb8fc715b709442b3886185061602418c5b90496278a115c159068608ac4188861107622643e28894913307dc1c38adb113a16f432686470db21bf4289858f09f2118444c84890b552b6e2de864d0c8e1b6437e85130b1e40ac230486186861f141a1815904560fec56d85f907f631e44308305048e26b444b4d339f9a150a636c29518d921862de86490d92192c3b5906107f6091c430889706fe170433c8893080e17741ba837720ce14f44298c9b8ace1c1263cc5bd07f6092c41b4adb82b221fc56d4c5583ee303614a82a890ff091c43f906895b7056441b85c915b61d2c2f4848f10692b6e38a8bce906316f483083fb1062211c56d8641080e10dc3728bd510892b6e42383fb1086091e1c385bd0c9a)) (q (ReplayFast.packedGroup 6 0xdec52984890b960a746358b3d009a21424a4c07f0686056426284510b7e0fec1ba8983113a2acc4a489a893070fec03f834308a213140ac85bf06ea41cc244849318d603ac440888f1c4605dc0408976911f16fc61e4375911e210c4ce4343930610241a186091b910d0e4c1807f0686102c1ba9044930b134c823498380fe1144262834320c2411420384370fc6260c25589529307129c6358e93026e0fda4bfc4d3140925f6527831f154525ee0fb887e92eb07dc45a44bf89b6134c58b43438686102c1b48375004e102403f84bf099a344a4b3c68f0605259626481d309e1224e2dc8be68c8301fc320840b06d20dd4266858c9097153c47947ed83ee22aa3e2c5f9004a0a8c3f683030bc20cda2c6c5b90c8e3ae42388477091203ac2c68a488f7b132460a469f83663d9a320c40b0812009c25fc0ad02c912f61f183dd07a2393a1a1c07f0b8a0fec22884c502b20d0c7df85630ac212fc25e83151092210c4ac44bd897e01fc22884c5068617147df85610ac605641fd85bf097a20f444b81f709f6191c715869f04520a5466d8856897b12fc03f84c5068617147df8563116a01fc1a184bf0c8216fc1fd84bc8d3f3ae437e82ad1306144a320c5bf08a213142e28fbf0ac2158c1fd89a50102190425484710c920dec425464187f6254c56e84a5167610fc3de44bf82b212fc40c84bf068601fc26285c51f7e158c44f83fb00fe114426285b9108512fe1a1807f0b8a13147df856302b21a7c40b85c5098a3efc2b1900302c211440ac8561097e13ec2e485b903ee191c37e851306f61f1423844bf8b9216e426284510b8a0fec32386491d721b241bf8893097e1904429469f868601fc2dc85c5098a3efc2b090030ac611440b083fb0c9217ec34f866b12f2259c25f8965097a22824b2c98712c9259e2e28fbf12f216e432486c906fe17ec335869f0ac2158c4ba8e2b0452336c25e896692f316e43238eb90b9219067c5864117cd25d64c389a092a71314228847118d60da4026839a868701fc262895306851a5e60c85610d2d258e2b086970ac225ea4a9c5610d2e158482547738b3215021a1c97500fe05644bf8451098a1dcc4a985bf068620f40fb86470dfa3c2c1bd838308e212a4435434380fe1144262815912ea13ec4bf877312a60fec4b18979010207dc1a1837b070611c42548a8692c701fc22884c502b230544ba84fb12fe1dcc4a983fb12c6267c0fb808106860dec1c1847109522b5a4bac07f02b225fc262877312a616fc4d28aaf112e30544a48b3a92a70c544ac8849139a305450289498102370a41ac97d092a2632410c49516211dce03f815912fe1dcc2628c15104216e432386fd098a11444a49073091211c44a9837b09263c2c0fb883492933f5c839482192fe1dcc1fd807f08a2131460a8821129216e432386fd12aa11c41bd824b1e1525562dc84891ba125262dc89751087193404086690dae2612410c5b900fe0fec323864d0c961bf433486d70d9a210c7e38567129220844a9c4c508a211c41bd8f0b115b07dc4564949836621841a3484388a213141fd8843130e2662421c451098a388c075847310431224839477392fe05644a4884302b20fec41088450b723f1c2b38772904316e45ea477380fe05643b985b908a213142e28ef3080e00a400e906714e61224410494992fe01fc22884c50b720fec60a864d0cd21b5c4a9894903662f644aa8afd1f8d25264c3894892a7254c4c3c081130b106c0bb898386f603ac23b4955810225524bfc56300fe25ee262904a92c716fc32586cd0366135458e8fc70c260d024a8c4a908e5228e0608656913303ac63548518bc21fb2320c0eb091211ca226c1b31f61082e027804b08ed01fe03f840b10a2082c107c5610c81082e105820f10a2261c4f3807f08160ddc1ba8aff03ee11345828645147a21fe2df8ae6889b083c10589e700fe102c1b48ea90899214603f820b041e102c1b4837706ea102421b89e71d52158c428851b15fd21462b18bf5152616fc2268b050c8a15fc51e828310630c7c745444d8b7e191c3a68f5b1062153c55e420f841e082c03f8ea907f61024205843706ee0da481187e3203a11347548409081610dc1bb902307f6246c2df8bd48ff315a41bf8ef91e3911364f189e5089a152c4e747e38ac215ea322c5c10bf20a742ef85b4889b278c4f289cf06fe0e0c7ba420f80fe1f8c10785610812102c21b8bf50c81083e3f1820b00fe3aa41fd8409081610dc0148027003a0ddc3f9823919b622fc1078b010b7e3f1c2b490251605083e056820f0f860592107ccdb117e1fe42e78295086e1fcc66d80a7011a02b418283fb1b921824322844d0b4e0c0c1898165041e1a9c15580eb056d20ce2df864a841f1acc15c820f0a8119162df87f30c8a191c75c82a903ee24623fcca3709a628e2322c9830c8a26123f9c56317e91f8e03f8409014e10dc3e4c57b0cf31b8c2c046458b9215243e4837e8c470c7c3f1458b889e2baa2a3c4490a2b111c587424b83ee228a115c5630af5082e03f822b0812102c304820b09e202b401381c702c9082e115856300fe10242058029047200742b0820b06d20ddc1ae84371d520fec12590230a8e162c31183870a2a26744d38af5203a25fa28ac1f71bca37846f18ddb0a2a0f3413d8ea116f219cc36e4623965a) (ReplayFast.packedGroup 6 0x117e2dd81f70c8e3ae437e845e816f134c05b48998b76374205bc159115602dc0fb899b02b228e42dd86470dfa41cc249904d113227d4785499b9472172405b81591492124c24c8ae2816f28e42dd80b702b2266c6e84a4f9fde3c2a520c5bb03ee191c4f3c6fd1d720abc15480eb0b22279c23b4a3989a602dc0ac8a0989aa2c3a4fac37b08f1264e14a85d50dfd26362a4893888bf3c2c22f82ae8d3f3dac23245958bb60a542ca40b78d3e02dc2b589368d3f02dc4c681590d3d259e0fb88c48f770a744b387ba931b056405b830914720a742ef85bb0eb2192473b86930d3622544c984db131a27b40fb8c271e162b941c18ed51585264e4fa8993164a07dc61385ab1e162bb42538a08947302dc0ac8a391326136c4c64a39816e056451e81f7147221fc26d8a42947b27d426d89ec947327d44bd8a4a941b0c7c5254a0987062b221bac2950bb61bfa05bc1590ad626142698159016e16ec324869b09aa266458681f7184e3c2c571837b06e9091e200824693cf0dec28940b789a602da4f0cec9181921ce2698872935f13ec2ac49a18c9213ec7ab426780c6099a4cbc401070e3b024a4c3871341211e1b983248f6316f474c8c268ad70c242b584c70bf2211c3d8488f9cf617a2380c5b91ba115ae2b5870113ea1c042b5888189aa27aa380c4d3111e15ac4f085bd0892265a2b5c1590ad622043d889af0e020c242fc8ff51d2a211c0c1817f14111c0644787b1135e15ac1848949203616fc3ac870113ce16fc3ac86931cee135476b85a7112a2c2a504c4b305da0522503c4b3082d25262b085dd19d6252480749af8f620c242fc89af098e211a4f8cfb50a3526be3d8888f0ac226bc2ee85ab19d6403c2598949809e313c4a48202935f1ec44d7856b111e3b442df864b0ed6134c4f88a07052a28245508db9152d282638284d50ad22c2a503c4d51481280e28e851b13f7013c76f839893e32bc454590570ecd26be2b5888189a63ea2370c0250052116a2b5c7b1111e0c242fc81590ad626bc34f86e10b7e192c3b58a03149617541768847110205fc65786149103159c3f146e18b7e193437088808ad705642df87b1111e1934370869f11023b442df85fb0d5e192c3b586cd0d66280c4008a9f14960a5418f8705181a3ec475887671d1615ac0cc88a291032bb4740844f15c91ec63d884c7110125fe1c08eae8f63223c3d88f3112fe27f444789df140e27aa4bfc7b112fe1ec44478f3109a627c24fcc37b1ff527c6447907d13c1265e32686e1132d1ec63d884bf1652223c57989f109162c3a4f8cb350b7e0c244f88a4f0a2a0a542df888b1f4e0dec6758b3293e31d6434985f9053a27ec59989cb088a27c44454837852a25da3d8c7b113f220dc44789f920e6124c57149f9911e2bb42df8a07160d1ec63d884d313f1281e2e68c02940716fc32686e113cd27e62df864d0dc2279c4fc4a018ac2403a4fdc7670ad213f473749f9a06e41ca3d8c4d30b7e19343ac86470dc21a4c75c888f15f210041bf8af70ac2403c0f987b11d0127de2b0852293e30dec675424d8ac209324f3c4491d01276600d80290731272e2e184ff1d45271e48d854d1209271614a85cf057126a6546849d14fd2686223888a933b26845638ab51339269e15283029343269c49989a0934f2b9457d8495156d268e1db854093432b5c2468b16933b2bac2488abe933727f424989ea9333135426989ea932f27d47408a02932b0554015498f89c613846e649879b9e139472442a585460a94015498384fa2d3a4bbc5bf1d89258e3ac87011d01255e1b484069293170c2fc82a30a0616d21bac4cd06e92266839849d1581225627e85691cde3c72447c4cd11030c242e185f9191111e62668101095211e2439c4d5152d211e2b0875e90873fac30a483b8a8614fc408c439076d0dd625583749017173c52447c58c961b341a346978366223c0bc464189fe147a124c249055d0fee1b4840a815701fc3de83fb068602ac501869713f50fee0558409086e08ac055840b06d20ddc20484371d520d0c1fd820f0c821a7c8099023203a21cc2688b1b163e2bd4562469fa0522c9a320c0ab0c811a5e26889f086eb040423c40ab80fe131460a807f01560dd42c6c4ab082f0bb4749437580fe171426280ab0b9605641a183fb0b1a0dd44e58847140628240d985bb13890dd62df84c508a20dd483d85bf0c8e3ae437e8697098a1144556841712ee07dc15685910a2612ac61c46978b7e19343348e23082f03ac2558c6a815701fc262845102b20d0c2e283fb01563efc2b18561082e211c4ab83151085105e2df84c508a217147df856302b20fec1ba8417113a210c4d444178b7e13142e28fbf0ac2158c0ac8417112a20ec2e481f70c8e3ae4524848919fe31aa20bc5bf098a11441fd9073091231ac23880eb06f6193433486d702e6139c20b40ab80fe05641a180ab1422272c4238a030b7219346e886690912226471145cb8ac630622c6c5610d2d02ae2df834300fe05644b189490ac602ac44e8ab3168219343348e2301d631ac24484a91b6a10fc57040ab860e1314228815f02c205642e285f90b1a41cc244849318d611c40268369080e02ac0538e9b102208dc13582690f8a078c1418881153a2c6c58f85c70a921a7a2c6c4c508a217142fc8b39101617242c689791492))) (q (q (ReplayFast.packedGroup 6 0x12d42c18555030605fc6d049a9941e26a41bd80ff05de132c2638021061e15ac2b088e5005228442c182830aaa12d44ce8c290e961bcc6e58b2b01d6119c5764a0f81fe00842b085c311ca132c00e818302fe32bc03a828d17cd239601089a90996131c18782410ad615840b68399005a08041368283133a12d461487530da6283c1a3833f032e19bc4728d8e941f41cc4cc49a981fe132c4d48a0f1851284611f826a941f03fc26589a9098e0dec5078aad15d9283e3a586f308c22a342698a8a9267071c59f41bd9fba114a010c1bd19d624cc1c68561201e013c27f80211b72080c0ef8489156a20ea499c9fb037924b618d90350c4906f66dc8021091235fc0de47679572123c24d8a80837b06f43b38021091204046354767933a00820dec0b701fe00846dc81bd09121d9c2d78c0a8ecf158428e8bc102d602b45d9892c837b26a44998de5116900863b38ceb0ac2403c02782030b8600842b58db91bce06f45b485751c1506f671c8ac51f0606f467a476781fe379c3b385c30ac238e438088b51c46283c478831b128a251c49a84010ff1283e55989cd15622984551822f0b7e15a42008c5c8ecf379c07f85610b8638e438088b51ac6240c478831b1bb6283c3b38a109c770a5c6e64e398bf20c245624e2382023eba70ac0eb1f5d382e0de84f09bcf02dc07f8701116a240c6f2c8f1119a16fc6edc2971bb5378e2dc8ef49bc308a44b04ddb91e2251c18d8f369ba3158428e4dcf9e0e02826e6c31b05ed372e0d68f8d185137267be860e841f083c20349fb8ac227ea499c5b912663bd24fdcceb13f6403a0e1c043038536e66dc8c8a9b87013c28d4933938e12644994db981fe13342b08db90af636d44fd8cea9b73158480780ff0fc636d67e88290971b029c14840ff8ad615842e1830d01fe132c0e68ac5032236d47a18b8c81ff0c342b585610b8603fc2668fbf1b720a2c6e18bd09b73158426681c51b6b170c186860f0b523efc67a8db90a4103fe186856b0ac2170c6da80ff1f7e183c6e4828b1e2537260e28db9861a0644689870c81ff07146da856b1b7203fc18685610516370e13481ff047d2af60d4816a81ff36d42b08abd01fe080c01485030732146a55ec4c71b7236d45e0816b014a31940d38abc978300945e04db9861a02dc1458359133a0a2c18984c714aa15842e48c290e9239dc7aa86149b6b0c342b585610b8636d47df860f0b5214840e28cf599ea064468980dd1e8601340508db786d200aa6dacdb50fc6158480784c70a463ab42bb80ad02d536d62b0856b061a2f4405b4da581ae04325e8c28b04d92ca65e8895894ef41dc1014a3995f6281456b8b2914ee0e0451c86249a2700a401285f702d63c1c0568c599eca0282587c4531a25295625f8b0f09aa2ca24becc5905dd0386070897d063e134c52a46298c520aa26d0cb3d028e017c0154d7f838e13ba6b1c5bf1e61331616e8c59825e0b9253ec5d518b115ae2b58047198a29f46758561011a34660658be699ff0c6c1a04cc594fa158459b85228ad729f44fb45158ad61454579472b981a1cac62c4cb98b4e3f741524caf8bf20bbc14e84b506da0b3c0a34c4b922210fc49e4a7d8ac229f46254b3784ba160a531c99d14c51ebe55f87af159d298e6148b371f0a298a644c5e114572ce42da4a1d943a28aa509c31b1425312e5b680cb0b0530f653b84d514e130e60188068972b1e4c5ca88d0982b090411d4c11952a0c6c5354c0385c22fee07385b497eb029419a4be79fa215fa5e8c9bb045e28425e7c3cd07ce346259fc4a509e92ce614f8b38959701845654b3d822a051a59cc2a1005529f653e825d191524b62bb858091cb239449589070a9a249a472c4db09aa24b23c9c31f0646239200bc0170f251ae635c80a0911f17244474b379332274a59ac0591b4928ae530832314552bb680d8aec96630e64280851c94fb01245984a7b94fa15a453d467b88c219ec2238b06966705f4071814496630c3c2b085c30a3a16a42808fe69657051c0d3811502d5277670a89dd0922273a593c8d91643134c46d4b1f8a9a22f258dcd7d1c6e104471d4b179a3a1ce46be4aab8b660b72532c31b1c160be2531ca6509b6298a541c5bf17f5285618d8a14935326a45438a95092e2aaa4d4c9a9093612645414b0d838e13ca57fc31b05e92bb657284db15d92486269892095ef123c4604a1d863e0c6c50e40e19546134c55540df81be03842da4af58a561c5a578c4cd08e605040c841c3838601d20ddc1c303752b8e0d2833495b7244448f848d12552b6671c8d7f082238f256ac297052a2862566cf851eb527864f087049597017c054833505b527064e184db13812b1e2dc8c02958b132c3074abd896a051a0a9c153015d2ae653f8495151120e605b8839038e331405b4ab7814a0cda55ac5a5181520e605b84a510712abe21b8cb89133111c4904839913220e2556c449088e2a5a550c4af09e92a6625885aa94733dac33d476d8eda1c124cbc3e716b120e654c8aa102b228e42b5899710712a86575815909b62bca54cccc9016d29ce7f48614907320e45824a3992922c3a2c5c6d91fe115ae224858a816f02dc2b58a3902b21ccc5914a3982b228e405b856b1492134c5844a498b7236da4faceb706b5266e22788a8816f056405b892d09b6248a3a3c5050e8d) (ReplayFast.packedGroup 6 0x3cdc2c14f43879e0f0c6974f37819e3cc602180749cc70f64731497781ea41c44bb4f1d8996071c5504ac78b723a2a2e6c5cd158d3c4e26484ec9e1f03d44bb4d95880238aa250c4a109e932c61c78cb11b293c1e13c86209e070c6c317472f845e1cba77cc5a70b6214f2029c3d500a51f160d987c49c0f13fc2ee85431f0e403a679c5a719e51d7e6a2850d1aa11cbe2b48e068a8b15147ad42a78052009c15345578ac61d7a1bac5bf089e10041ba872f0aad3bd61838ef5046e269a77ac16100553bce2b283951ec533fe1358a738196022a14cc31b14e633fa076c29901da0aaa76fc6a909d93b265bf8ec919c13b5e1e78c489d930f3c6664ec582520b7a313c6270511085e0ec82169d670bbc65348ad915a24da2c8c59105513abe2e28916839b07342774ea3891236fc2718c2e9d4313e47ac4e8d817e2822398c5c30b8a1cc272dc4890c0a170472d892b093213b44914e898c0a13b273dc0f5104d39be45e80f5103d396e2e2891295cb171443e89ed01ea2b92727c5e105c90bee14b822f05f538e62e2830f16c538a62b2851c90a32ce44284e238b8a17dc262860e9c17130c26581648ad700f42b54de798b20da405042f586460a6c17a4de5899a11da6edce190a5637c2555c5a51555373e2958c8e94bf297c1918a288d2b10c434a4dcb816601a26e4c197018619426dcc4a31d79369e4a18975119936860198068859b089411082cd1db1363e25b81649aff120424f4d7d805e01a268ec4c9167d344e0b18cfd803233f217bc29b05ed33f6013839a99e301041048203131f159428d476981861da24c3c98f130d32be0f3821e994710d41b78324991f2f2c1d48c5d801a004c3944c47899233f25f3c5f717cd30660278db6934316ec4d04acb891e2b2a395c05f01c600aa1b0c5d50e5500561b0803b0029302e02a8c46885310a41b283a68eab06743aa4be7898e1d7a5cfc0bd00d12e4605d82b3006233c25c0ce3f1c6214ac6fd4b73899a302a598c0f51f152546266810112a11e7614b82f68f371e7426a879a96570f2472c4b17871e3fea587c06300c212146fa4af1852e187a576c4850e212b2e614874b0de63fc24d7c229135d2ae62f080230b620b9255ac56115630e3c7dd4a8d8a720882531c0b5173d03862b280e09473131465143158b7e0c52515c5f91a25283e2ef82eb1f4509862df82608c43015c3104a0987b600d403447119b4e0f3c74e87110022000c5c042498c96191c3668eb904920d1a4fac5bd191d26a675b89f511cb182c2bf48d1809a0e623f5c4a516e51ebe16485b48ad7031c04644558a020e3428d41c39662148a0dec5b10b460b7a0a9c5370b6903fe224846481470c6c74540238bc2150a010c56b01fe0084187802302a633ac1ca8561201e07fc0de80a3071a13fc26685c3020206440e1837908aa2b2c3c9c5e108a628aa22ac02302a633ac2668021061e15ac0808191038603fc1ca8561201e07fc0de80a3066607cc120816d151a1e4c45b88cf1dd223420dec2ef020217840de8af083df114422a816a82a7005c010856b061e028c0a98a0f03fe008c10084cd161d054e051802300420c3c07f856b02a607bc00f80a9159604040b5845115e107be07f8021061e008c2b0856b071a03841ca80a308a600ac07e80e315e23db411082da82a703fc01182ef002e1584010856b061e13341c680e1072a00ac07e819103860de426685c30ac23a2401040e18a0607fc28e40a380461334558408983de08fa011c0a309fe158463f8ceb0042403c100839906ce008c6278ead03fe0c3c07f856b0b860384472823f04d215540448dcf0f5d038605184ff0ac233ac010900f04020e641b38023189e3ab40ff81f3061e090407f856b02da170c2ff84c70996054c53085550f5e03847c38851144a0b542ba81bb096a0532070c5430bc2038425a870714c51ebe17785e110a20b042a141538046419c2c1828d1f0e15042ba8152830714ac48740a38ac2160c010830f0ad615842e187af03061fac4728aed0aaa0084187856101451fae2b085c31832283a0c1c183098e132c4d481f30fd6267425f8a0914711fae2b08021135207fc10087af03061fac28d8501132926a64fb87af83061fac010830f0ac2170c75689a9040207fc2aa8f2b1b6e0a14307818300420c3c2b085c313523cac2aa87eb03fe3ab41008db7050a2b141cc836706f6131c25a899d0f5d0386177833301c126a6010830f0ad615842e18ab5183226a2070c0e115192ad626584c70bfe15841bd81830b8614742d885a30a022d4c02184b5133a0eec3d7c7070f5d028e2e184b5133a028a0c1c021061e15ac2b085c303062ad455c8aed838e2b145c88dc90bee03e455e80ad0812028255cc56b00420c3c0c18ab5135207fc2b085c3096a267455c82690aaa028a55cc23d14c12ad60c18ab1804223962b090528307008418782410ad615840b684cb0306239425a899d135207fc5308555162d26a62b0826b13521472472c183099615ac472807f096a26746be8e37082638a2472c0210306132c120856b0ac205b4472850106ce12d44ce8d7d1c6214742c18e3f0aaa34741ea8712951b35d439c8d14950315dc2bd4a61847e09a2507c56104d614844d4c503047d060e4d485610306140428d4183804203fc17789a909961584291820103fe)) (q (ReplayFast.packedGroup 6 0x3bac32e81a5173a065c0db8b9b09be0bbc09d812105622eb45c58ae5021d06960d48301066902ce09a8133023a02cc0d2816d0e262ea2059c5970b3e0b7c6578bef1736324c62f80b3056a260a0d2c605034a13b40ea4ba397ae0054146828b04822ea4389816d02de30bc7098ca1174318140a084ec972f3c6431880668e8b315c629874507b632ea3a2cc5318ae1d141298da91892170c2e28f67017e01545d0840f14122e94318863b0cee32f47888b9700f22ec4830842704f62e8c22186d506be135c1d34cbd886e101a624cc5318ae1d141298da9007617141208f6f082210546248cbc98a7315c3a282531b52170c2e28f67002a315c5d48c570e8a094c6d4803b0482314c65fccd1082632fa629c5c5189301fc0b6871280ff101c056807f02c51d166288c57172600bc00a80b3051601a431d867704821c4c0b68745051a10546228c531892108c22184df1c25314e62b8b93005e3d641f58c53198f10942708b4698af1d140be8c57198e097476b8049188a41847514ed7851a022a62bccc704ba1d14032803b0b8a0a3462483cf1dae0fd47ae8c57177a0116022810698af171462b4f5d82fa1d1276bc17d176d36fe02485c30b8a36fa663c25d18a11d161458745017602cc6078f69171d1d163a28cc7078232ec12e8c4518a21cc476b4cbb87823d6465f83cf1975331e3a285c30b8a0a2c6638c51197e3da4129804f1b520e7a663c745007617141208cc71eba3dd46128ba10e2605b40b78ce917993dd61298da91edf170c2e28f67809e0e7a7aec5c5181e31145c9871302da05bc5de8f3f809a041a6dfc369073d331e3a2825d188a0124607803b0b8a3abc0348031177a06040834745851600d46df874504ba31441ed8069198e18ea751c40f1899331e12e8ea318a11d161458dbf006a331c3a28ba89d5f18ec751c6770e31331e01d82411d460f6c1e48cc720c2104c6684ea39d4610546284ea38b8a1c4c0b6816f19d210545eb4dbf981e30bc7b48415171d33ee13f806a8077037401d439d89be2d1c65040938562087a01dc03b00ca170c67d80d50b820a2c1ce8193022606840a282ef0562024c5de8be3181e00c40858cd98176054674e8637002a01a2049c03b00660e74089828b0b8200ec03281a1028a0bbc15881930126035430285c5199613c425a83c102a201a479f8c0094b72a342bd4151873a00ec0d08151051a0f0466c439d81c603542e18cfb0076024c00f8f9b1996009c00c85631b7e31445de8be300620e741e08ea300d20df4624439d883e170c2e085c5073a31141ed8a5b141136fe01d8093003e3e6c665841f0b8217140198dbf1d5e00540348a5b8c7619dc52d84b49d5f00ec03280270032170c2e285631d460e7c1fa4dbf80760354049801f1f36332c2b18c011b7e18c47758ea30106331a751c4390af536fe01d80151b41332e05f80bb185e05046504093999600ec03285c319f603541458c53006633941588115029630140498dbb82163a7431b8cb5802a01b2049c2b10136024c0cd8b4f196a0b146344ce58b8236ea665c4890c0a13b458c4b47817e2d1a58cce5b15cb17045728eaf091e24f2572c5c10b8a122c249891e90b3139c491403b851a006401d80750516170c67d801f0b36165c2e085c50ac615ec42c8575015e044c6658ae50a862c641f683ef05de30fc64b8ca50a1a24644a1848f12492b962bd81130aea00942cb859f0a72087c6728e891eba0b7c09b813d02a22fe47518cdd180a2f6c6df848515c93a8e751847d12453d76012821f003e0b1478d8ca51d46248c5f784851931339608985970b3e050c0d482de9997064c29283c101aa33847598c090562042c33186df163214e46668423075a0ea4240835f19ca0fc46614b198b3e06a47274859851600ec01285970b3e088442c8eb3022a0b8460481431ec6339242ccb19004a0884145803b0b2e167c2b18f5d1ec2216408a814305c121662b1828d003200ec7ae885897f32fe46658f6388fe396a7b0c5c105de32642958c5e9ebb15ec0138b6e9633158c2bd802716322dbe21c8324963300ec2e18cfb16322dbc0a18c3e96330a3401d8b6f003201d42e183f1028604b464b8bef193214342428b1896df0a3400c803b10b301d42e185c510b20fca01dcb770b8a170c42c828b1cde04545a882b10b8633ec5ac80d504822dbc01d8b7f0a1a0674085865b0cb210545a4825716c2076c0fe4e6f8b820bbc5b34cd98b8633ec737803319b139be05f80690c7619dc01380190b86171438c808b073e2e3c20a8c24985710440b78c2a99b300c45de4c579cde241261bcf411e5609aa00ac0151eba0f042e185c5072e32fa00ac28b04823d84032805507be0f241f08ce5199a3acc1588f67025e04ec0a08f6317ba30dc06b82b30c7a3a745d7825704ba320462b906100f2076c00a8cd89ecf3d841f08ca69ec33d747b08b769ecb154c4a04eb38b823aca6d4c029003a36a27b1cb5107c230227b0cf5d07820a3403a8043197e3d7467083dd19ba050c6504f5d9eba0f641eb83db19ca2dfc0a18ca68e6301243984f5d8782170c2e2839719860f9c1f18b6f1982050c64b4f598b8617141cb4cbb974232ec830841119793d5e00883a69eab06a418141c1838213ca50cc31b063e2862509c31f1425092e45d824b11f93d1e2df841c9e8b) (ReplayFast.packedGroup 6 0xf45f7812d0e26339201eca630c8619740b780370b820bbc2e281950cde1da426f8ce5096a0fc4059403985160054158807f1cde06b4302828d04ba1a3401e8aa11632339409681fc802b06b403f828b0482005406d80391cde2ddc5a880c3032a01140a28b4d058a18f406b8b6b1692095c5b08425034901162cb859f01b60a2c03f80391cde02d409d82df002a00ec3038563008a30dc10e815100960c9a0a8c015051601fc01c8e6f0ac6181c61b821d00c2085a022c5c5008900e605a8139002a054405a814301b6181c2b18233195e087c5f78c3f178e09ac63781d700ae035c15980390d1a01e432d83ef07e2186464c835f192d08ce00a8151016a050c06d80610b2e167c303828d0ac60b7c0fe801b007a088410bc26b0af615d411f832f1f3507f60a181ad0c0a01d455083ef07e230fc65381fd09ca32820fec5c317de326464b84850c9d054602081da81b702d403f812d042d02d60d6860509ea036c0d6807f0c0a02d45bd84f516ee2b9442c40b5826e05445ed81ad0169054609b85c10516005417782cb035a090405a8c0502a20acc3468663078219dc38c8cdc83b7170c5d5401580fe00545ae81db18d2317c0958f6317c9076e0a18c5e802b01fc00a81db03fa085e0978b6683fb01fc0d68b7b016b02d458c41db835a005409680b50256036e58c8ca4816b181427740158482005405a80db03b6050c5f7863d0272050c5e341db82862e6a06dc0b5002a0a2c12080db03b507ee0ca8481021d076e2cb859f19ca054409b82e081b7036c5fc847d1cb502d606d801500fe165c2cf828b048239bc5a88b7116920b840ca80b50c7a2d3409d8b7b0902043c331867716ee048621184e70796110a06dc015035a01fc302824101b604845a88b490c7a2d3409d8b7b09ea2ddc273870b16f5048600a80db026e050c0904189803a0ee2090c24102a206b43028607032217042e284f50242139c0c48b8b176a05bc72d8871091e22420c4c4e7035a181427a870a82a32eb4602863d17b504865d48bd70c7a300206dc07f0b2e167c146828b04820b847378b9b17de18f45e3803f00ea0fb465080b3882a325a00ac1ad00fe18142cb859f0516005405982e11cde1a341f78aa1194a236c2738ca08167167c2cb85c10516158c17782e50af6018c21c81a91f35005600a859f0b36097412b81f100fe00ec2cb828b0482150c06d80b3035a04845a88b6116ee2dc40ca82770186108c6e741218c0a167402e803d0d1a050c0158aa107e62fe41b48b190a5633542608c7d0cfa100449840b396fe32046048ce1199a04dc03c8277032a030c21180b317b9036e2cb859b0a86167c1708eb31ec2237a059c0d70c4101fe09080bb01660a2c2e082ef01b60b1c16282b100fe095c3a280330076090400a8da10c6218cc7758f190cb205445a7821704fe14940ec863f03fa3204295850d190a31d463984390e9d05462e28be5056601145df412181660a2c2e082ef01b60b140c482b100fe095c3a28033182e304c31f8f190c6232d206dc1890516170405982ef05621d140198121025e04ec06d8c2117722f7c0cd80d71b75036e1ce80b3024204bc06d8bf304f2065c05d874503b601e403f8033048200546048da10c66302c32c81fd0a1a2fdc6df842b17f9036e05d8745073a076c14585c101660bbc090813b056200cc2db8241032a05445e48279002a2f746d086310c661a1c77586590466042c08781fb03fa0bcc06d8f4f0a161a94243861e82a302ec3a2828b0b8202cc17782b100660544159439d8516170405982ef024204bc09d8189056201fc12b874500662fa45e18c1719b20aca090c1890516170405982ef00fe095c3a28065007617141ce8121028e01160c0804482430ac409082cb17722f0c5e48bbf017609e45a7439d83120a2c2e080b305de0ac403f82570e8a019430280eb028e0b2c1ce871389ea2c621cecc3318fa31a405d8277169d062605981411d1206220d2c0791e0d0626145807f051a05f470940b380fe02cc0be80b30e8a00cc146828b031204a453781a3194a107c1ce81d48313171401d807f0166062412b8c6f034a1d120e3c01b011506965e38bef00ca052c6508ccb00aa10940e386310349071e0ce80d700f23bac36a8da5010609e413b827b161e32646498cab08723c6a0c4c189008906962e185c51b4228241e08397192d02ce60e80bb0e8a01fc12b8c6f03b600cc12082270c6619640fe8033183a02ec113863b0cee02cc2e185c5072e0f0438c8ca08167325c2868ca680ff1d14019828d0516005405980bf00d218c4775807f1736170417781a505622e1c0e38141025e2e3c1598b8a838f18145d68e5b15ca13d40e38982834b170417782b10c0a04ec0908133175a2e2c27a8ba1171d01fe059801500760904389841508220694145828d002a0904389816d016602fc3a2803300d210543188eeb007618142e085c505de0ac45ce807f020e04ec0908133009a13d46128cc117ee2e865728195021d01fe00a82410e2605b40598411082a00ec2e28bcd00fe2f4a5cec16d0b8a05bc4c18c2b00fe30924c1cba11c2506960b685c5192e327403fc36900fd02ce00a85630c0e1d140f9826b00761714146828b04822e8c05981a5020e00740268ba90b8a01fc65f41a5806617040b68713171e02ec03486310c6e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8846ad8a8d1aa6087c1588525032635641e881171a82120408786630dbe0eb42118d56969312141d64aed96a2357467380bb1a9e064c02a8aed05623e1c6a28033044a32bc11385391a9218d46a9842f13052bb65a88d5d19ce02ec0c980ad15da351401982270c623bac087848508fe354c6ac85391776328c6a88d55081e355a576cb511aba339c5a48aed1aa52d463098d4e969f32bc03c8d48969314e47954aed8176121421787111aad1a2e39486d5000a1a2a52dd0611aa9081e13f841f086a355c6aa83e7017e081c035464183ce3524014827b1aba12146a9853916dd0e8e13d8d5d04de352c3518aec830706ac08d40658562019402d8423017e2d2431886351e223c6452d81831a820e8c6a382c51e82353c3208d4887470f542958b82830701945a486311e22296c1ea83a3059604bc6a383f703052d261e780bf00dd296e2118ce70a4a0f3c1d68a5b16912b466578d4894b7339c1e780bf0a4a1c3c00380690c7619dc09781271ab204846a146418336260a1afcd410b6e350c36e80cf05620884292864100ea0f0452d81491dce0fbc6a88d571aa60d7c21183a90db63a74242810e94b7033c15882e702861b8c6ac85b71a86355c5688a5b1aa52b4606181fb0ebf048433b86628c8316dc6a18d5b0082010c3af86411aa235346ab83d9028601c46ac84e709e62b425a6c0d114dd25ae03082d50b6a0db4073845308b51c863098d5c801f066c02b82b50d023cb47998f3b001e086a340c00900161a0236ec195032e0b5e6a082d71a9d1a8e03c85391aa6016c05880a7014a1c8467380cd1436355c6a18d4b084609bc1218eed050e1a8c33b86dc8e4314e46a98d5b016200cc1ea80690c6218e439086a11a9609bc12182868e43355c3908423084e354c29c8d5c8e4303446a18d5701620294019852500f22e245c3896b1aa63674390827904f6353c6ae85330a6e2c645a4c4851a812c6616b811b01ca2fea390c0550e421b546a081971a9e0b5c74a496b81a2350c6ab80a70066356c1f3865b0a4a07cc31c863b0cda19dc6ad83e70aa225ac3af8bbb1ab12bb66ab8b49019e339c6ab80d11a862c646a38aed1aa62d341104aed81a2350c0678ce71aae02c45764b4d8052029c1924b498842108c6aa8ca31aa52c6603c8277084a1c82587c4850d1d0bce0ce81991a82350c09282f319cd12e6788863f0be212e46a98525075a0f546ad4ae5850606b403980d2952b10946214a63884e355a52fc301195929766a68b5b1a89286e02e80cf015d260e03c82791e5921660938d4c8eb704bc6a64745884a355a389cd4d0596351a385c36d1db51be66a682cb1a811b760ca8d410242193a35fc6e70e3119f61e585428c9f04b46ac44ef8a56356a179c64f00b6352c062803300d218c478c82f31a8e09c40ec84ef0426357415884371aaa3c940ce8e951a810bce3278d4b018a00cc03486390d4218c478882f30a4a19f46ae84371aaa10a4242847d1a821a560948d588cfb352c06282751e820a1c1218d4885e73bfc6aa843705e63572131c0cd1dfa339c32780330cb5058e0f381df04c6355c211805b0b6e350c33e830b04d618240c8816306923532347c11b1a81058e0f381e9004a0c0c0b1467d83ce077c13180cf1aae006c03a83c11a9201e4371826b060e0cd438c8d4f0cee09e46e441eb83be3514343801b00ea356c0f583ed0a3e1d7c79a80290cfa06846ab8d591a86139c27989368d0f07ac0f38d4903e6029c0678d4b04c6090c34383ed1ab6147c3af88ae8d0f00a41db467d87de0edc05380748cb702fc0344659818a110a327c3cf0796339c09f8d588c870b2c6a6423584f608d231fc2c51a9918f61f68f308c6701e480f46079d2235222dbc13d1a9916762968431018a13bc6738d4d028604f46ac8d4302420f2c2cbc6e91e5211f41d645439ab2142e0a18d4c89df031413f83cf0d29136606081990a52135c03c800b1a921d6c1808c1489af09c402c87291dda075c0ee82411cfe3522243c52919f610ae000800b16bd01ae03d842100d50ee62cc8d54873b01bc67343279e3e3502179c0131ab50ace7a08d488027149c1e68275018a108c02d8b8500260ea436e8f290cda19cc374855116f2110c3ac869317da1364796401384ea031429383cd0846016c0068013075a3ca43748f2d040f13642214013801a09d406283cd0846016c00986e91e5a135c221401386be3544009800704ea031415982870482149c1e686351e761be403482150aa2339c6a385090086081c6a282430d1e3522159c527079a0314211869d0d463ca433b8f93075908ce6a6812b025e339c1e98d58842f04ac6a641fd8d7e1e720d2c30f010a06420a8c47316e632ca06dca5f063e0c6c50d40b5944e0c8c52e40b398a2311420a8b9280ff0c1c7aa4045952a219407a89cc807b3c146cc403b8072368c2098d56807310542078d54802b01fc00a803916aa00ec0a0812716f63d8c5a8403b80fe2d9c01cc015007204f40a1812b18663d8c5ef4039802a307401c813f194900e600a8c1d1cb6049423f8bee802b01fc01d85c10b8a0a34145801505620bbc7378039007e047c03a810702722fbc1e0816d19ca065465080c309ce1da433a86770242110c64c842120c2327201cc28b0b82005415882ef178e090401c8b9b00fe39bc0d686051942) (ReplayFast.packedGroup 6 0x108c1e1873e803f354c6a382710152107c2ce8d5d086e3554152801f09de323a00fc199033a350c6a085b7003e339c048842883470a0c02d80a9083e077c0f38d451a9209bc17981a2875f352c0878439086a35746aa822103be079c6a286891a910b5e0ce819f05ad0c9e1b3836f15d90b2e1128d57058b3534159c2b105960b146a082b31a9d0c9608782798c6a01ba049cd4103360c9a00fc47d0d29003e00f8d53085e003a048c6df0c7601ba007c025001e351c049800f1a8e02440718d41033a007c6a9848504f2035433e8f33042701e452f8d48812319f46a7801f1aa603540718d410122067424282791e660efc3904091801e084c6a3400f864a352c00f8d5307de357429680e31a820674242827900da0ebc03c80910d02352400782b11a9e35341a48e8e875f19f41d743ef81c635040ce801f1aa6121413c80d50cfa3bbc1dfc027004a0efa192c10f01c635040ce801f1aa6121413c8027004a0c942968d5d075e0efe03c807b1a92355421b823f02c210321d7c0e31a8209e40ce801f1aa6121406a8eee864b2f2c62e83ae851301b41df40958c7e087a00fc0e31a8206741928d4701c6350400f82b51a9e09e404a85250e8a0ac46a682891a960d246ab80a90c66181a144c279021e1d1404a85250c6635240718d41003e0ad46a782b105120cec7484289821e135c144800b085a1a72192c01f04270ac4285410b814e0eda04ac027064a038c6a0827901aa107c21a8d551aae067403d80a91dde355c05480e31a82015c20f819d04f210d46aa807b0daa18c4013847f077635641f583ef1aa22824673401f803e038c6a0841f033a355c05480d504f210d46aa807b0c41007e01383b70782042c74e86370cc6339c04a8d47003e352c087806e803f0094351801e812b198c673810b1d3a18dc3308efb078209e43aa82131a96025400f46638216198c33b85b71a8625cc6ab4213878209e410980688eab2e7c109c0050425042e0718d41033a038c6a080d502151c5e29c8580843310ac10c401f81c6350413c80d5003e01b40578a1b016203446ab8ce71a86065408586211d3a000431b8b5a8d47298c5468d5c8d1f35542928ca28d0b0b1c6a6467d8152355a29dc5350a7616d2285c025043d09e63428025043e1a1413c8d5d0502142a088c67d022109e634280d5004a1a3c21c84371aae354c6aa827904460ac415280e31a8212143aa867d9d3e10a2152c3cf0cfa339a13cc685004e006400f8b89170e09e415280e902a509e63478525086e355421c8d530d0a0354012806d047e352413c8d4f0672361c15887171a811a3e342801f004a01b4057868f047e352413c8d4f04421a8c52e468f803e1a140138019004a2e245c382a501d208840a9c53302a51a166a382771a92009411f82771a9209f41808d4e8ce706740cc8d4110b2350a2b9c1991529081e294827f042a1a1433b820686bf178410e853e83c30094036868f084e02a4292802900ae06740f08d4703ce352403c827b1ea619cc2b9855320be35520f0c19d0152075c036827f06be01e403d8d491aaa078421a8d451436339c5cb821486bf09fc02b84270152075c0368f2d1e76086c15a8d4d077e353a084c19b0c6a015c05489831a9218c478881090012004436a827d04e6351c6a5835f19ce3d0429285390e1e354a1afc1e706be32ba159c19b00ae02a40038b5d0c6218d47888eeb021600240088b551aba0c746a984230e1e260c29282b296bb02a45adc06907ce356a003c19b00ae02a40008007000600cc0858d450cc63c5c79586df0a4a1c3c6a985391aba2d5621382811e59296e1d48f290dd21c624b9c3c10e31108621c806d14350ee613880c103b2085477d84251f9601ec1dc43d1817601a20d1c07904863bb20a1c11909e901b60d18ce700da0f046ab80a51a9a050c6ac8f3107ae35420d1c06d1aae068c6a980ad07ca0f6c5aa8d5887570fbc2cc406d9aae01b40d18d530842296a036c3ab1aae02a41e8897319ce2d6c0d08d4300da351c02c819304fa2a525adcd570152068c6a9806d1a8e02b403d80991aaa0dbc0d381a91a82353c007847f076e0fbc6ac49738342350c6ab80a91d5e01ba054c0bf018602a21e8c5250346354c1e88ce712e60fb46a881a31aa6328c01d49738346354c05683bc87a325cc1e84aed9e0a35524b9c06d1a8e09f41d541a38346069c6a0475f878625ca0d1c485034507ee37484428347355c0d08d430846030c3888ce70a862bb46ab80c30ebe01b46a381fb0352068a5aacbbb1aa10f460368d470326069c0d483d0890f09fc24343d1864e353a0d1c2b51a9d04663048582821f030405e80a99a8616dc673406d80da02a46738643021d02a6054806d0346350c05d80550356353c0c982270c6a04646578d490e8a260a08cc64300d902a603680a917122e1c01980351a8a35440ef8221043e178416a81190e1501b603683d08a1718fc6a743d19a820f44576406d8a1601b2576c1a11a850f460d48aec875706a46a7406d821e02b41d581eb00da0d7c2c043ab8b6e35646a08d431aa6120427181c11245043e10f80ad03d6354c0d38d411a9a050c6ac84810b6e350c27184f3124501b65468d5307a2087c08b8d41090a087c08b8d411ab60ac411085250326043c3318e9d0dbe18dc2858ce707aa01b400383aa87a3)) (q (ReplayFast.packedGroup 6 0x350401c819d000b00d46a5801f1a82004c05880a7001a339c02a86d51e5a324459a86311e760014037821507820e9429283bd1aa500e600f8d41002602c40068ce700f2025c6a484050d0500d6048801f1a82004c058800d19ce03446a181950d0635341588349006a01e43034035803e350400980d11a8606546ab80b1014e003467380550daa3244318803500de00e46a883cf1ab22eec6a94091802602c40068ce7003e35046a7819b012240346a3409181220034673809500663e1c6a24095803e35046a7819b001a339c02a801301623244048801f1a82353c04a8d47056a1e3204acb4f012302446a380951aad02760ef870a812b00341628ce68123007c6a08d4f0336004c058800d201a339a01cc3e500dd007e007806d02361c4c00f8d5309de00e46a58271001a339c00f8d530e8a004c05882330c2d00e6007806d023600e43428d4e8073007c6a9800f00da046c3a282b10072351c277801301620034673827d01a2350c0cb8d57079e086201cc00f00da190c08d401f8eb6355c6ac800f00da046c3a282b1002602c4053800d19ce2e245c383e5003e352c0688d43029e0acc16382cf0586351c6a7884704fa065c2928218803f0034009828310b2034a009c6731aae1d1400f8d530072004c6a38271001a339c08780911aa200d41ed8c0b085601ec34740918e8a007c6a980630072004c6a38271001a339c087805500da0d9c0488f2d00f6355421a80ae81270f042cc4091803e354c04983b70126007c6a984351aaa01ec1dd85250121024e0068ce700720f0419240918e8a00e40098d4704e20034673810f00aa1a2a00fc091013a007a048c0131a8e13bc0068ce7007209c408780951ab5007e01c80131a8e09c40068ce7021e007c2928d5b085e025200fc0390026351c0068ce71ab614ac3d2861c8027355c030803905060034673806d1ab60f9c057801f075e354c0098d5d034610dc1118d5505620b5c37c8485022210a400186df0c76017a00fcd5b00720a0c00f87171aa5007e292800d19ce0f9c01c810f0026357421b801e8073352c01c8d5a80d7154c11a4065995e3e1c135405f879e196a01cc00d19ce00e429281b9007201b4294852b1aba099c6a9403980721e8c01c806b0bc2018c0308cf300be0b846a9800d19ce01946ab406b9a9a00e4144800d19ce01846a3805f0cfa353c13e8092807300e46ae806d012201ac6a3409182c600e46ae806d1e6a07746a98ef91aae003467383d5001e2e245c380a9031235147c381df0bc21c2c6a88091006a1b7c31d865a83bb107c0078435076a0ecc6ab8d5503ba00b474d821d03c1077603d800d19ce01b46ab83e7015201545c48b870cb6103c31c863b0c6a354433686770aa21c6422185091a8613841cb8d5908d214ec0948d41033a302c5aa827b1a9e35241a682d105fe0cc20b1c00d19ce058c0dcc2cb1a8d067e76c82208313003467383d50066107c007806d00d218c478883ad16921be4587416380723574036806b815e09fc0068ce7083e19f404a8d53086a355c6aa83e700d6081c0cf81dd1a9e3524180823d03b2351204ac3d50c2d00e60068ce700da355c01c80ae803f355477f86df0c76007a01cc4371aaa10e46a98eff0dbe18ec1f380a9003f0e74006c06d00ba00e46ae801f001a15d4057400d803e00e46ae81631a8e14dc2998d5b019e352c6ab80951aa60f3421185b71a8601b45c48b87001a350415286590dda1a841a58b191a9d00360b18d471ab6033c6a58d57012a354c1e684230162007c292805b0b6e350c02e800f032a062432c86e90dce3ca41d48091075a00341b28d510daa355402186411b6d06266ab85b709ca350a0b1c0951aa6356c6ab83cd0846033c6a580b1003e14942db8d4304e206241df401f812a354c6ad85b71a86058c6a3852b003e02c40678d4b1aae0efc1388423079a0626152900b191d007e04a8d531ab6058c6a3852b007235742db8d4300da007c6a582f31aae355421183cd06ca296a00fc09500ba01b4057801f1aad058e04a8d530b6e350c02e806d044a3d041108f2b0dba352400d8d45031202bc03a83c102c616dc6a18d5709ca02a420f8079012a354c02d8443152a1bac137865d1a9606e419d8b8c831301e404a8d5300b602c40678d4b1aae09bc12184231dd902560c480391aba025421c80730779062601c8d5d0842352c6ab805d001e149429c8d4704e207ac34e8f3b042a075c0ec8d45008206220f5c1eb1a9200e46ae84211a9614e46a382710a4a02546ab810f0b6e350c10b82871a820904572832707723512193c0411f2907ae01c8d5d0842352c29c8d4704e2149408785b71a86085c6a081950e8a18ca04ac0391aba10e402e806d015d00e66ad805d001e025429485271a8e354c6ab80391a8a01040ef8189864e00aa01ccd5b012a149c6a985291a8e149401c8687044100e66ad80950a4a149c6a98d570a52351c036818907da354401c84351e69062603a8e97031102566ab8543012a354c6ad83cd015210c42db8d430b2e048204ac567012a16dc6a18d5709ca07ac49c86a909e107ae21a8d551aae029c1d98f311e0902561f78d4703d6184c04a8d4e87df2d442198d5b0b6e350c03684d91436352a1dfc27108460f3429586590dd23ca479d896c85e710dc50d42a58b6e350c273864e8123) (ReplayFast.packedGroup 6 0x5c0dd4689802e2ce2343c0171f691a1600b8f1a8d07005c7cd4681802e2f1233ec0171d6d02be00b80ae8057005c0154453802e114a339c1f70b2d19b62a4890e8c572afc1c38adc89d318ac274466381ea28ea330c4c518cd196e21183a68c9f159471c405d861e099200bc79b002e12bc02e4063833206da02ec01700c601741fb46438b6e36ca250c4c9094107b62e2802503da11440b241cf839e0d6a205c40b1a762cac73245ad8b62169c2d685b31a65102e536840b1a6919062b389e08c7f168c2d284a7186918e62b084ab18f518ce28181df0a39189e14b86a70c4a1d040f984f71ba1188601f80748c3b22b446242b78c120adc371459d8c0615ea10ac2150702278a22dc99914790ea626184c908b5076e1f68ee082170d9c1f6810a808301040ef83a900ea029c79581db0ec616721e3c3c71cc517c672e8e67078639aa185c27b01ea060a0edc05d0082077c0ed83a9043e3cac2f885330aaa3bdc104859d0c3a178428c82030d1a2d4c14e830a8c3b0e343c9430b8616298230bc2d508ae25aa2f8c0411e56077c2f8821e8c230c1c18143a983be0ea411045ed80f201dc03d8d728b6f121423f8e4488b3107c23a44578bee16d422c845700550ea61d481df0b3b010410484ff19e10ea60ef822103be01042ce851904062cdc7c3859d00ba01cc2f685e100820e2c59c83a9027a0b7c1708f14875301040ef805d1f0e0fb42f8859d0a66076c2db85ff07523432303c48f0932248a2f8c1df144a08222f6c1df0082017410f8209022a3ed22dbc38b1f6a03a4644459d80822eaa2cdcce91e7e1482175c2eb0bbe17b2023c0470411165e2df80f51835150e18283028a7739cc73c87048a6f02ac1dc452d905e1524415452b9cbe38242a98e548a4f2ce43d7450b80f201dc6b841078aca041c0708fb489af11f423f8db08973169c2d8853e8617182c500825b0b050b16306830f11060c2c43c830710ba212425c88970a16135c44d85d7088e0a5c162450b8912122c276889089b307cc31244d7861e12e444b8307061e2174424860b0862403a25cc30f11060c2c43c844710920c1c42e82970b7e135c26c430b861e0c2c183885d0972142c44484db1105142e43288490a161a94277c31b09dd142e4248e151e9d13be35d879c89b3174c74344d7861e13ec44e44b9861e11a683a8890886307cc7c4426384c60d02216c0cd18c910a658f88c8820f10a428d401d804e0074083442b909623f2214cc230402148a210c0e113e10ab6308831b064621320cfc5b1033d0a862d882a113e10a660d9829883073dac15640e581ca060a20fc0fb020600aa206c11510a10486061812088170f347a140bd817a01ba1d4c5f9075110162548288834b166c0d243ef88461d7a1dfc02f1b950d662b183588773131460f41b982f606e20d3c1a71de10ede2de8f9e875f0a8460143ad8ac628421d4c60119e90e8e2658932873b037459943778b7e264a1acc30b17a10d2e2a7904e86772b0426a8ac8866303245db43278b7216fc4fe43258192406217fc04b1d990bce024836907350b8e0d480ae85c315842ba83b30dc90b5e7ff8e2e834b168c2d885a9034903de0d980f6859f12ac75e42cb8ac638e2162c5bd1d0e222c27b89f88587088479585030a39034e1478c8a810b01cc04280d285670fe43a783f6854b11444a841eb861a07aa144c103072211d20f8c21d03e1073626581cc850f170c7f942818b8a32da13ec08102e909ee07a846682e703d40b9425181023a0c128427786122f9a139cbc119d1099e1538372833f067c170411189f20442131c6cb057108f61918970846b003c29f400d9d6e0032119c4230e21089e0ca81b6843316c4150829f1f6a3fea10bc4c102d108564ea8213870e273a103cf3d040e0e044864207870e3cf20f5c2e71e99079e173830506520b8c1ab41e184a60c9a00fc30b003d077606e8164837303740d08164834b0dcc1dd41a3942a288a0cdc4371f9d065e1bb840a831316fc745416ba07e2cb20b1c56320ed04461c3850e821f07445ba410999f20c0a054c5630b05027e58584d5164902761828356813716942d982de80c3018404e409584ee18ca048c0f51fc2119a036c38f08ea16bc7fd40678a821dcc1d883b3080d00e611782f4806b218419f401f8ac6388a009c3090bf217145b1400f8b62168c16e400d861a0d62003c0c3169500160248db68007001415880351a8e007c6a0800300263e1c6a283a315a1001601a8d470006007c6a08013000e353c0028d4907462972002c0071a9e00d46a380050026003c03681e70071001e0098d57006a351c00f8d41001a339c001809f013602c414080071aba089c3188109200d00e61808f231cfe05ac26381a4806b003467380051a86004c05880351a8a019c31d86771aae356c1f38718806b000c1388d4b04ee35241298eaa800b000c00980d11a9609cc6a7826f1a9209d46ae82711a8e027c00f8d41001a339c0028d53006a18c424284b8806b004c0688d4b000a354c00182731a9e09c46a3826314b9001600182731a9e09bc6a482751aba09c46a3863f0be1000e3a28673012200146a38213003e350400980b1001a339c02a8c91000600cc3108d4505623e1a002c013016200d46a580390676189c00980b1001a339c11386730002001201cc091003e))) (q (q (ReplayFast.packedGroup 6 0x1a7213ec555191508d626a89268293052c2168148836b153449c40178bca00d4010856119d6280402784ff0bc2005c22a883b043a34343f44017809e13fc2f085c313b20e6462784b5133a0d9c7ed8041036a272c39380170582052a0f7c0a7015a07520f5c08f0ad60fe20f3c3811115028e2008bd4806b079c01a810301461c04492848f188e246208bc4c30c1d028e2a480350206079c05185e50b723c74257852d1d12192c2fd874b0cd630a40a7848f1236132425085cb035a09f445840a3806a079c08184af022e028c2b381eb0b9223b447e831b0c2a1dbc369814283d717242dc854911de3c0c47f40a3806a045c2bd85810ac608ec1418ee5014623b447e893f128222bc18d872e814716e42a488ef014623fa0f3c03502d5043e0878936822f045c66d803502063d04194830505ce07ac0f3835506ae2aac16d828f025240cc53783f70872328c2bd86090981045e08b8035020607b60e98b74839f074c550416b83de24945248936822f07b419683130c0e0b9c08b8035039e10dc1dc816a83db045c1738607006a07b411a867d086e0ee40f78792846b00d40a8c0ad0aed045e08b832d062615ec304815083df263426a814e82a300d40818607095205440b5c5c90b72192c3b581bf0c2a2614399816a837f15244c684d31261045e01a857b0fe618245b482e706ae06fc0818607095205442e485b91126191c75c84b9022d05462288150829f152449341178c3a26344ff862514e9040e1a5866d0696243204dc75f11cd00d601a82e702060cb40e785750af61604304834d09e200d408183290135040e01a82e70206074c1ab860d09e1040e2f0803505ce058c04d83050f75026e04d860681f739ec48b409b806a0b9c07d80a5015a0cb40df811706ae053c16d809b037a1804306853903de040c11a807512aa053211ac4a90d4107be0a2814908ee12a479840fb8b8a00d417385e1046a073c2ba8f8316d216042bd860903de0adc08180fb0daa14fc1af853d05a20dcc20f42b7839e029c16382b70d1a0e7467180490cc22af20e7c67d015e1d740e74235806a0b9c2f081ed0cfa15d45b4823506ae087418e811d083e0b7c1da8ef8863b178401a82e703da19f42ba857b0c1207bc0f582c78f46344c33041ef89520ecc365853c83db1d741aa414f96d21a3c1968356821f135449240858fda230a028c495124900d601a8747010a01442b385c9021d051e0a382c7029d043e18985b90c5d014629a84a91f02178419a8581021e01441fb8a1b0a6e1eba087c4a90b023e042e285e10e8a14fc3428a1b0b5e141c28283f9080a103420f8146810b00d43a384a9087615d40428117063a41641f98ab90712379c10e85330fd1021601a8747087615d408784a90b8a1784057807307ee0fe41d88531063a0e446f38407022a10343f48689077207bc25480af00e60fe46f38109010a07b2268c8e909a223aa18ec3b1063a393c2d984050d1110ee01a8747087614d605287c88973124c490443b89723e0425485e10b02014429e83f70d96286c26281970875014610e83b1076614d420f86831ee2286c3f482050722014225cc5e10a7e12e42d782e5080a045436a48218d0602a2350c5c507e641641c486a08fd3171422986a0846b178411a47af8aea0ecc21d81970a791d1e01a85c90e8e224a042c085016d10ee2ba83b3087502160dd80af0d060212371c4af0dc51d1e24486030dc7043c2ba8ede8c2f043c303c7010c07181c4898493122d043e257810f038202ba0a9c6030b0500d60a9829d052600d42e485750ace1ebc3a7842b0c2e122444787a306360ee426287471f3203ac3f44153806a159c3d7874f0b8a178430b8489111e1e8c18985f708a2054c66246cb8a0e211a01ac7af0e9e00d44268ef8806b1ebc3a7842b0bc2208430b8035043a212c656884d0a7a141420f85af0f46029c1dc84c508ee16045b48cfd073601243658b8d0dc609aa425c7af0e9e1784426853d0a0a101c425484d8b32212e1dc87a2806b122461487530da6178401a8cc48c2f1d3c3d786170f45211e2d78505083e11ca410c7af0e9e14dc3d147af8e9e1294789874e8f470a6c3cdc54f0f27261449b474f8e9e1c0201ac3130069011e132804704d11d3e3a78773920e123c482475f8a9e23b23adc0151765050e1a0833f035a0a0c0a1475596ca046608c84ec8e9f153c24d891885ff0bfc23b47479366153c4dc47458aea0ecc2a0473f893a153c410409d86520272390c21d00451c5e738833e8e27124c4924183888e03d40c184628e2331c40c642f791a6239c19185b905ee1b142fd470b8c961b3219dc90b05eb1354483429b8676134c26d8ac283970c8c14d85c90a7639cc0e5874b0e921d4c0cc86bd0d621b4c21982f505723de406080948df3284c50f8a130646295a209cd0108261572376c2cb016d1b964e98a4913a11b7e36f86e50822103c6bb46e59c4a10546bc46df9af638d42098e268c2f254c1dc4017802e185a36ec0171e5d115e00b845688b3005c22c42ff802e0bfa20fc017083d041e00b81068a4f005c293440d802e1032210c01708410a8600b82a085c7005c1714219802e086236ac0170e8d003600b800c800b005c00246cb802e3062351c0171de91a8600b8c888d3b005c6114695802e269a347c01713511a2e00b89948377) (ReplayFast.packedGroup 6 0x23741c3827a81e3003c46a409b801e2382028c7590ed61a4c44a4039807210a404d80f10212014408984c90205044e028831d1015040e2dc864712f23ae42d78c0d03e6374204dc039085200e42f2810301e2044c2b181b50992026c08441b5807206d2089c03902260f8c1ee852c822700e4405854d001e237a078c11301e1040e010810281e300e411680f1138d08b601c842881e303c440f80ed00a1072e07a82f081e303c4089c5e50042042601c810281e300e42148039138e00e4007854d0936237c2e785e90e961a9c598882a81db0a547874051801e234a01cc051061603b426680390b8a172a028c051001e0bda076c03901da13fc18580e11de6114c2b28455069600e4076800f00a213fc71481f3058628c45248a2c81db003c1858051007203b42b182f7060e17e4140811302c600e2076c56305ee0c1c2fc82811462134c29b8a2e807301441858109140207cc675839506f615842f28021007203b416184c90af6159c10181df029616942dc875912f239dc38289bc81db003c2dc8a3512b61f343e78a1f109e26ac32585c90bf6107458a8d0f04a21dac35780c507fe0ff42a9822d0c2a0abc0768321130603c430d4039821201441858a0103e615842e2800f0b720b1c2648fbf03961d642fd86bb0d5e3034465894b007226ca0e5c5e5004216e40e542c78bca04240108051140207cc00785b903960b0e2dc85fb0d5e303437241cb92b6213c1288283191506860d680eb02f1044e2dc842b063e242c368881e82130144161890d114a25ec45e4051861604242b181130992014404dc0e108aa0b1c1a840518616042408985250972153c2e284c90b960b5404d842b00a2072a089c1090ac60c2c0d084ff1402038422a8ef305fe044c00785c90bca0bbc01581f3083e3a540b08149091217a43a586a708b6303459341138212068417f80e1061613fc779856308aa00ac2298a0119d608ac2ba800f0666379c2b385e505de158c22a80e1083e0e8c143846b0292044c41043a38c1a11cc244850484bb09742c042ff82c604220d0c1a10a4a0bfa029c05319ee34a41ec8d3086232f3c68d83d51c5d0bfe2a782d5085624dc24e82fe83430424185801f0f35042618583a30ac233ac50084210a6215ec2ba89571d56158422a800f19d628042bd85750ace0e541bd85e5004216e41888cb9092a13245e0888f06260ee408481a1167d0c46199831118b20a02298c4b90841125624a83e31152107441144b992ca0c2a210c3a30e02127424a85e519d60dec010800f106a39b443e842113d90e8e18584b90a620e8c39f45318a9e12e41f183dd0b7222bc20e88288973153c25c880b118d12e62a782d4884316e420e83e310150ea604080f500050c2e3a78a0103e60c2c1d4842112090ea6007853286171d3c25c8a0103e61584007830b0936123c2bd8767145a19044e843738d4a1ac4758430b89721d3c1d48a0103e633ac1bd85e5004215842e183730af6159c00785c90bd21d2473b874b0de614c42e584c306150dce00785c918520dcc3a585930d4e0aa440c88bb116e410c4624533917e20fc46a4531972a1852282cb95111d12e60b183a88843125448943a993f61d3a1cec1a91ce90bfe61487490a7610cc18f87530da61ac43a586a7118e1e846068a7d138a410419f819511450b5600788dc8587003c469854f11b9087627f84550a3620ec10e8016850b0c3c143414b89fe3f6c1b3883a802f0e3400b40d58aca108201ac2c105aa052a00bc4ff072a1fa2007c2ff006a005c0078285020e17242b0857b004e2dbc2c182c301aa058c2b3828319620ac4257811507ee0ed41ce8b7509da06b409e84c305b60c4c1a2c6150ed61dbc38186d3068a0ea448984db15150ea62478aad152e3a0454e439d895e0fdc21b8b75027a37ec7188daf15ea38da17fc0170dc6003a142c0350ac2005c007857b0b06086417f82911d7e2e340678fd10ac23eec2f08a0107260e2c5e08203041e18cc1428fdb13960fac1d484f485ff005c0f6800f802e00d42b0800f0992115416382ff01c20d46229834b883e1faa17fc017006a15842c1800f0992259475f84f085a30d4427842c780320e5416384550b86146c2d785a90b460bfa007c5e5006a008400b85610a0a038416889c70b92058c2c1857b001e07cc100825b073a0dec7568c2d0d720a1c261834a86170c2c230439d8a0a00d42b08017001e08042bd85670bca008416880e10442146c2d885a30d3a12e444781151fd9003e00b80350ac215ec2b385050bca008416880e1044214742d885a30972223c189800f05ca049c09784f2869712e41ce42d1806a15846278ceb09fe3ab41a58c7f191600d46758367144a15d450085e11fb6170c833825b0a620b443428ea50bfe13c2298c0a1050e130c0b4452d8b721534458841d1055141601a89fb0e0212e63b9854d092a249a22ccb8d150110ee343869d0a35005e00b80350ac2181c16fc38f09520b7a206c91309aa245a202c13707f10ed62b08a80873b0dcc185c449088e27ac2c98449088e0c2c43d437398621182142c285191503e607c8b3c86bf0fb40208fda86af037c0a54355a0aa21c21a5c5611ff625bc28e4017802e06d419d432d89aa242a18ec9070926242a0dac54d046a06d216fc4550a3616bc2818458858f148c28e82b7872a)) (q (ReplayFast.packedGroup 6 0x378a077cf1d004103b6083802081cb040420f82a3046e01fc0ee40c5820a03f434e409b88023f1437b409587760dc4238408f8bf21bb2038c5bf15e101b605d823280d70b4c07240678b7e0922003c199000d01962df8d84808f0d5424c871c8073158c140402781d61982009c8c50932316a006c00d004e158c01c82df0026009c3de816a80370e3c4fb4013801a058c013856300722ac429285c5001e1794177801b061e13340a1801301de0ccc64a80468027009c00685630026006a023c579008d006e00681630bca003c17780270ac600e45588525013603bc1998e1d003601942ba804704b63da47118d750812019a023ce1d0ac609043ae804680cb38740b183c10b0203cc710828d1ed23e1c1d98427015e35d46f881930172121c68a841508220fb48308e408037003c006816301360ccc07785e505de01943ae825f1aea387405c82551c0a006c2ba8821032614940358df1012a10442118e1b20c23862035c00f001a058c04d833301de179417780650eba097c6ba8e1d003615d410f8029080e019e2088e1a80cb006c2ba800f001a058c04d8333004e158c01c8ab101de17941778e1d0a4a01941468e230812386c038808b011d019612080479c1e01b402380c51be2075c076401b801e00340b1809b0666009c01c80ef0bca0bbc6ee801b001e00340b1809b06661794177803901de387471084270b020a34292806500d6022c3418df11aea064c13f81d900ee02e4394401b9c4237742b18ab1003603c410f80671c35026e013800d0ac600e4558800f0136040c7c38745029e0a8c03882088207003404d828d060e17e401385c50ac600e40a185750af21a0c081808b04d608dc254810908de072420f41098952114c23a838902b600aa081c039004e01c61c884a900e20fe2078c01b072208fc70b8e050a1a3d92076c2710ead009e0d08026811f10446ba406d995e087c0ef826480d7160400686830a4a058c120800f195e087c0f4802903ae01fc20380ef0666387470d8e211c0a109c0354047847e011a013c00d004e02940538820804f00e4081800d0ac6058c0078065004e180c2bd848909e606b427684c30ace02a414185c900da0d1418f808e80db003c076806d152103b62dc848f155a2a744b18a96811f003c047848f11ad023e007891309b628da013c039001a023c08380190116003c081856302c6179417780270af610dc2578b1a804f003c00680390206026c04781070032022c0328027001e003401c816303de0894056833707820c1c0784027801e003401c81630bca07bc1778107004e006411280ad066e0f0407682530d2a03c62f2800f05de03bc4478dc51aea37c470e80c300ee016413f857281db041c013801901c227dc1d686a30e560774773409b81520032047c00f001a158c01c810300ca058c084809b091202a42bd828308720fcc1bd808f159603b4078409b801a00e4081800f00ca058c2e485e90e961bcc084800d0ac615ec2b3853b013501962b185750e8a2da410f81c700c9053e341825300fd040e30b8038813703c4081809a828708ac00641138b3e16b2047c14f124901b64df8a891526288454584fd06e90036006808f02261584036857b0b061f0c6da409f813e134c80a4113811e00e478e808f0226003401c82a50f2600e415281be82270684047c039001a01b40478c8b0ac215ec0f68db4811f044c006806d0072003c2f285b905de0424380848903d6023c18f870b0285044e01c81ed00db181c00680390e021224036816a821323f42a488fe811f0424089406d962e0e3c03685030e1a27da006c039011e3c7401c81b50e02023c55a800d016e003c19985e5040a03bc1778ddd0c3a03bc24985b90bf61b4c271834111ed003601c81b5011e02dc007800d061a133423c8101038a2db40c8420f8ac2170c75a41c987620fca0dac08f034300e478e860681e73e1c2a0400d814a029c0e48339001903be0078b948137003c40d408f8a4a00e404d8ab505c233ac500820f06f60e4c04781f304e6080c7ca81d70bda003c07780f3036a2534565894e81e725742e6895e81df142401c83c1001e154439281a10b7206d446588190f1222fc0408b1500060ffc07780f30c3106d62dc8ae68343206c45b83a911a9026e0d084890136044c2e785b9102e22bc44f88b30c8e1d6414a84fb1d720aac787861f01d6229c635899b1155068604d8f010227003c45040ed863e2b1a04dc00f01da17941778039013612240f581090226231c37182508227003c07685e505de00e404d848903d6042410285b912f6232c40c864d010219a436b8d670a1a106c20088c315ee22fc2628c6b048e06845504109840a003c40d88b711ba07dc0408d6681373c0401c8109013503b60da8113007203b4116824704a325ec3898936848f231424988c0845b074c25040ed845a232c41680ed123908b62dc86471d7208b445f897b123108b611688291662231a116c4990912117c46282471ea2230a0dacf01022700e404d81090b7217ec36286470dfa3ae40078489022603c440d88b711ba07dc27d82fb1a1e0aa428982af119e08a4149837b01d60c14181847514720e72089c00f116e117c46e41098b72191c37a86fd040a003c08480f1095207ac40d88b711ba07dc0408d688213003c0818737184e214a081c00f116e) (ReplayFast.packedGroup 6 0x37ca0e8cdf907b6342c06381c1882a35aa0dac40f1bed064e6fc816b1bea0f0c6f980c7032635aa0cdc12d1b55064e6fc80a70822255c6fb4179877e342a0adc5f920723b7202ec5bf0bf61b147c481f303122584141822900b903160628020823309bc15040ff863e234a04dc9bd14fe066c42f403b81e20464279803b013610b40ad84ed0c1213cc07f858306a63a4a0adc5ab024f064c01e40ff8b5613b4306860909e61d542c18ebd1d26049c2d385df03ba241c7f281c103be0cdc0e8409b81fe3c4c08c809b0a1206d46b1803b03e613b4265817902b61ec418e415b9d32056a0e9c85701ea28fa0bccc8d02f20b342c7871b0a2505e663c815b9e162c1204dc09b01ff3c4c4f484ed098627f42248d6312c6232a04dcf131ac600ec0f9811909da130c265809b01fe0dec675817902b60c44051831c82b700ec0f9811909da132c78984f3035a056c78984ed0986046407f817906f633ac01d81d315be078c39a8ae108020dfa0e9c38101fd05e65798381159d03fe01d84ed0986132c78980ff15e6222407a81e30df608aa07fcf131ac600ec08c84ed099613cc07f81790892258c18e41798996074c0228d6303e606b42b38879063a10040c680a313c22c546088311147e262467580e10402005a07fc1f3099606b40f186fb01fe056e43c8abf055e1ab4334817904f60804216815a83c707cc676409b836a225c5978b01089203d480b403b823213b426184cb0c1a182478984f3035a159c04d803b036a078c44b8a0b165e2c0422480f51f6611947e0807d0dee269413586c904523a145a141e3813600ec46684f31e2613b42658119013600ec0da84c30c1a18240d68567123e20bc49a80f508923ecc166807d04e21bdc13586c9135e251a01dc1191e260e5c27684c30996183430484f30b561d542c18ebd1d26169c2ef8353024e3c9c09e81dd007a241c0e08133066e2abc0cf86f903be095c810803b103e03d448241d18df2067e26b8642813713b43048c7b1e26046427684c30996182450085670b0627dc28e837b1e6e1d0c27b87070a2a276c4358abf159e2b8407a809b08c9046627684f303a2074c3048ffd09e613b426583a90662070408c80f109861834304826d0d0610e41fb813d19ae0d2a0cdc0f50075046627684c30752066c08c8b6509e6067c2fa813d07620fda0cfc1c109e6074c1d4811916ca13b426584c30c1a17fc7898e891e120a0c2b38ebf1fca0ec41fb8041027a04c40928ad9001a20842ba81e305b6067c1898165075e171c421825f008a364a0f1c04f066e178c0f1820907161a540b343b188721b721d4c11909e60fcc21c81d30382208475f405d8ac601720c8c19107520f541e68d048753374c1f38d0285ff0bfc4ac42e989b6241a04ec5df05d2027476743a389fe17747c3883a802f17842e185f9002e0a745a9439d895616aa1c8c6c51c750b0e54389db1dd2299a119c20103fe00aa001c00300d106460c88d06837b168c2d882c30379011e0238232847b08f44b440bb8ac215ec7e4843712ae3fea037c0bb00dd0dd6481831b11e108ee05b823a86e33f4c2bd4355870e25da1a8c5bf18350d3e7758f11090a10bc7ab808283c71b840f1432187ce0f3469042378b760c820f4c1e902c9079e0078e7c81f32b6c488891f1256111c0f340d58aca17847dd900f09fe0d7c07c80d4833f168c0cf41f1846e07c2062c38f018a146a1a2c5bf06890d2e49584db12690b7e2b082de868b13f45ff4339834a3b8428d42b7856e0312194c5bf118d0c862de85bf13c50c7644e80f516090c4658180f511350c2e07a891e85ff262407a883c848f16ec12342fb891a0bda04ec29d06523b1404e41a183ee068217bc4470bae0eda178ca051b8227a216bc5a11fb10b56272861c805300a48084183852a060a169c4d510f50b361c3846483e3141c0f842c78c7e3b5210ecab104390a860618572853f0a7c15042c3859a0b92152c00f1bc50a8e18681d681fb0c3c07e40c58b5e03146f2419f8b5e16a40cf40df81be166a0f8c29f03e10a0607a869f166109ee040898884e702b42034271905e020445a425f956610045514249849221b4227886e84ab26244c8848b133d0946224889884931124223887a848f0e1c75042358c0624f4495848b123d08ce44888790916220a116c38715f508ae2a38464844b2bac58183a5157d06d60da862a83b316ec39d405f83b22d0a019c03300bd07be1b6834e816b286405a41ed941a2a7a0f5c5bb1d4107a611c8f5483bf0c0c7aa833683bb3c342bd41d994f208bc4d241d78bee3f8a0d1c1a30646285452c41c983ae12f40e48e590796394a0ebc5f1078e395c1e68e5083930f5c1e28e64838f349c72583cf1c8d06fe67f8264836b0e0c1c08b00822f17dc08b41a18b7614420c9c7430e0d06466eb83cf1ba9056e3838761007b06440ad83e907ba0f8c695403b807600f46cb419182b606441ef83d71a75064669783e51cb1056e0ad819107b20f6c69e41919a720f84735416b9a1637d41e78df882b7397472b83e71a59050e11a89388213050c29583c90211000e018802f0005014e029840a828734dc68885531a7d04267348e610aa63832082c3110209040e16b81032012346a082cd1f1c7a0f3c71941039fee0f0c68b40fd8bee131c14340f395f2135457440f1801a)))) (q (q (q (ReplayFast.packedGroup 6 0x37dc0008365000a37cc01b8dfb08fa196c36d865d000e1da201bc3c1014a35ac6fc84e50186066400083f1020219c400381b6806304b46fd402f80620f4479c8d9e800f05b45db4005805e000e0088d91000a36f400180931ad5000e0028dbd1bf2030c0018df30332139400381b702da1cf468583db00dd001e0018df3000e19c431a8e8d1a1600dc1d58df4806f000c6f986710c6a3a346858f2900da0fba002c0011bf200146fa84350db9001600380b1000e00dc0018df3000a342c1be8e8c806f00446c880d70161001609f80068007001c0088d91000a35ac05f8df51bf200dc05c816f1b7a04fc685816b000618c4094834f1b5500161b480070092015400284a9073d00160008b6d01c2001402480010116055c1fd4055809200040458b6d06d231841cc864f05e5001e6fc80071ad637ec27080c700c605f46de8199018606dc33a867700aa1c62031c0071ad61cf403140c7800e35ac031816d0e79001e00380a51b79001e03180c7000e000431e40c79bf637d46fc83cb1bea37ec6fc80b9024a36ac2708423069e3e82052c0111b22024e0b7803680c737ec0088d911a1600c46638df880ab0f2c0498df4806f37e402a8df90412018c1b380a51bf637e40088d91006e13842128b471a163aa402183ed19dd018e0528dfb1bf202e40088d91006e37d40318dbd1bf237d42118dfb079613845a384431a161b9c1a781251b55018e05c84e70242018c37540a59bf20154052800107e23cc2052cdf91a1610546f980a5077e18c431d84110cee37dc05f8df50e320d3c0588dbc817f0fac2cc40a59bf205ac0498208800f001c6f940839b56035c041406d88fa12140cd8dfa80d3322c2aa8dd0806710441cc80491ad500be0da8df8802302fc0088df3018e37e2008cdf900da37d40528dfb017e000421183cb005e1ba43738635142e35ac1df8d0b023e04c46d58dbd09020654008402f80da00bc01980a500d20fdc468406980da37d40528dfb026204846de4033817e00041b48df7176e00ca017c45d1bea00bc68580a51bf60f2c06480cd1ad500be6fa80a51bf60f2c0178069120e04c45ba406d9bf203246b5841100d9032600080bf142d02960858df9019237cc23680c91be602fc0008bb711a202946b5410b895e00ba05fc02f02f63ef2031c65d00c501b68308df68027004c17840119e223bac1d38011021900be6fc842500da37ec270802f023236f408e8dab0246042c1e080be824711fc0ce870909ba12dc0dc40bf817e10942708fa0823337e403681191be600bc0918dab035a0f040a683ed1bea0d3c35f41239bf200bc1e0811f00de342a08ccdf901930324063410b8262342a036cdf9005e04d409c81231b7a342c6d5806d1bea0fac6f98e8d0c6e197406184e5044e05b4063406d826a36f40918dab027201b4685410184f2342a063c001018d00be0808001005e285c6f981c11bf104060178df31bf203260c081c0817b0a541b98f8a805f0004026802f1bea03246fd847d0179032609c8d0b024636ac01780c91be901b66fc848500d903266fe848507aa241a05ec90707a602f2017c02f009a1d82017c0eb08ba37e40648dfb005e042c6d5811902f2342c05f8193020205344e98867035a11fc24f865f0c6e0efc6d08ebb02e1064e6fc80c909c237ea0bcc02f0002188208cc00107ae0f946f98d0b009a01d2085c02f021637d40808599077240ca085c0c91bf637e41e5802f08fa241a066c47d077e18dc32f84e1093d00be08083c1019237ec6fc845d000200bc6fa83f307ee108c5db8131023e35ac6de8dab0172139c6bf86ef03f500be08080c9005e0fe451c873d1d521b7a017c101019237e40008bb707da35ac685802f198e37ea064c46d1be637e40008101018f285c0e040bd80ea342a058c1291b5501be757806e814b10441b48df680d3120408f8daa80ab10546f94007882a37e2000c001014a029c6fc84e51b7a1a046b58055000e37da02acdf909ca36f405280a70d0200ce2088d6a800337e40008d6b0412001e6fc80a7082a255c6f94001800e37d40008df700f603246de80cb1bde016c6fc8193006604646f64033818e37e402a803304b23aaa019cd0b0066376202ac63b0cee0152000cdf9084a064c0588001088501560c98df9084a02c42214001819236f40638d0b1bf2064c05886e91e5200040658def018e342c6fc80a704ea37fc203835d04621c3a003c00700aa37dc1b780691ad6032c05e4069800e01546fb836f00d2342c06780bd9bde09d465e8dfe80d337e4212819301622d140c983be80ab37e4212819300aa1ba431a80691bde032c06781791ad501a60c98df900d235ac2078df3077e042c68540698326031c05e8d0a80ab064c6fc84111ad6032c32c8dee800f37e421280cd1ad6031c06580c91bde07446858dbd1bf2064c058800180aa1ba43738635000e000403441d1832619646fc40cd9bf2109405880a700ee03346d58057033a194433f8415082237cc6fb8ea9096e137423f8bbb1bf503366fc8425032602c405381d11b7a03345a68d0b1bde00bc034863b0cee19620e8c0771bf2074400381e3041310446fb41e380aa342c039859883a3064c6fc80b10c6210542088df31bee16641f68d7d1a15064e6fc80a70782064c6fd83d7079637cc3b18df48327064c05381d11776) (ReplayFast.packedGroup 6 0x1e1426387cb102a009c3eb8d9b0d821b245f6820f1025009e00f81590f09007e3e580770b7e007c3d985fb0c9a327c33586d70fea05dc0948026803f04b400f87f4825b01dc64f412986f601ec2c441258b820c3434881d68247131c2fb8c8282432f843ba41138226231208fc903105e06cc49e411d87763b847ea411b8e0e3b8401e41198b760ca2089cf4f11d504363578590821713e40d041018b7e06247c485fb050607cc3628de104c903fe2fb815a81f3141c39040d78bc20872063c4b1039902f605e80c719920cea05ec907065a03e4479881f018e1e443ca8a0f11a603fc45e8101120a03d4598902d017a1a9435381af036239dc3668705067e10cc13f8eed0ce6035a080c8bd01f223cc0638a0f11a612c4264810118e240b2080c0c7096203ac63582e9121103e606380f909620cea07cc417018d035e003890c818f03c448840718ac2031a001c1630aca01c400180c799d628047038367074501c647588c51d96168c2e385dd1ba207cc038887f01f2289a038c87f14a1000e0638163118a000c177856503ba01c45288b13154e035c255863903e60ccc2db836081af294458985db02c62a9c4758565118a16fc48b84470c4e1b343b58c9b0afa0a0c7bc40718aca058c46281dd018e23ec080891700e2175c2ec8a4280e323ac485856503ba2b5446d833300e216fc27b858f1ba2146c31381f306f61acc31280d70d5a12242c5892280e3248c22382fb00e20dec35284d91fbd04064628ad511d6031c0b1800305de12ac31c8ebd03e60ccc2e386250d4a1ac406b80f994a603be2b4892c81af0aec2db8922818f058c47d831f11b5012e528831f154d000e07082230aca03c449e8e930bde169c2d18dd10a36031c0258003016a033630880c984a6160a025c333209215dc0254003800624e2063c3eb067103162b28582818713f47bf40bf8ac2031205cc1f709f60a5c1178625149e1aac20186c9082502c60078f5a81533b4404d40a1838601241d6409b8b5602362b08ceb1c0e0fac1b383a3201d020e1c885fa80ab25644c482ff03c9001e00384c3017d013e07a81e48097053c2be403b8702241a003c03b12aa170c00385a10ac2168c28e803b094a02c428d89d90176080c1d0804b009e12c417785a7189e272c6b1837b03e612244a28055105e3b8c57980a3160901ae2b085a31405012e01d84a5096202c42b080070b46147428d8ead017202340108ce90185001e058856100761294003851b01762764027803b01621584003804b00d6129462784b101de34342e185b5057e0bba035c03b094a02c42b08007009631fc0508c4f0b8616d401d84b105de158428e81f306960a4c244800d0bd61d2c35382a90105012e2b080070a3600ec25280b101760e641b38ead13b231fc28e8c4f096202e404685c3009602842da802119d20514101806b053a00ec25880b10042158428d84a501760e641b3851d03e631fc05c8583020a29cc56c800d058501ae2e182a70236044c2e581510d51012e2b080070a3600ec25280b10a3a313c25880b11d5a02e404685c301de33a41bc814500d616d2003c03b094a02c42b085a90a06001c0e1804b09960a14101404b89fe140c2b08221016200ec2d480070172012c0469033028a013c25281c30b8616c45a981a5032e12c41778203198a0c4c0d481670152172c1418a730d52014c04d8567120e174c421404f894a158453b81c2809700ec2d485c30b621294058800716a613fc0d2819701e200ec09d80eb094a158405881c303e612c4244851500963a9c5798b05044a1004716404b807612c44a280b113b600ec25284b1119627f44f489f308020e041d28e4c800f023405c803b096216c42818019000e15842918201009613fc11080ef009d02fe04684f0809f40cc0b4814503d20bf4182897c800f00ec25880b10042013c02480190a0616c405f83590472001c0b440bf8076140405884a511a202e404680bf018740cc0a240bf816200ec252801909fe158462784b1011a170c09784f105de16a40de81a91c1502ee6e1851c817302c404685610b8602e428e89f70b5216c42d180431a3a2d4a05cc27d016302345ba40a58ad2232a049c1d31361023604685610b8600ec2758583014a3afc12d85cb0c1e2b8c04940a58ac200ec2c184eb0b860d3416880938176028201dc561007615ea046c561011a12c463d408d8ac215ec01d84af094a03c407c408b8a02148202ac05513f9020e24480830e9630a44f984db13f9020e14e82930d7a27046e689b509b626da008c011120501be45b88a103ee2372036cda7187d018e0e383211c860f5469140558146232a01bc04f0736129c7b340338b5e145c23b40318636079a017c6831915004649e80b70da220ba003c54306560592002c945143a000e6ed8e1e800337e40018df7000236f4208840f1ad637cc0248324800300446c88001033237e405280c309ca35ac0028df3176e05b40db86711e2e001c6fa802f0105001e6fc80a51ad600146f98001176e0124046830f000e000c6fb8c6106ce00cc1cd84cd050d00be6fc8df5005e05ac1e58030805f000c6fb83650c6a3ca46fc80c30022364432d806d1872342a003cdf9000637dc7d580371bea0f040528d6b1bf213940cc80111b2200041f68d0b000e00ba01bc3c1014a35ac6fc81990006)) (q (ReplayFast.packedGroup 6 0x13f449484d5127501262b0812300c6146c2d485b1009218341818b9480c702a403180bc809315841428458803300643b586cd053a01240aa81071da20082024c007122e23d402483130c2208a403f81b3068e0a0c062407f90ee210443a8569068901261a081b310ee416c43a401981f20064114807f0c961614024407f800e03ca024c72d0c9615642df856913c9006600c815902c20124100869d02d50126183856504d606fc024852280330c1c14e856502de0064100816900fe09ac043816482d305a427b816f040237420b4c22901e21cb4768816882df05ac34e815502de007e18385f9003e155a0b5c16b0bbe05be6b1864a82d71c0c14e88330b8617e42da84451196038422b8e8113bd03e607c8201140103e62fc829d139603e427f85e10b86115c67580e903dd05a65828f7715e5059e003815b91ae053e26a88da829b001c09cc4d5104d04d6519886913ae2aec5698981150904c626a88c0825b3194798851e8253001c206408b871a022a091c5551e6e148a07cc1ff03e1037e2e180de801300243b240e78012195a069c0090ca501860048eec802313fc7fd85e10bde1784091800f14020d7c1bc801109fe0e2c1c986891396146407c843b0b86115c07384af14a900461d981230bc2170c27f800f07d617cc500835f06f20e2c1c986891396039c03082dd151e06ac0578313071e358c119800701a600445fa412389fe374427f81290046010407c812307e904a627f812907d63fea094cceb071e38fc2f980070469039e07383568247146414f8ca9139603a434341218c1614745008503044103fe5488497154d02a61de8f0d03ba029c33c40978706084a044c1f71f223032040cb3101ea380a03dc561011101e62f3874b0d4e189442d8a6901ea151203bc3cb017901c618588cc804f21240408958803f001c267400981e2002400f878e801301c43c3800900ee01e403d81ad03661e7c01386670806001c3d08d010f15009e0048077004e1e5c603878a804f009c2588cd280f7002403b817501521e343328eb900f607cc606878a80f7199475c80a90f1a0024013878b166231543cb86390f410026004877080e303fc03d809700e101ee04b807b00f2048400384bb012e01ec03c8e2b1005048640284db0ff903fe04b800901fe134c3be40ff812e03fc5f0866b09a61f042df85fa81ff025c00f84d30fb902a67688026813316ec2fd40978f4e025c00f80a9013201e43db8c630f710266054809700f601e46cd80991c561f5204cc0970152366c00f87d101fe001c04c88ea8153025c07f802700f601e436086c30d9219a45f6855f0f4a048409180a90fa90486004801f0f7204843e380071189048e01385dd003e01dc60381230fc21fc45f08db91011048e03c8565201e07cc76340ff801201ec03c87770f0603fc2b186c10d922fb42af87810f4a403c0f98ec70ee903fe004801f00f21ddc6318778812f025c18380270012343407f8557098604a440640ff860e03fc01380091a1a01dc2ab84c3098a1dfc48b8c9f118903fe0048131013301ec03c8be10cce19ac3648098812f0c1c004801f00ee1de42b18e230fb2327c3dc402780121e1400f87e5004e203c5f086670d9219ac03d807901322052013c007102616ec004878500f21f2c0138ed30f65009e3e580970fea17140138807098601e42e58a830fad025e0048785025a1f2a013c4db0ffd002e0ab80ec80131ea400f8cc9001202dc004800b004e1eb2005c00b026a23aa005c09700161e9403b807905f21b0420186c901fe20345f6824f049a202207fc09709aa01e417c86c10d921b143fe807b00f202662ae85850bf5025e0a784d50c26025a005c00b012e01e426a85d10fa629943ed400b813203fc0be8139001503fe03b80790c263db46b74099801208ea04bc07b00f21f7c475880d18c63d7c2ad400b8b8206140c386910c1d00260b380ff029a01dc03d815b001236045fa82e2801301ec0a6807701fe00243098d8c801303fc03b807b029a056c7b68d810246069c6b0814f090a11fc6c18d8b001212cc786400980ee01ec0058009012e026429285391ada0ad45ab821a82cf048c0ad80ff029a01ec03b80791ae602b4643414d82b6048c07f814d00ee01e47b68d6f00f201dc0d38d5f1d52142c242814e829b056c091814c82b717e464180ab00f601dc07f812302fe359403d807700f236242728801097620320a7c7db06361f4a07fc18701fe320a0a6d039190d03fe03d807700f217e40a68b9901fe2e9a0a6ca2b0bf23d2411f8139841a01e434c8bea803f007c3d481258962105a07fcf2101fd007e00f81250272134c4034139827213543fb4139882e12ac259848900f6136c3f7803b1d81049600f80719002136c3fd401f80ee007c2e0841700e2231425984ab0ff61f9c48b869105461dfc6038ec312fd01c603885c1024a1a44151813189aa1dea092c3050d22388c092813109aa1fba098c417091201dc07a8c070cca1bd42338ccf096600ea092c4d50f7d01c6092807b00ee01e409888c511d620343bf8d9b0d821b0c36486690abe2fb460387a51012245c2fe8ff500e104c6098813589aa1f4a098c13100f601e409a9051119504d603c8a8282633fd403d80791506232c3da8323140e1fe403887a4825313543fe402789aa1eaa00fc5f7003e) (ReplayFast.packedGroup 6 0xbb403585ee800b3b442b0809b19161164001c00f002216a4001800b000a159429180e1061e193c050400b8022168c7654003802213fc28085170006002c80e40038022000c645851700f61f8c27f816302a20cd47688048800700442d485a30006322c12d90051d7a001c25584ce8007159407e8013002216a42e18e23001e160c14184ff0b5e000c0b18b7d1eda06f40554013802216bc30684c1002213fc3f184370aed0046008830f000b003c00184d5000a2302008ced1002600440b180030212322a009c56500260b5c1674013931e0b1c03485651c46001c235846f0b560474383829a8023003c2b281630a3a07cc00180110025005e4c384d50345004e2d584d5124e24a447b88c101de23a2008ced10966023403481630666159403d858300fe036c031400b96de1f8a001c00f000e000a002c007000a000e7688002800b00140b185bf0aca090414b856d03e631ec24484d501ca208c3cc81b30caa1b443e2843d08820c6418b8060800b001400780f10002001c475816319160a0c00585bf0c960624366834703663b44156400b89aa2962002c00f11710006003800f02c600042b280050016251407f85bf0bf61b1461e8f8903e638a429185b10b460e5434e81150f3a2fc4189822905ca04840df400b801e058c0038005128a03fc61e8d630bf6161c3628e3b00890016000800f01c215942e184ff19d628042f080bb000a008c29f814b07d615d4558800b0062086422b400b83760352002c56501c2000400582c109fe02ec2f082a5000e170c002400b89fe02ec2f082a5140233ac00380110296008402083790022178427f85c301ae12d406f8035000b115c52a400181c2087c00981f302c6003c17780f1000e15942e18333143a2954005800119d60014119801705c20574017401789fe058c1778e1f000e03dc00b812d1a2a0fa41f3893d1206047c2744017814e268c2b38046800b11541c5801d096a2df40a440018666287464a80050bc6099c000401382c6003c17780f101c2280471482230a0200060008945066628740028e1f16de14a4710400f800e003c4c78013002e00640a585dd003f03c400f404791c623344f08902803f24f426a892a8033003c0098017131e0dec2b2851d03e60c1c0b1800706720064078801f0096115402380c90b060c0c2d38ebd00ca001c0548159013d019603f8134808f0bbc25a899d1702251200fc163003241241da40198026003c4c785650a3a17e400385c3053a006400f845506d60db432282d90592008425a801d0291007e19785650176147418385f902c6001c2e18233003e055407480e301ba149c07c828d1fa20974134401f8aca032428e4019853a159400780cd0a39005e070822101c2087c2b280bb131e038400b401380260b8400c815f005d0066023800f000e2c5c03c4013808e003c58b8163000e0194009833702be01e2009c00f162e041c0b0801f0aca003c28e81f3162e001c0b180190026263c1bd81f301e63b8c22d4065931e0e2c025c56501761474183869504a60312007c5650b62003c30880c900960194078810702c2001c00d801f14a9019627f800f009601940b185a30a0203c40438ed11d7a1594255858302130a0c055c4d502ce04c407281291302208a043c3bb000e159404382010a46010c1ca84b50e0e0bd2043c6a314a9019602585b1001e18442d180070aca0194078893d1d7a032425581c280cb001c07880651d7a24f2032c0070aca08042918395122e0dec25a8ed10912001c462882703960a540b3404b860e13fc28085a309ee03840b180070aca056434581550402021c08382b70a4609b4010837b1da23af424480ab0212231402589170cf607b4378844900ca2c82084c0e5063e059a055c00709120a0c2b2852306f6058c05589990312039626a88f68157245c33d86fb0da60cfc47d400f82c6053482480a7060e14042b28ed10156003c0b08301046609ac5db852281570084023c155020d003e2e185cb000e003c16f84ce801f170c27f814d02c6412476885cb014e0c4c28080ab000e15941b880e5091212d4235858313ee0a0c09181f30192011c22d8a5505361c5c007810910e62aa2072c0ad02c6029c00381d50b86172c82485010aca049c2be8123028e0394267412789fe001c2b285830246049c14d416581e229520a6c4ff0aca2a0209ac489025204c4771814d104504c600381058262231207fc5d1118a21244e689bb014a0a62077c5d101dd03e663281d5028903de17a8ad680a734645db4047818a096c2b2845505be204463281ff02c6001c2e18233083e34347098579167a11ac029829a8027001c0238597002503ce12484610db21d440588a5480f3170c26785ca8063001c0b1856703e603cc00785c9006201e456684d08063231426989c3006226da079c00714a9039e3828433063e0a5436986af0c5a0cfc1a08c0d1d6203040cc80e68153001c141813503e602a447a89c9153603fc514818310c502a60f98007050604d405480f30c46277446240f394a2124452340a983e6001c14180a90aaa07cc0038283026a158419c810500a61c1c1bd81410322139448b88c51dc62232054c0a914a203dc42a40a98c46231407b884480ff01241bd85610246018c0038b95011e0c2413b81df0526169c75e84890252059c12885d9076e))) (q (q (ReplayFast.packedGroup 6 0x212037c06f0101034646280c7016219cc2cb80f103e627da006cd63001e00340688083810602ba055c00d0b0e00342b180aa81a3003c0068563014e161c055c0f50636036c080406d8bf240140644001800201b4076407d88c63dac089406381ea018a022c06b018212a4090847107120372007c00f01e216ec084804500fa191c37a800d012602ac0638355122d02ae08480ab010b135404240ab81e2135447b85bb0bf619ac00681b302e60342049c04501ee01f605f8022808b01f4022829d01fa1842022c00f01e201ec084800d015601142dd85fb0d5e38044b140458126008402240e3852a175413140bd9c2e02f470c40dd81ba085c1398cb28137038c04d40ff89a6187201ac1190eb200d473b88bb0e0a22da069c4cb01fd032606280f1021220e42448b0c818b034c062407192ca1f0c09280710191049e06080668137026c0468f470191048e01088c4821f043c03c8142821f000c087412180d60304239411f91be01e446e40bd879202f208ec3cf0179046e1e980bc822f0f6c05e410787ca02f2065c3a5017900160b08004818b056400240c1898a001205fc4c3000902ee2fb800480af16fc2ca4039800602fa004c0570011003601c8163018a030418d81070ace158c05d831501960014020800d1d160a0c47240cb89b6032a083c163018a02ec18a803901820c6c7b9862e8177001c020c04111890146325805080831354065403980f6003c078831509f6010432486c9007208a405d8f77000902ee0b18041001e03c403d80390452268418a8099018a158c183800d118a06cc57e403982c60c54078864d0cd2191c04c84fb018a158c03e830706060a4c14e80bb0baa0c7c37f8343007200141dc800d020e23140f9905d17b100e618385f909a611244628039017101060ac8005060e17e42b1804109a62312085c9271152249408588c0822b0fcc0e480bc821b2314475861d1f11000600180008207046c05e40e1918a07f4475407d80fa02ae07080f680fb058c183856306020434132826b00fa0a0c0818159015504360b1831301c207cc03d800f020e04260ac8102820f03c46b187b100fd040e07081648157358c18985fb1d1619ac055804502ed01fe03f891681ff131c0b240fd801e03c403d82291b2901fe47a86d100fd03862b18307001a038207cc4d5013d03de29b816481e702fc00040638366018a078c0f1128503be0788254800303c4000402781e2009a074c0f11879024e078809280e303c4038405581e20152073c0f112890396078837481c703c462540e181e20d2a06fc0f112e9036e07882c4808b03c402240d781e2304206ac0f114f5034e07884be81a303c457540cd81e229c2065c0f113e50326078882e818f03c444840c581e22732060c0f1137502ee07889b0817303c44f440b781e224f2059c0f1131102c6078899e815f03c453540ab81e22192054c0f110b9029e07888f0814303c44c8409f81e224aa04dc0f1116902660788848811b03c4466408781e2240a042c0f111050206078891e80ff03c443c407b81e2251a03cc54b017901be0788007070e250a036c157000901ae2288004807b00f405e40698cc20012033c4c10009019624680bc80c7019c34b4061887e02f202fc5bf0eb1012e1c180bc801b003408b4049801a062a020c00d158900d61a8883700dd00767bc824315fd00660608060800b00d40248019000a163466f8916800b010405e838108ba0064002830d038a0bb41ad801d072e0a2c102892f010a377a024c019018e0012023c1030179010600c8a07006b23e44618035008200862df80208083006476888d8806b00640018035130a2c8a01ac01919920012018c295063e18a200ec003003100560ec810d0131001600e8007125e230c00e801501e224d450784b111b216ac0028930805f0e1405e4023801a172a00ec01d1102231200ec01900061e4c00c8ed1104a00542df85fb0da600745258021800a002a00ec44d11b1005600a88f8803303c449a4015802a006449a80b10e9a0c9c32340199fea00560788935082e12c400a88810006005400c801d161229343318886803b16340018aee8033163448a8015140e02f420b8489070a0b4c0e5829511b100562c68a07017a23144428a4b122e0204583401181820664030400d82a600542e280110b82170c1cb8205001a01f4059801381e2369a006c011017a00346708baf0d1a3b245bf87310025003600880bd0b8617040068da717263144346899680230f0400c80f10046033c06883f7051e007415880150b8617041028da700422d64607813b025e0042011c0f1005e1814011402f802a0a4200cc0f10c0a0064011c1cf004600bc01885c3002a17042e284d5163a27cc5758673132100c62e185c1002a369c2e288c5122e2cec5a0822d03e900be2e084688047170c2e080151b4e081430281cf016e08ec61d805f165200841a482e718823dec11e80b91879006600c80cb20c2170c2e08015040a369c6288c4d08222e4a00cc0190eb602ba010c5c30b820814036401d802a1d6c2e082ef0b86081461f824b00de0cdc18f8c92803310e42ce401387b6330a008cbe317222ef2005c64b0bf61dac07340058b7617ec357864b0ed61acc2e884f904c21c147c5831f14fa063441880d90ae215bc24180d2800700142c68003140e) (ReplayFast.packedGroup 6 0x31da006c00d000e01042394001801e000200bc1370001005609e8000801b04cc00040038002050400d400180563a5400f801500a6000c00b8001000a00a40168037001a081c6ef861d09aa00fa006c08f1e9602340068092806f00140278014805b00141bc816d0482158c1658087072e081c68b802d031e011a016cd1706f205b439c8145009235da014c017000600141bc816d002a081401482410ac60b2c01b82071a2e00b44c580478e7235da016c0471fa615fa001c015008a0004029813f000a0e5c0018917005a033c0428937070e01dc02f402d802a0114000801700a604fc3468005072e000c48b816d18ca01d40168937070e36b46e38d771bbe06544b3866e800701840014017802a01140028001012a025c00a8489004a005c01789f4812f0004012809701ea041204bc139104502560298014801b003468a4093817a345201ec4db00790246003847280ef385c708833d1b8d019e2cc8066804f0244013810700ee3482048cd231c86046c72440279a4a04747224017802e009a01ac0170069000666b8000806f00dc000408d802e2e52045c0170169021e6418000810b005c55b40839d960002040c4ad000101fe75e800080fb177c000407b8bba0002039c4a7000101c600b88fc80df005c47a406d802e2072035c017154901a600b88ba80c7005c554405f802e23ea02ec01711fd0156251800080a712cc00040518bfa0002027c045072d013600b88f6807b02fc27640038002112c000800300020054255803c809737ac684811b1bd1011625580008087001c770809480830914000403b873a0002019ca990001009645f8025002e23d401088d500573b4400040258002000c48c401780020bb40008017003e249c5038003124a01e4015401789aa00040198017024a009420b84890082010a019c001002e049420b8489006600ec020891711b6111c04e807c80771354019c001002e281c0198025082e1224411891311ae0274474803b0121010e4d68916808301c40198025002e03ea01fc10b124a01e4493403d872e081c7134033800207147fc81250066000c00b8397040e08146ef8dc705aa389a019ca07000100960008a070002000c0008025002e0bb420b8489118222fc4638ff10dee1a6c7d288c900f20442012c017012e085200fcfa50001005e2c680008027043c000400d9dc2385c08b8e1c800f00042648ebd0bbe17742d385a51d2613343068609082e007c009800d027a04ac0ed8583000e07840ef8333002e00ca006c02500023af42ee86090019007e0008ebd0bba182401e800d83ba007c006403d8002105c01e8025804a000201ec60900e63ff2012cebd0bba18242bd83f708720aca00fc6091e8a045200dc5ab0001001e00085ab0c12004c029860d0c1209b400980071e6e0032003c0010c1a1824136828305d6001c00985ab037e030426484170712007c05690490af62dbc6c7800107ee04ac75e85a7004a08fc00082eb0006105c00d819f130e23dc01cca4302462c4200dc001082e16ac00180390b76006a01cc4db11ee0c7c522401f800216ac00f40338002105c05a819f1245007e3048a808037007c00d4027905223f449b88dd0832231a00fc001082e007c0518900803f20c402888e08037232446f88ff004224fa00ace930001004e00084751d263af42ee8405001f04dc08140078512003c23a803f000d003e021800d80023af42ee8102800f013401e400580060006002800d01e60002002c00d000e01040078001002601a41bd8015001e001404d4013802a16fc2fd86af001e00342b0800101d60abc0f9808b000203dc009400580020304035800d162e006c28185010066082c0028012802b000401c800d801a003e26d809e801b009c006801f001e00040228014804f0004027800d800201ac00a8951001a00546238000801b003407885bb0bf619ac000806b01822904000806b0182005402e80f10132012c013902701d612a4090401581f2005405b404b80aa231200ac0150096007c072404f81760b2a025c0010992017407885bb094a1c4200ac08d01e2013c0fb804b0029013e000801f012603c406f804e80bb007c043405580022904058404f8b76191c00080a109b6013a00fc00112ca007a027c0c100d6279a015c04b03d500760358126800b00140154013818201ac06e400d81b602c2000c08d0002058c00f800700e2004a000c0550082021c02a804f001a00046b187590d7620cc36682971f12017400e80b280bb3e246b1864d0db21d6435d88330d9a0a5c02e8ff1003a03ba02ec01d0141013e02a804f01a601b4074404f80aa0004040804f010a031a006c055001a003c074400d801a02ac043400d801e01540438d63015e035c006807e80ab021c6b1805501720174059800f0105017602a80b9000e03c4000805c80ab0234043805509de017a02ac00701e2015400380c9014d0156000804f002a02a40fb800f00a901760fb801480030004043401380260d42000c0010101003618d805c8003023400680d300da018c02f86930ac60dec1c380f119d6148c073843100f60354061800080c70034069806d00c601bc078802f1e3a0432037c007016d01b6184806c80c7137c062837b00c63e2426a80cc80c707cc4fb8012801b0dec006808100de0344046806301b71354050406380c6)) (q (ReplayFast.packedGroup 5 0x449f802b0002007c46f4003800600cc000805c800700c402f40018002001c2df85d1001e001401580030c5d0006000802500121424292802b001a047c123400d8056014c46b803d029d002600684f9000e0e1c004844700250026140800900da013478e84d500bd0036003800d00270084026400d800e0a5401b4009801e0ddc3b640078002001400388bf118e23040328948800f230408280810079000e038831f11b9000601d87bd0006000402280170121000600680090002001400a80070046004a00ac0450085004e022801301fe08140254007808a001a006c073000e000c239807f00fa000401180eb05be006401a4009803a328c004807307ed0026022810280071694022807e800300ac013800100063d2c0468073130d0006022800700fe169403d800108e5000e001808b1a3a000c04580550019000e7a5801b001200a400180050059000e0018055002900b601c804c8053006c68e89228013006c16f8051124e00a468e8b11148616ec2ea80090c5d00a6039800c8037006c013c045001900560218015004d006e7a5804509b6347409080eb130e038200cc019001e00a403d801b0066020c2448045046e00b4017800b020900be026806f005e111c7f886d900d2015c27d84d500c500b601480330036011411b8019001e00b4035803189aa0132016c00b13dd00a6007893f0032003c00fc8c90042017200cc00f11be0046019815a801f00ac004856911c10026052861300120a542e8800f0d660aec0268483003213e42df8c6c801f006400485d1052a16fc27c87410d4e3e2c075802d009a113c0228120801300a402c801f003213e414a85bf0ade15c42e8831f002229f400786cd0e82120c0044029852a16fc0148eb10d6a191a014c019052a00a4018806f009a00de01784f900ca0bda018c019005201e427c82950b7e174402680cb0a5e1c7c39187410c5a111422782bd018211ec03380451ccd00a600c84f9052a16fc2b485d10c260ae43598741005200b60378447009900a60398007009a135400684f500c5007e4bd8019800a15a44a0400f8682006419f4009852a013418f856f0ae2174400780090a520ae43cc8010801301342e8831f001e13e414a85bf0ade15c400f80590422004453e80290c460cfc0fc819d0d9a1c5435387410556036400440298ade01342e8831f001e15c400f8059002229f400c819d052a0d0436686a7055616fc27c874101b200c438a81f90422002600483630a1d00660ca801880231ad4367834100220cfa00fc4f9052a0c7c2e880e30572066435b86b50d8e1b3c297833f00b60062007c4f9052a315404486a50a52) (ReplayFast.packedGroup 0 0x140048003000200ac0084001800e16fc000800a8013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29160 : (runProg 6 (evenMask 217) (s29160,get4 s29160 0) p29160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4153 := (m.poolC true [19, 42] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h46 h47 h54 h63 h64 h76 h77 h84 h87 h90 h102 h104 h107 h116 h117 h120 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u13 := (R u77 Z599 77)
  have u111 := (R u47 Z2401 47)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s29160 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4623,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z909,(R Z5398 u90 90),Z909,Z909⟩,⟨(R u38 Z1879 38),(R Z6214 u104 104),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u126 Z3199 126),(R Z7613 u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z5025 u107 107) u117 117),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u7 Z1149 7),(R Z5589 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2198,(R Z6486 u116 116),Z2198,Z2198⟩,Z3503⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u77 Z1487 77),Z5777,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u121 Z2541 121),(R Z6783 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3733⟩,⟨⟨(R u77 Z683 77),Z5270,(R u77 Z683 77),(R u77 Z683 77)⟩,⟨(R u38 Z1723 38),(R Z6024 u116 116),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),Z7003,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩,Z4099⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4911 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z966 u84 84) u87 87),Z5433,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u7 Z1981 7),Z6314,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3324,(R Z7740 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z5058 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),Z5627,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2279,(R (R Z6550 u28 28) u104 104),Z2279,Z2279⟩,Z3550⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u63 Z1563 63),(R (R Z5812 u107 107) u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2611,Z6849,Z2611,Z2611⟩,Z3789⟩,⟨⟨(R u77 (R u71 Z733 71) 77),Z5298,(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨(R Z1764 u102 102),Z6070,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u121 Z2954 121),(R Z7156 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4167 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4942 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,(R Z5473 u107 107),Z1076,Z1076⟩,⟨(R u38 Z2045 38),Z6366,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3375,Z7770,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1369,(R Z5672 u107 107),Z1369,Z1369⟩,⟨(R Z2342 u111 111),Z6614,(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3594⟩,⟨⟨(R u76 Z591 76),(R (R (R Z5179 u20 20) u84 84) u117 117),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5848 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2662 u116 116),Z6884,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3835⟩,⟨⟨(R u76 Z791 76),(R (R Z5343 u90 90) u107 107),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1818,Z6120,Z1818,Z1818⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7427,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4985,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1118,Z5519,Z1118,Z1118⟩,⟨(R Z2157 u46 46),(R Z6412 u28 28),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3428,(R Z7821 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,(R Z5703 u117 117),Z1391,Z1391⟩,⟨(R u47 Z2459 47),(R (R Z6682 u104 104) u116 116),(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3675⟩,⟨⟨(R u77 Z644 77),Z5214,(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R u1 Z1666 1),Z5982,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6911,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3877⟩,⟨⟨(R u65 Z843 65),(R Z5375 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1834,Z6176,Z1834,Z1834⟩,⟨(R u121 Z3059 121),Z7539,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4651,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5404 u90 90) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R Z1921 u69 69) u102 102) u117 117),(R Z6226 u116 116),(R (R (R Z1921 u69 69) u102 102) u117 117),(R (R (R Z1921 u69 69) u102 102) u117 117)⟩,⟨(R u126 Z3207 126),(R Z7665 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z294 u69 69),Z5034,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5608 u107 107),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2242,Z6500,Z2242,Z2242⟩,Z3519⟩,⟨⟨Z493,(R (R Z5130 u20 20) u84 84),Z493,Z493⟩,⟨(R u126 Z1536 126),(R Z5790 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2560,(R Z6804 u116 116),Z2560,Z2560⟩,Z3750⟩,⟨⟨Z689,Z5275,Z689,Z689⟩,⟨Z1740,Z6032,Z1740,Z1740⟩,⟨(R u57 Z2939 57),(R Z7022 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4125 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4915 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,Z5438,Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z6324,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3333,(R Z7744 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5634 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u76 Z2283 76),(R (R Z6564 u28 28) u116 116),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3566⟩,⟨⟨(R u76 Z579 76),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1580,Z5821,Z1580,Z1580⟩,⟨Z2620,Z6856,Z2620,Z2620⟩,Z3799⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R Z5308 u117 117),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨Z1788,(R Z6082 u104 104),Z1788,Z1788⟩,⟨(R u121 Z2958 121),Z7195,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4950 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,(R (R Z5477 u107 107) u117 117),Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z6374,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3384,(R Z7787 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1374,Z5680,Z1374,Z1374⟩,⟨(R u126 Z2386 126),(R Z6636 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3613⟩,⟨⟨(R u76 Z595 76),(R Z5195 u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1637,Z5954,Z1637,Z1637⟩,⟨Z2668,Z6889,Z2668,Z2668⟩,Z3858⟩,⟨⟨Z798,(R Z5347 u90 90),Z798,Z798⟩,⟨Z1822,Z6134,Z1822,Z1822⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7446 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R (R Z4299 u90 90) u117 117)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4997,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1126,Z5543,Z1126,Z1126⟩,⟨Z2164,Z6434,Z2164,Z2164⟩,⟨Z3456,(R Z7832 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1427,(R (R Z5757 u107 107) u117 117),Z1427,Z1427⟩,⟨(R (R Z2480 u46 46) u64 64),Z6724,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3691⟩,⟨⟨(R u77 (R Z650 u69 69) 77),Z5220,(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨(R u65 Z1692 65),(R Z5992 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2836 63),Z6955,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3881⟩,⟨⟨(R u65 Z851 65),(R Z5380 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1838,Z6186,Z1838,Z1838⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7550 u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4499 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4679 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z932,(R (R Z5413 u90 90) u117 117),Z932,Z932⟩,⟨(R u38 Z1928 38),Z6296,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u63 (R u47 Z3230 47) 63),(R Z7689 u28 28),(R u63 (R u47 Z3230 47) 63),(R u63 (R u47 Z3230 47) 63)⟩⟩,⟨⟨(R u7 Z302 7),Z5040,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5612,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2247,Z6532,Z2247,Z2247⟩,Z3527⟩,⟨⟨Z519,(R (R Z5136 u20 20) u84 84),Z519,Z519⟩,⟨(R Z1547 u90 90),(R Z5796 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2582 u54 54),(R Z6827 u116 116),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3762⟩,⟨⟨Z704,(R Z5283 u107 107),Z704,Z704⟩,⟨Z1753,Z6044,Z1753,Z1753⟩,⟨(R u57 Z2946 57),(R Z7097 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4141 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4921 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1038,Z5447,Z1038,Z1038⟩,⟨(R u7 Z1996 7),(R Z6332 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3351,(R Z7750 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z334,(R (R Z5068 u20 20) u84 84),Z334,Z334⟩,⟨Z1341,Z5645,Z1341,Z1341⟩,⟨(R u76 Z2287 76),Z6580,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3572⟩,⟨⟨(R u76 Z583 76),(R (R Z5167 u20 20) u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1600 u87 87),(R Z5828 u117 117),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2651,(R Z6864 u104 104),Z2651,Z2651⟩,Z3806⟩,⟨⟨Z772,(R Z5325 u90 90),Z772,Z772⟩,⟨Z1794,Z6098,Z1794,Z1794⟩,⟨(R u121 Z2962 121),Z7258,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨Z87,Z4956,Z87,Z87⟩,⟨(R (R Z1102 u30 30) u54 54),Z5489,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2115 121),(R Z6382 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3390,Z7799,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5089 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1378,Z5687,Z1378,Z1378⟩,⟨(R u47 Z2402 47),(R Z6654 u104 104),(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3618⟩,⟨⟨(R u77 Z626 77),(R Z5200 u90 90),(R u77 Z626 77),(R u77 Z626 77)⟩,⟨Z1646,Z5962,Z1646,Z1646⟩,⟨(R (R Z2689 u20 20) u56 56),Z6893,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3863⟩,⟨⟨(R u76 Z802 76),(R (R Z5354 u90 90) u107 107),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1826,Z6144,Z1826,Z1826⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7461,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4371⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5014,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u7 Z1135 7),(R Z5557 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2183,Z6460,Z2183,Z2183⟩,Z3471⟩,⟨⟨Z457,(R (R Z5113 u20 20) u84 84),Z457,Z457⟩,⟨Z1447,Z5763,Z1447,Z1447⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z6741,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,Z3707⟩,⟨⟨(R (R Z673 u13 13) u30 30),Z5233,(R (R Z673 u13 13) u30 30),(R (R Z673 u13 13) u30 30)⟩,⟨(R u65 Z1700 65),Z6002,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2843 63),Z6975,(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R (R Z4051 u20 20) u84 84)⟩,⟨⟨Z859,(R (R (R Z5386 u90 90) u107 107) u117 117),Z859,Z859⟩,⟨Z1859,(R Z6196 u28 28),Z1859,Z1859⟩,⟨(R Z3120 u128 128),(R Z7588 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4567⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z942 u20 20),Z5424,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R u38 Z1948 38) u46 46) u54 54),Z6304,(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R (R u38 Z1948 38) u46 46) u54 54)⟩,⟨Z3319,(R Z7734 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z309 7),(R Z5047 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1245 57),(R Z5618 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2254,(R Z6542 u28 28),Z2254,Z2254⟩,Z3545⟩,⟨⟨Z531,(R (R Z5151 u20 20) u84 84),Z531,Z531⟩,⟨Z1556,(R Z5802 u107 107),Z1556,Z1556⟩,⟨Z2605,(R Z6841 u28 28),Z2605,Z2605⟩,Z3780⟩,⟨⟨(R u47 (R u7 Z714 7) 47),Z5292,(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨(R Z1760 u102 102),Z6056,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2950 121),(R Z7147 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R (R Z4153 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4932,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5466,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u71 Z2022 71),Z6348,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3357,(R (R Z7757 u28 28) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1363 u28 28),Z5666,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u47 Z2306 47),Z6600,(R u47 Z2306 47),(R u47 Z2306 47)⟩,Z3579⟩,⟨⟨(R u76 Z587 76),(R (R Z5173 u20 20) u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5839 u117 117),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2658,(R Z6874 u104 104),Z2658,Z2658⟩,Z3824⟩,⟨⟨(R Z783 u12 12),(R Z5334 u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1814,Z6110,Z1814,Z1814⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7285 u104 104) u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4966,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,(R Z5512 u107 107),Z1108,Z1108⟩,⟨(R u121 Z2128 121),Z6400,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3422,(R (R Z7810 u104 104) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z5094 u20 20) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1386,Z5693,Z1386,Z1386⟩,⟨(R u63 (R u47 Z2411 47) 63),(R Z6666 u116 116),(R u63 (R u47 Z2411 47) 63),(R u63 (R u47 Z2411 47) 63)⟩,Z3645⟩,⟨⟨(R u77 Z635 77),(R Z5206 u90 90),(R u77 Z635 77),(R u77 Z635 77)⟩,⟨(R Z1656 u128 128),Z5974,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6897,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3873⟩,⟨⟨(R u1 Z814 1),(R (R Z5359 u90 90) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1830,(R Z6152 u104 104),Z1830,Z1830⟩,⟨(R u57 Z3033 57),(R Z7491 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4431⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5019,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),Z5575,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2188,Z6472,Z2188,Z2188⟩,Z3491⟩,⟨⟨(R u76 Z467 76),(R (R Z5119 u20 20) u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R (R Z1471 u13 13) u30 30) u61 61),(R Z5770 u117 117),(R (R (R Z1471 u13 13) u30 30) u61 61),(R (R (R Z1471 u13 13) u30 30) u61 61)⟩,⟨(R u57 Z2509 57),(R Z6754 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3713⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5245,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1706,(R Z6012 u104 104),Z1706,Z1706⟩,⟨(R u120 Z2908 120),(R Z6995 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩,Z4071⟩,⟨⟨Z884,(R Z5392 u90 90),Z884,Z884⟩,⟨(R (R Z1870 u104 104) u116 116),Z6206,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7592 u28 28) u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4594 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4627,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5399 u90 90) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1885,(R Z6216 u104 104),Z1885,Z1885⟩,⟨(R u126 Z3204 126),Z7636,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z268,(R Z5027 u107 107),Z268,Z268⟩,⟨Z1182,Z5591,Z1182,Z1182⟩,⟨(R u47 Z2202 47),(R Z6488 u116 116),(R u47 Z2202 47),(R u47 Z2202 47)⟩,Z3505⟩,⟨⟨(R u76 Z481 76),(R (R Z5125 u20 20) u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1495,Z5781,Z1495,Z1495⟩,⟨(R u121 Z2542 121),Z6786,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3735⟩,⟨⟨(R u77 Z685 77),Z5271,(R u77 Z685 77),(R u77 Z685 77)⟩,⟨(R u38 Z1724 38),Z6028,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),Z7016,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z967 u84 84),(R Z5434 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1984 7),Z6316,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3325,(R Z7741 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5060 u20 20) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1279 121),Z5630,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2280,(R (R Z6552 u28 28) u104 104),Z2280,Z2280⟩,Z3551⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u63 Z1566 63),Z5817,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2612 u116 116),(R Z6851 u104 104),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3792⟩,⟨⟨(R u71 Z736 71),(R Z5299 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1765,Z6074,Z1765,Z1765⟩,⟨(R u121 Z2955 121),(R Z7158 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4170 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4946 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,(R Z5474 u107 107),Z1077,Z1077⟩,⟨(R Z2055 u56 56),Z6368,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3376,(R Z7777 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1370,(R Z5673 u107 107),Z1370,Z1370⟩,⟨(R u126 Z2377 126),(R Z6622 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3595⟩,⟨⟨(R u76 Z592 76),(R (R Z5181 u20 20) u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5858 u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2663 u116 116),Z6886,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3837⟩,⟨⟨(R u76 Z795 76),(R Z5344 u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1819,Z6122,Z1819,Z1819⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7437,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4287 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4986,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1123,(R Z5523 u107 107),Z1123,Z1123⟩,⟨(R Z2159 u46 46),Z6416,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3430,(R Z7823 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z5100 u20 20) u84 84),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1392,(R Z5753 u107 107),Z1392,Z1392⟩,⟨(R u47 Z2461 47),(R Z6688 u104 104),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3677⟩,⟨⟨(R u77 (R Z646 u69 69) 77),Z5215,(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨(R u1 Z1668 1),Z5984,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6939,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3878⟩,⟨⟨(R u65 Z845 65),(R Z5376 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1835,Z6178,Z1835,Z1835⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7541 u104 104),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,(R Z4453 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4658 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z915 u90 90),(R Z5406 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),(R Z6228 u116 116),(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨(R u126 Z3208 126),(R Z7668 u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z5036,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u120 Z1223 120),Z5609,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2243,Z6512,Z2243,Z2243⟩,Z3521⟩,⟨⟨(R Z514 u12 12),(R (R Z5131 u20 20) u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u126 Z1541 126),(R Z5791 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2564,(R Z6808 u28 28),Z2564,Z2564⟩,Z3753⟩,⟨⟨Z692,(R Z5277 u107 107),Z692,Z692⟩,⟨Z1741,Z6034,Z1741,Z1741⟩,⟨(R u57 Z2940 57),Z7023,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4127 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4916 u20 20) u84 84),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1027,Z5441,Z1027,Z1027⟩,⟨(R u47 (R u7 Z1992 7) 47),Z6326,(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨Z3337,(R (R Z7746 u28 28) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5065 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5636,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u76 Z2284 76),(R Z6566 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3568⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1582,Z5823,Z1582,Z1582⟩,⟨Z2623,(R Z6858 u104 104),Z2623,Z2623⟩,Z3801⟩,⟨⟨(R u71 Z748 71),(R Z5315 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1789,(R Z6084 u104 104),Z1789,Z1789⟩,⟨(R u121 Z2959 121),(R Z7217 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4219 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4952,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5481,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2091 57),Z6376,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3385,(R (R Z7789 u104 104) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1375,Z5681,Z1375,Z1375⟩,⟨(R u126 Z2390 126),Z6638,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3614⟩,⟨⟨(R u76 Z596 76),(R Z5196 u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1638,Z5956,Z1638,Z1638⟩,⟨Z2669,Z6890,Z2669,Z2669⟩,Z3859⟩,⟨⟨Z799,(R (R Z5348 u90 90) u117 117),Z799,Z799⟩,⟨Z1823,Z6136,Z1823,Z1823⟩,⟨(R u57 Z3020 57),Z7454,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5000,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1127,Z5549,Z1127,Z1127⟩,⟨Z2173,Z6448,Z2173,Z2173⟩,⟨Z3458,(R (R Z7844 u104 104) u116 116),Z3458,Z3458⟩⟩,⟨⟨Z440,(R (R Z5108 u20 20) u84 84),Z440,Z440⟩,⟨(R u76 Z1430 76),(R Z5759 u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2493,Z6731,Z2493,Z2493⟩,Z3692⟩,⟨⟨(R u77 (R Z651 u69 69) 77),Z5222,(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨(R u65 Z1694 65),Z5994,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2839 63),(R Z6961 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3882⟩,⟨⟨(R u65 Z853 65),(R (R Z5382 u90 90) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1846,Z6188,Z1846,Z1846⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7562 u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4687,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z938 u20 20),Z5419,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u38 Z1931 38),Z6298,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 (R u47 Z3231 47) 63),Z7698,(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨(R u7 Z304 7),Z5042,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1235,(R Z5613 u117 117),Z1235,Z1235⟩,⟨Z2248,(R Z6534 u28 28),Z2248,Z2248⟩,Z3531⟩,⟨⟨(R u76 Z520 76),(R (R (R Z5148 u20 20) u84 84) u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1553,(R Z5797 u107 107),Z1553,Z1553⟩,⟨(R Z2585 u54 54),Z6832,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3763⟩,⟨⟨Z705,Z5285,Z705,Z705⟩,⟨Z1754,Z6046,Z1754,Z1754⟩,⟨(R u57 Z2947 57),(R Z7131 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4142 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4927,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,Z5449,Z1044,Z1044⟩,⟨(R u47 (R u7 Z1997 7) 47),Z6334,(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨Z3352,(R (R Z7752 u28 28) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1355,(R Z5648 u117 117),Z1355,Z1355⟩,⟨(R u76 Z2288 76),(R Z6584 u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3574⟩,⟨⟨(R u76 Z584 76),(R (R (R Z5168 u20 20) u84 84) u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1601 u87 87) u127 127),Z5830,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2652,Z6865,Z2652,Z2652⟩,Z3808⟩,⟨⟨Z774,(R Z5328 u90 90),Z774,Z774⟩,⟨Z1797,Z6100,Z1797,Z1797⟩,⟨(R u121 Z2963 121),Z7261,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4247⟩⟩,⟨⟨⟨Z88,Z4960,Z88,Z88⟩,⟨Z1103,(R Z5490 u117 117),Z1103,Z1103⟩,⟨(R u121 Z2117 121),Z6386,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3412,(R Z7801 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z5090 u20 20) u84 84),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1379,Z5688,Z1379,Z1379⟩,⟨(R u63 (R u47 Z2404 47) 63),(R Z6656 u104 104),(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,Z3619⟩,⟨⟨(R u77 Z628 77),(R Z5201 u90 90),(R u77 Z628 77),(R u77 Z628 77)⟩,⟨Z1649,Z5964,Z1649,Z1649⟩,⟨Z2735,Z6894,Z2735,Z2735⟩,Z3864⟩,⟨⟨(R u76 Z803 76),(R Z5356 u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1827,Z6146,Z1827,Z1827⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7469 u104 104),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4387 u107 107)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z5015,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u7 Z1137 7),Z5559,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2185,Z6462,Z2185,Z2185⟩,Z3472⟩,⟨⟨Z458,(R (R Z5115 u20 20) u84 84),Z458,Z458⟩,⟨Z1458,Z5766,Z1458,Z1458⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),(R Z6743 u104 104),(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,Z3708⟩,⟨⟨(R (R (R Z675 u13 13) u30 30) u46 46),Z5239,(R (R (R Z675 u13 13) u30 30) u46 46),(R (R (R Z675 u13 13) u30 30) u46 46)⟩,⟨(R u65 Z1701 65),Z6004,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2848 u56 56),Z6976,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4058 u90 90)⟩,⟨⟨Z864,(R (R Z5388 u90 90) u107 107),Z864,Z864⟩,⟨(R (R Z1865 u104 104) u116 116),Z6198,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z3121 u116 116),(R Z7589 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R Z4575 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4906 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,Z5426,Z943,Z943⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),Z6308,(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,⟨Z3321,(R Z7735 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z314 7),Z5049,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1248 57),(R Z5620 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2256,(R Z6544 u28 28),Z2256,Z2256⟩,Z3546⟩,⟨⟨(R Z545 u107 107),(R (R Z5152 u20 20) u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u63 Z1557 63),(R (R Z5803 u107 107) u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2607 u116 116),(R (R Z6843 u28 28) u104 104),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3782⟩,⟨⟨(R u7 Z722 7),Z5293,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1761 u102 102),(R Z6062 u28 28),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2951 121),(R Z7150 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4154 u20 20) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4933 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5467,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R (R Z2024 u104 104) u111 111),Z6354,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3359,(R (R Z7759 u28 28) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1364 u28 28),Z5667,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2320 u13 13) u46 46) u61 61),Z6602,(R (R (R Z2320 u13 13) u46 46) u61 61),(R (R (R Z2320 u13 13) u46 46) u61 61)⟩,Z3589⟩,⟨⟨(R u76 Z588 76),(R (R (R Z5174 u20 20) u84 84) u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1606,Z5841,Z1606,Z1606⟩,⟨Z2659,(R (R Z6876 u104 104) u116 116),Z2659,Z2659⟩,Z3825⟩,⟨⟨(R u76 Z785 76),(R Z5338 u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1815 u107 107),Z6112,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7404,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4267 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4971,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1113,Z5513,Z1113,Z1113⟩,⟨(R Z2131 u107 107),Z6404,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3424,(R Z7811 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z5095 u20 20) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1388,(R Z5694 u117 117),Z1388,Z1388⟩,⟨(R u63 (R u47 Z2413 47) 63),Z6672,(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,Z3647⟩,⟨⟨(R u77 Z637 77),Z5210,(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R Z1658 u128 128),Z5976,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6899 u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3874⟩,⟨⟨(R u1 Z817 1),(R Z5361 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1831,Z6154,Z1831,Z1831⟩,⟨(R u57 Z3034 57),Z7504,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5021 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),Z5579,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2193,(R Z6476 u104 104),Z2193,Z2193⟩,Z3498⟩,⟨⟨(R u76 Z470 76),(R (R Z5120 u20 20) u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R (R Z1472 u13 13) u30 30) u61 61),Z5772,(R (R (R Z1472 u13 13) u30 30) u61 61),(R (R (R Z1472 u13 13) u30 30) u61 61)⟩,⟨(R u57 Z2512 57),Z6757,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3715⟩,⟨⟨(R u77 Z679 77),Z5250,(R u77 Z679 77),(R u77 Z679 77)⟩,⟨Z1712,Z6014,Z1712,Z1712⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R Z6996 u28 28) u104 104),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩,(R Z4087 u107 107)⟩,⟨⟨(R Z885 u20 20),(R (R Z5393 u90 90) u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1871,Z6208,Z1871,Z1871⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7593 u28 28),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,(R Z4595 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4635 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5401 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1888,Z6218,Z1888,Z1888⟩,⟨(R u126 Z3205 126),(R Z7643 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z287,Z5029,Z287,Z287⟩,⟨(R Z1203 u20 20),Z5593,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u47 Z2207 47),Z6490,(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3506⟩,⟨⟨Z484,(R (R Z5128 u20 20) u84 84),Z484,Z484⟩,⟨(R u126 Z1530 126),(R Z5784 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2547 121),(R Z6788 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3738⟩,⟨⟨(R u77 Z686 77),Z5272,(R u77 Z686 77),(R u77 Z686 77)⟩,⟨Z1726,Z6029,Z1726,Z1726⟩,⟨(R u57 Z2935 57),(R Z7017 u104 104),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4913 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z968 u84 84) u87 87),Z5435,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u47 (R u7 Z1986 7) 47),Z6318,(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,⟨Z3326,(R Z7742 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5061 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1280 121),Z5632,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2281 76),(R Z6554 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3563⟩,⟨⟨(R u76 Z577 76),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u63 Z1568 63),Z5818,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2613,Z6852,Z2613,Z2613⟩,Z3794⟩,⟨⟨(R u71 Z739 71),Z5301,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1773,Z6078,Z1773,Z1773⟩,⟨(R u121 Z2956 121),(R Z7163 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4171 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4947 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,(R Z5475 u107 107),Z1079,Z1079⟩,⟨Z2083,Z6370,Z2083,Z2083⟩,⟨Z3378,Z7778,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1372,(R (R Z5676 u107 107) u117 117),Z1372,Z1372⟩,⟨(R u126 Z2380 126),Z6632,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3596⟩,⟨⟨(R u76 Z593 76),(R (R Z5185 u20 20) u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5874,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2664 u116 116),Z6887,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3840⟩,⟨⟨(R u76 Z796 76),(R Z5345 u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1820,Z6124,Z1820,Z1820⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7444 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4289 u90 90)⟩⟩,⟨⟨⟨Z141,Z4989,Z141,Z141⟩,⟨Z1124,Z5524,Z1124,Z1124⟩,⟨(R Z2161 u46 46),Z6424,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3454,(R (R Z7825 u104 104) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5102 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,(R Z5754 u107 107),Z1393,Z1393⟩,⟨(R u47 Z2463 47),(R Z6694 u116 116),(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3679⟩,⟨⟨(R u77 (R Z647 u69 69) 77),Z5216,(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨(R u1 Z1672 1),Z5988,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2816 126),Z6940,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3879⟩,⟨⟨(R u65 Z847 65),(R Z5377 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1836,Z6182,Z1836,Z1836⟩,⟨Z3071,Z7545,Z3071,Z3071⟩,Z4463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4659 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5408 u90 90) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6232,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u126 Z3209 126),(R Z7671 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z5037,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u120 Z1224 120),Z5610,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2244,(R Z6516 u104 104),Z2244,Z2244⟩,Z3524⟩,⟨⟨(R Z515 u12 12),(R (R Z5132 u20 20) u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u126 Z1542 126),(R (R Z5792 u107 107) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2576,Z6811,Z2576,Z2576⟩,Z3756⟩,⟨⟨Z693,(R Z5278 u107 107),Z693,Z693⟩,⟨Z1746,Z6036,Z1746,Z1746⟩,⟨(R u57 Z2941 57),Z7026,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4131 u20 20) u84 84)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4917 u20 20) u84 84) u117 117),Z35,Z35⟩,⟨Z1030,(R Z5445 u107 107),Z1030,Z1030⟩,⟨(R u7 Z1993 7),Z6328,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3339,(R Z7748 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5066 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1312 u28 28),(R Z5639 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2285,(R Z6568 u28 28),Z2285,Z2285⟩,Z3569⟩,⟨⟨(R u76 Z581 76),(R (R Z5165 u20 20) u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1585,(R Z5824 u117 117),Z1585,Z1585⟩,⟨Z2632,Z6859,Z2632,Z2632⟩,Z3803⟩,⟨⟨Z758,(R Z5317 u90 90),Z758,Z758⟩,⟨Z1790,Z6086,Z1790,Z1790⟩,⟨(R u121 Z2960 121),(R Z7249 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4953,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5482,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2093 57),Z6378,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3386,Z7797,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1376,(R Z5683 u117 117),Z1376,Z1376⟩,⟨(R u126 Z2393 126),(R Z6646 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3615⟩,⟨⟨(R u76 Z597 76),(R Z5198 u90 90),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1640,Z5958,Z1640,Z1640⟩,⟨Z2674,(R Z6891 u28 28),Z2674,Z2674⟩,Z3860⟩,⟨⟨Z800,(R Z5350 u90 90),Z800,Z800⟩,⟨Z1824,Z6138,Z1824,Z1824⟩,⟨(R u57 Z3021 57),(R Z7456 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4321⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z5012 u107 107),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1128,(R Z5551 u107 107),Z1128,Z1128⟩,⟨Z2177,Z6452,Z2177,Z2177⟩,Z3469⟩,⟨⟨Z446,(R (R Z5109 u20 20) u84 84),Z446,Z446⟩,⟨(R u76 Z1439 76),Z5761,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R Z6738 u28 28),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,Z3694⟩,⟨⟨Z652,Z5227,Z652,Z652⟩,⟨(R u65 Z1695 65),Z5996,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2840 63),Z6965,(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z3883⟩,⟨⟨(R u65 Z854 65),(R (R Z5383 u90 90) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1848,Z6192,Z1848,Z1848⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7568 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R Z4554 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4715 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z940 u20 20),(R Z5422 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u38 Z1937 38),Z6300,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7713 u104 104),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z5043 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1239 57),Z5615,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2250,(R Z6536 u28 28),Z2250,Z2250⟩,Z3533⟩,⟨⟨(R u76 Z522 76),(R (R Z5149 u20 20) u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1554,(R (R Z5798 u107 107) u117 117),Z1554,Z1554⟩,⟨(R Z2586 u54 54),(R Z6839 u28 28),(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3776⟩,⟨⟨(R u7 Z710 7),Z5287,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1758,Z6052,Z1758,Z1758⟩,⟨(R (R u57 Z2948 57) u61 61),Z7145,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R Z4143 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4928 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,(R Z5450 u117 117),Z1046,Z1046⟩,⟨(R u71 Z2016 71),Z6336,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3353,(R (R Z7754 u28 28) u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5071 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1358,(R Z5663 u107 107),Z1358,Z1358⟩,⟨(R Z2289 u107 107),Z6586,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3575⟩,⟨⟨(R u76 Z585 76),(R (R Z5170 u20 20) u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5833 u117 117),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2655,(R Z6867 u116 116),Z2655,Z2655⟩,Z3809⟩,⟨⟨(R Z779 u12 12),(R (R Z5331 u90 90) u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1803,Z6102,Z1803,Z1803⟩,⟨(R u121 Z2964 121),(R Z7273 u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4961,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1104,Z5492,Z1104,Z1104⟩,⟨(R u121 Z2119 121),Z6388,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3413,(R Z7806 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z387,(R (R Z5092 u20 20) u84 84),Z387,Z387⟩,⟨Z1381,(R Z5689 u117 117),Z1381,Z1381⟩,⟨(R u63 (R u47 Z2407 47) 63),Z6658,(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,Z3620⟩,⟨⟨(R u77 Z631 77),(R Z5202 u90 90),(R u77 Z631 77),(R u77 Z631 77)⟩,⟨(R Z1654 u128 128),Z5970,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2738,Z6895,Z2738,Z2738⟩,Z3866⟩,⟨⟨Z808,(R Z5357 u90 90),Z808,Z808⟩,⟨Z1828,Z6148,Z1828,Z1828⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7472 u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,Z4399⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5016,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1139 7),Z5566,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2186,Z6466,Z2186,Z2186⟩,Z3475⟩,⟨⟨Z459,(R (R Z5117 u20 20) u84 84),Z459,Z459⟩,⟨(R (R Z1469 u30 30) u61 61),Z5768,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6744,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3710⟩,⟨⟨(R (R (R Z676 u13 13) u30 30) u46 46),Z5241,(R (R (R Z676 u13 13) u30 30) u46 46),(R (R (R Z676 u13 13) u30 30) u46 46)⟩,⟨(R u65 Z1703 65),Z6008,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2857 120),(R Z6992 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4059 u90 90)⟩,⟨⟨Z873,(R Z5390 u90 90),Z873,Z873⟩,⟨(R (R Z1867 u104 104) u116 116),Z6200,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7590 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,Z4583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4908 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,Z5429,Z958,Z958⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),(R Z6310 u28 28),(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,⟨Z3322,(R (R Z7736 u28 28) u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z315 7),(R Z5052 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1274 121),(R (R Z5621 u107 107) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2259,(R Z6546 u28 28),Z2259,Z2259⟩,Z3547⟩,⟨⟨(R u76 Z573 76),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1558,(R Z5805 u107 107),Z1558,Z1558⟩,⟨(R Z2608 u116 116),(R Z6844 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3783⟩,⟨⟨(R u47 (R u7 Z723 7) 47),(R Z5294 u117 117),(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨Z1762,Z6066,Z1762,Z1762⟩,⟨(R u121 Z2952 121),(R Z7153 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4162 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4935,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5469 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u38 Z2032 38),Z6356,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z3372,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5076 u20 20) u84 84) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1365 u28 28),(R Z5668 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u77 Z2330 77),Z6606,(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3591⟩,⟨⟨(R u76 Z589 76),(R (R Z5176 u20 20) u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1614,(R Z5843 u117 117),Z1614,Z1614⟩,⟨(R Z2660 u116 116),(R Z6879 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3830⟩,⟨⟨Z788,(R Z5340 u90 90),Z788,Z788⟩,⟨(R Z1816 u107 107),Z6114,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7413 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4977,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1114,Z5514,Z1114,Z1114⟩,⟨Z2136,Z6408,Z2136,Z2136⟩,⟨Z3425,(R Z7813 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z5096 u20 20) u84 84),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1389,Z5696,Z1389,Z1389⟩,⟨(R u47 Z2423 47),(R Z6674 u104 104),(R u47 Z2423 47),(R u47 Z2423 47)⟩,Z3649⟩,⟨⟨(R u77 Z638 77),Z5212,(R u77 Z638 77),(R u77 Z638 77)⟩,⟨Z1659,Z5978,Z1659,Z1659⟩,⟨(R (R Z2744 u54 54) u61 61),Z6900,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3875⟩,⟨⟨(R u1 Z823 1),(R (R Z5373 u90 90) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1832,(R Z6162 u116 116),Z1832,Z1832⟩,⟨(R u121 Z3046 121),(R Z7522 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4439⟩⟩,⟨⟨⟨Z247,(R Z5022 u107 107),Z247,Z247⟩,⟨(R u7 Z1146 7),(R Z5582 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u47 Z2194 47),Z6478,(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3500⟩,⟨⟨Z473,(R (R Z5121 u20 20) u84 84),Z473,Z473⟩,⟨(R u77 Z1476 77),Z5774,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u57 Z2518 57),(R Z6759 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3727⟩,⟨⟨(R u77 Z680 77),Z5251,(R u77 Z680 77),(R u77 Z680 77)⟩,⟨(R u38 Z1713 38),Z6016,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6997 u28 28),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,Z4091⟩,⟨⟨(R Z887 u20 20),(R Z5395 u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u38 Z1874 38),Z6210,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u126 Z3197 126),(R (R Z7595 u28 28) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4607 u107 107) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4643,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z913 u84 84),(R Z5403 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R Z1920 u69 69) u102 102) u117 117),Z6220,(R (R (R Z1920 u69 69) u102 102) u117 117),(R (R (R Z1920 u69 69) u102 102) u117 117)⟩,⟨(R u126 Z3206 126),Z7659,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z290,Z5030,Z290,Z290⟩,⟨(R (R Z1205 u20 20) u56 56),Z5596,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u47 Z2208 47),Z6492,(R u47 Z2208 47),(R u47 Z2208 47)⟩,Z3517⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5129 u20 20) u84 84) u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 Z1535 126),(R Z5789 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2548 121),(R Z6791 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3739⟩,⟨⟨(R u77 Z687 77),(R Z5273 u117 117),(R u77 Z687 77),(R u77 Z687 77)⟩,⟨(R u38 Z1729 38),Z6030,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u57 Z2936 57),(R Z7020 u116 116),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4123 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4914 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z969 u87 87),Z5436,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u7 Z1987 7),Z6322,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3328,(R (R Z7743 u28 28) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5063 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1282 u90 90),Z5633,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2282,(R (R Z6562 u28 28) u116 116),Z2282,Z2282⟩,Z3564⟩,⟨⟨(R u76 Z578 76),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1574,(R Z5819 u117 117),Z1574,Z1574⟩,⟨Z2619,(R Z6854 u116 116),Z2619,Z2619⟩,Z3795⟩,⟨⟨(R u77 (R u71 Z742 71) 77),(R Z5303 u117 117),(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨Z1787,Z6080,Z1787,Z1787⟩,⟨(R u121 Z2957 121),(R (R Z7165 u104 104) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4175 u20 20) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4948 u90 90) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1082,(R Z5476 u107 107),Z1082,Z1082⟩,⟨(R u57 Z2086 57),Z6372,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3382,(R Z7780 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1373,(R Z5678 u107 107),Z1373,Z1373⟩,⟨(R u126 Z2384 126),(R Z6634 u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3611⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5918,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2665,Z6888,Z2665,Z2665⟩,Z3854⟩,⟨⟨(R u76 Z797 76),(R Z5346 u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1821,(R Z6130 u28 28),Z1821,Z1821⟩,⟨Z3018,(R Z7445 u28 28),Z3018,Z3018⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4995,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1125,Z5530,Z1125,Z1125⟩,⟨(R Z2162 u46 46),Z6428,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3455,(R Z7828 u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5103 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u76 Z1426 76),(R Z5755 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2472,Z6713,Z2472,Z2472⟩,Z3689⟩,⟨⟨(R u77 (R Z649 u69 69) 77),Z5217,(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨(R u65 Z1689 65),(R Z5990 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2825,(R Z6949 u28 28),Z2825,Z2825⟩,Z3880⟩,⟨⟨(R u65 Z849 65),(R (R Z5378 u90 90) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1837,Z6184,Z1837,Z1837⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7547 u104 104),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4487⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4667,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R Z5410 u90 90),Z917,Z917⟩,⟨(R u38 Z1925 38),Z6294,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7688 u28 28),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z5038 u117 117),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u120 Z1228 120),Z5611,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2245,Z6520,Z2245,Z2245⟩,Z3525⟩,⟨⟨(R Z518 u12 12),(R (R Z5133 u20 20) u84 84),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u126 Z1546 126),(R Z5794 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2581 u54 54),Z6822,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3757⟩,⟨⟨Z696,(R (R Z5281 u107 107) u117 117),Z696,Z696⟩,⟨Z1752,Z6042,Z1752,Z1752⟩,⟨(R u57 Z2945 57),(R Z7032 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4139 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4919 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,Z5446,Z1032,Z1032⟩,⟨(R u47 (R u7 Z1995 7) 47),(R Z6330 u104 104),(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨Z3341,(R (R Z7749 u28 28) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R Z5067 u20 20) u84 84),(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5641,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u76 Z2286 76),Z6576,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3570⟩,⟨⟨(R u76 Z582 76),(R (R Z5166 u20 20) u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1591,Z5826,Z1591,Z1591⟩,⟨Z2637,(R Z6861 u116 116),Z2637,Z2637⟩,Z3805⟩,⟨⟨Z761,(R Z5321 u90 90),Z761,Z761⟩,⟨Z1791,(R Z6094 u116 116),Z1791,Z1791⟩,⟨(R u121 Z2961 121),(R Z7253 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4233⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4954,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5486,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2095 57),Z6380,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3388,(R Z7798 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5088 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1377,Z5685,Z1377,Z1377⟩,⟨(R Z2396 u102 102),Z6652,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3616⟩,⟨⟨(R u76 Z598 76),(R (R Z5199 u90 90) u107 107),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1643,Z5960,Z1643,Z1643⟩,⟨Z2680,Z6892,Z2680,Z2680⟩,Z3861⟩,⟨⟨(R u76 Z801 76),(R Z5353 u90 90),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1825,Z6142,Z1825,Z1825⟩,⟨(R u57 Z3022 57),Z7457,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4323⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z5013,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u7 Z1132 7),(R Z5552 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2180,(R Z6454 u28 28),Z2180,Z2180⟩,Z3470⟩,⟨⟨Z447,(R (R Z5110 u20 20) u84 84),Z447,Z447⟩,⟨(R (R Z1442 u84 84) u90 90),Z5762,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6740,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3696⟩,⟨⟨Z663,(R Z5231 u117 117),Z663,Z663⟩,⟨(R u65 Z1698 65),Z5998,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2842 63),Z6973,(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z3886⟩,⟨⟨(R u65 Z856 65),(R (R Z5384 u90 90) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1853,(R Z6194 u28 28),Z1853,Z1853⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7578 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R Z4555 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4904 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z941 u20 20),Z5423,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),Z6302,(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,⟨Z3318,(R Z7733 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z308 7),Z5045,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1242 57),(R Z5617 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2253,(R Z6538 u28 28),Z2253,Z2253⟩,Z3534⟩,⟨⟨(R u76 Z525 76),(R (R Z5150 u20 20) u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1555,(R Z5800 u107 107),Z1555,Z1555⟩,⟨Z2596,(R Z6840 u28 28),Z2596,Z2596⟩,Z3778⟩,⟨⟨(R u7 Z713 7),Z5290,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1759 u102 102),Z6054,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u121 Z2949 121),Z7146,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4151 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4931,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1054,Z5465,Z1054,Z1054⟩,⟨(R u71 Z2019 71),(R Z6342 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3355,(R Z7755 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1361,Z5665,Z1361,Z1361⟩,⟨Z2295,Z6588,Z2295,Z2295⟩,Z3577⟩,⟨⟨(R u76 Z586 76),(R (R Z5172 u20 20) u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5838,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2657,(R Z6872 u116 116),Z2657,Z2657⟩,Z3823⟩,⟨⟨(R Z780 u12 12),(R Z5332 u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1813 u107 107),Z6104,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2965,(R Z7276 u116 116),Z2965,Z2965⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4964,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,Z5509,Z1105,Z1105⟩,⟨(R u121 Z2126 121),(R Z6394 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3415,(R Z7808 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1384,Z5691,Z1384,Z1384⟩,⟨(R u47 Z2408 47),Z6660,(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3642⟩,⟨⟨(R u77 Z632 77),(R (R Z5204 u90 90) u117 117),(R u77 Z632 77),(R u77 Z632 77)⟩,⟨(R Z1655 u128 128),Z5972,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6896 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3868⟩,⟨⟨Z811,(R Z5358 u90 90),Z811,Z811⟩,⟨Z1829,(R Z6150 u104 104),Z1829,Z1829⟩,⟨(R u57 Z3032 57),(R (R Z7481 u104 104) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4415⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5017 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),Z5570,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2187,Z6468,Z2187,Z2187⟩,Z3489⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5118 u20 20) u84 84) u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R Z1470 u13 13) u30 30) u61 61),Z5769,(R (R (R Z1470 u13 13) u30 30) u61 61),(R (R (R Z1470 u13 13) u30 30) u61 61)⟩,⟨Z2507,(R Z6746 u116 116),Z2507,Z2507⟩,Z3712⟩,⟨⟨(R (R (R Z677 u13 13) u30 30) u46 46),(R Z5243 u117 117),(R (R (R Z677 u13 13) u30 30) u46 46),(R (R (R Z677 u13 13) u30 30) u46 46)⟩,⟨(R u65 Z1704 65),(R Z6010 u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6993 u28 28),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,Z4067⟩,⟨⟨Z882,(R Z5391 u90 90),Z882,Z882⟩,⟨(R (R Z1869 u104 104) u116 116),Z6202,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7591 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4591 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4909 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z964 u84 84) u87 87),Z5431,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1977,(R Z6312 u28 28),Z1977,Z1977⟩,⟨Z3323,(R (R Z7739 u28 28) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1276 121),Z5625,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2264 u12 12),(R Z6548 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3548⟩,⟨⟨(R u76 Z574 76),(R (R Z5155 u20 20) u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u63 Z1560 63),(R (R Z5807 u107 107) u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2610 u116 116),(R (R Z6846 u28 28) u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3786⟩,⟨⟨(R u47 (R u7 Z725 7) 47),Z5296,(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨(R Z1763 u102 102),Z6068,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2953 121),Z7154,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4163 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4937 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5471,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R u38 Z2041 38),(R Z6362 u28 28),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3373,(R (R Z7764 u28 28) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5078 u20 20) u84 84) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1368,Z5670,Z1368,Z1368⟩,⟨(R u77 Z2339 77),(R Z6610 u104 104),(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3593⟩,⟨⟨(R u76 Z590 76),(R (R Z5178 u20 20) u84 84),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5845,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2661 u116 116),(R Z6883 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3833⟩,⟨⟨(R u76 Z790 76),(R Z5342 u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1817 u107 107),Z6118,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7416,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4979,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1116,Z5516,Z1116,Z1116⟩,⟨Z2151,(R Z6410 u28 28),Z2151,Z2151⟩,⟨Z3427,(R Z7817 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5097 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1390,Z5700,Z1390,Z1390⟩,⟨Z2454,(R Z6676 u104 104),Z2454,Z2454⟩,Z3651⟩,⟨⟨(R u77 Z641 77),(R Z5213 u107 107),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R u1 Z1663 1),Z5980,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2745 u61 61),Z6905,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3876⟩,⟨⟨(R u65 Z840 65),(R Z5374 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1833,Z6174,Z1833,Z1833⟩,⟨(R u121 Z3048 121),(R Z7523 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4443⟩⟩,⟨⟨⟨(R u38 Z265 38),(R Z5023 u107 107),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R u7 Z1148 7),Z5588,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u47 Z2196 47),Z6480,(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3501⟩,⟨⟨(R u76 Z477 76),(R (R Z5122 u20 20) u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1484,(R Z5775 u117 117),Z1484,Z1484⟩,⟨(R u121 Z2535 121),(R Z6762 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3729⟩,⟨⟨(R u77 Z682 77),(R Z5254 u117 117),(R u77 Z682 77),(R u77 Z682 77)⟩,⟨(R u38 Z1717 38),(R Z6022 u116 116),(R u38 Z1717 38),(R u38 Z1717 38)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R Z6999 u28 28) u116 116),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,Z4095⟩,⟨⟨Z897,(R Z5397 u90 90),Z897,Z897⟩,⟨(R u38 Z1877 38),Z6212,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u126 Z3198 126),(R Z7596 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4615 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29160 ok29160)
