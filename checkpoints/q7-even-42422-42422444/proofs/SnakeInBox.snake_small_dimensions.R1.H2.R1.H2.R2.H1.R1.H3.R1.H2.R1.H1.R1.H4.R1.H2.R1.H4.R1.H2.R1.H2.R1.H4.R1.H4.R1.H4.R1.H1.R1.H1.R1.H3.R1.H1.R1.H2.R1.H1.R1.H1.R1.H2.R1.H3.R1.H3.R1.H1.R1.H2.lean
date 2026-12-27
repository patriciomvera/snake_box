import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s24000 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026904284635660312) (lf 90117) (lf 90117)) (node (lf 11476967587) (lf 6443188296) (lf 11476967587) (lf 11476967587)) (node (lf 4899528771) (lf 999900283352629284) (lf 4899528771) (lf 4899528771)) (lf 16175194321)) (node (node (lf 10268778629) (lf 8855464061865049227292) (lf 10268778629) (lf 10268778629)) (node (lf 10994736874783047434250) (lf 1035953265466703962) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14027448519) (lf 1071978769453793374) (lf 14027448519) (lf 14027448519)) (lf 3326221)) (node (node (lf 5570207763) (lf 98962489540660) (lf 5570207763) (lf 5570207763)) (node (lf 3557187603) (lf 855785093397463048) (lf 3557187603) (lf 3557187603)) (lf 6510288981) (lf 83571944194072)) (node (node (lf 14563877015) (lf 100062672404534) (lf 14563877015) (lf 14563877015)) (node (lf 12752076954) (lf 828753600833699860) (lf 12752076954) (lf 12752076954)) (lf 1892455) (lf 9328918618))) (node (node (node (lf 1138823) (lf 1117009266021662744) (lf 1138823) (lf 1138823)) (node (lf 11611185315) (lf 131948912394312) (lf 11611185315) (lf 11611185315)) (node (lf 44535120437257) (lf 7674737338654227218470) (lf 44535120437257) (lf 44535120437257)) (lf 2023635)) (node (node (lf 95118293082253) (lf 8412535047308448284716) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119232770189) (lf 136354877718624) (lf 95119232770189) (lf 95119232770189)) (lf 62128917192777) (lf 3244315)) (node (node (lf 46732801155093) (lf 954862084163272756) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098979476296319140) (lf 8191327221019652587528) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 50033349713947) (lf 98960878764043)) (node (node (lf 87421711769747) (lf 1117024661197946934) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362584112) (lf 7305604289999667413014) (lf 4362584112) (lf 4362584112)) (lf 135805189808295) (lf 16643784715))) (node (node (node (lf 1409392645) (lf 1080947480969691160) (lf 1409392645) (lf 1409392645)) (node (lf 56628540137507) (lf 1117018065604477004) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535388921925) (lf 1071957878195994672) (lf 44535388921925) (lf 44535388921925)) (lf 17249018073)) (node (node (lf 1302673) (lf 8855392013067104190508) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 134702523662358) (lf 7449468971) (lf 7449468971)) (lf 6107603027) (lf 3178801)) (node (node (lf 117110136316053) (lf 8855464075059188760628) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653869361651925158) (lf 7305586270103599759372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14966964382) (lf 105559559241739)) (node (node (lf 2080595991) (lf 1117009268706017344) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 972878684648833046) (lf 5033746499) (lf 5033746499)) (lf 60480320978986) (lf 7822194189957278826520))) (node (node (node (lf 73735) (lf 1116998271173656604) (lf 73735) (lf 73735)) (node (lf 12416508041) (lf 1080980466318442580) (lf 12416508041) (lf 12416508041)) (node (lf 1062963875027697860) (lf 972885284000301124) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3195139)) (node (node (lf 5435957261) (lf 819754093060210740) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446959) (lf 7305577260705321746440) (lf 62126769446959) (lf 62126769446959)) (lf 119311307530437) (lf 3195211)) (node (node (lf 6715326495144419672198) (lf 918834385582129206) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288703129) (lf 882806691430170636) (lf 106115288703129) (lf 106115288703129)) (lf 15504023779) (lf 112159246467148)) (node (node (lf 10671595673) (lf 1080969471202246720) (lf 10671595673) (lf 10671595673)) (node (lf 55531042086981) (lf 7305703371390492999706) (lf 55531042086981) (lf 55531042086981)) (lf 7449960551) (lf 7822239225953552613400)))) (node (node (node (node (lf 548871) (lf 136349642981400) (lf 548871) (lf 548871)) (node (lf 12013854883) (lf 16643735624) (lf 12013854883) (lf 12013854883)) (node (lf 113263053914246) (lf 7969885242734605287460) (lf 113263053914246) (lf 113263053914246)) (lf 17248952529)) (node (node (lf 352267) (lf 1080949679992946716) (lf 352267) (lf 352267)) (node (lf 783720904639398026) (lf 126450951569498) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972619) (lf 8781587035567761784900) (lf 14966972619) (lf 14966972619)) (lf 3260687)) (node (node (lf 12013707411) (lf 1080962874132201524) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 936849886690279432) (lf 12148170899) (lf 12148170899)) (lf 6510288921) (lf 810733698323546123)) (node (node (lf 10268876937) (lf 1035927976699232310) (lf 10268876937) (lf 10268876937)) (node (lf 4362592311) (lf 936849887495585812) (lf 4362592311) (lf 4362592311)) (lf 16040911075) (lf 16643735559))) (node (node (node (lf 1204363) (lf 83569997987864) (lf 1204363) (lf 1204363)) (node (lf 125905692565667) (lf 8486457149184428113996) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 7305703380186586021930) (lf 1663051) (lf 1663051)) (lf 1728691)) (node (node (lf 112711552835717) (lf 864785691287486508) (lf 112711552835717) (lf 112711552835717)) (node (lf 792728653582860428) (lf 1035953265735155812) (lf 792728653582860428) (lf 792728653582860428)) (lf 101553901350691461298487312) (lf 3227941)) (node (node (lf 83418980732527781374738436) (lf 1026919677798596660) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1098979476296204436) (lf 6124985642184786214924) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 50033282596890) (lf 98965106933812)) (node (node (lf 1286173) (lf 136352327336000) (lf 1286173) (lf 1286173)) (node (lf 12953575609) (lf 7969732112650693017622) (lf 12953575609) (lf 12953575609)) (lf 1892581) (lf 136354743484427))) (node (node (node (lf 4630683653) (lf 8486276978811053899804) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912193109417990) (lf 1080976068272013388) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 43985633099844) (lf 7969885249331675054128) (lf 43985633099844) (lf 43985633099844)) (lf 2105581)) (node (node (lf 1433739) (lf 94565114265644) (lf 1433739) (lf 1433739)) (node (lf 11879702699) (lf 134703463465030) (lf 11879702699) (lf 11879702699)) (lf 6107586579) (lf 3309887)) (node (node (lf 117110136283269) (lf 1117019163505508404) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653868811560468630) (lf 828747003226963980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 53332622901328) (lf 116557292929096)) (node (node (lf 6375596055) (lf 105560230543424) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 7305793441184017317910) (lf 15235326147) (lf 15235326147)) (lf 16175177933) (lf 774702705905336344))) (node (node (node (lf 1122439) (lf 8486457122796149047324) (lf 1122439) (lf 1122439)) (node (lf 1450149) (lf 1117018066141347924) (lf 1450149) (lf 1450149)) (node (lf 1062963875027648652) (lf 936857586492899398) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3285391)) (node (node (lf 9731940489) (lf 8412535051706494795828) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 6124994647185017716744) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1098997070630109332) (lf 3244369)) (node (node (lf 819742003734659206) (lf 8855355989767643299894) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136901614280857) (lf 972878683977744396) (lf 136901614280857) (lf 136901614280857)) (lf 15504007331) (lf 1026932871938015243)) (node (node (lf 12953297041) (lf 112156226453576) (lf 12953297041) (lf 12953297041)) (node (lf 125907840311491) (lf 828753601907441700) (lf 125907840311491) (lf 125907840311491)) (lf 131957436235950) (lf 8486322012608304431128)))) (node (node (node (node (lf 548883) (lf 8412634115505134338072) (lf 548883) (lf 548883)) (node (lf 8338730055520019054755) (lf 131948912312392) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035941177349128326) (lf 855785095410728998) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 9445818464107209818288)) (node (node (lf 1400971) (lf 810742495758942252) (lf 1400971) (lf 1400971)) (node (lf 24741897609229) (lf 16643866714) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 8191327255104513048646) (lf 16040845519) (lf 16040845519)) (lf 3277077)) (node (node (lf 14161207443) (lf 8486421107193269551156) (lf 14161207443) (lf 14161207443)) (node (lf 1466531) (lf 7305793433487435923464) (lf 1466531) (lf 1466531)) (lf 48933972287513) (lf 1026906483658555403)) (node (node (lf 119309428007061) (lf 8486529194683838267446) (lf 119309428007061) (lf 119309428007061)) (node (lf 11732417495893667069982) (lf 7305793440084505690132) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 16040911015) (lf 125353386082400))) (node (node (node (lf 1597587) (lf 1035911484024815640) (lf 1597587) (lf 1597587)) (node (lf 15369347237) (lf 112157300310092) (lf 15369347237) (lf 15369347237)) (node (lf 99740291233317385855918090) (lf 972878685991010346) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2007253)) (node (node (lf 7527046280383705464964) (lf 954857684640268332) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062946280693858444) (lf 136354743533668) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 131955422773452) (lf 3227943)) (node (node (lf 117108257235091) (lf 136351522177076) (lf 117108257235091) (lf 117108257235091)) (node (lf 30239925518358) (lf 7010429357724455305228) (lf 30239925518358) (lf 30239925518358)) (lf 6510338079) (lf 98963160465419)) (node (node (lf 15944663597068) (lf 8855355995265201438784) (lf 15944663597068) (lf 15944663597068)) (node (lf 12953526449) (lf 7969741119849947774998) (lf 12953526449) (lf 12953526449)) (lf 16712081637) (lf 136355549077616))) (node (node (node (lf 13221568645) (lf 1116991674103791644) (lf 13221568645) (lf 13221568645)) (node (lf 15503581351) (lf 1026937269984641108) (lf 15503581351) (lf 15503581351)) (node (lf 114912724082885) (lf 882809992917844030) (lf 114912724082885) (lf 114912724082885)) (lf 901182)) (node (node (lf 1695879) (lf 1035922479141093420) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 1103500669115629636) (lf 11745452199) (lf 11745452199)) (lf 1744981) (lf 3260741)) (node (node (lf 7822230218758660702340) (lf 864791190053584950) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 136901614297269) (lf 8781343810401557757964) (lf 136901614297269) (lf 136901614297269)) (lf 6510280784) (lf 125353386082376)) (node (node (lf 1564831) (lf 105560230592576) (lf 1564831) (lf 1564831)) (node (lf 14161633475) (lf 7674737329858134196246) (lf 14161633475) (lf 14161633475)) (lf 15906480301) (lf 7822230218754297856024))) (node (node (node (lf 1122313) (lf 85769021243420) (lf 1122313) (lf 1122313)) (node (lf 12416589961) (lf 1080980466318524500) (lf 12416589961) (lf 12416589961)) (node (lf 6376005711) (lf 936859785516154954) (lf 6376005711) (lf 6376005711)) (lf 3211529)) (node (node (lf 1187977) (lf 864790089333997620) (lf 1187977) (lf 1187977)) (node (lf 12953460909) (lf 7305586267904576503816) (lf 12953460909) (lf 12953460909)) (lf 6376071239) (lf 3309935)) (node (node (lf 48929945346057) (lf 8412670160794827784246) (lf 48929945346057) (lf 48929945346057)) (node (lf 16711622809) (lf 7674737324360576057356) (lf 16711622809) (lf 16711622809)) (lf 6778798116) (lf 116554675683335)) (node (node (lf 105563720745112) (lf 112157300195400) (lf 105563720745112) (lf 105563720745112)) (node (lf 125907840311429) (lf 828759099465662500) (lf 125907840311429) (lf 125907840311429)) (lf 1974385) (lf 8412580072309605793816)))) (node (node (node (node (lf 1138821) (lf 8412670144302153367576) (lf 1138821) (lf 1138821)) (node (lf 55528894341157) (lf 136354743484488) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852103) (lf 936849888703545382) (lf 48933703852103) (lf 48933703852103)) (lf 6577340466)) (node (node (lf 42334217805837) (lf 1116991675177533484) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741830492172) (lf 1080989262411497568) (lf 24741830492172) (lf 24741830492172)) (node (lf 62127843434569) (lf 8191327257303536304202) (lf 62127843434569) (lf 62127843434569)) (lf 3277079)) (node (node (lf 29139004465171) (lf 954862083089530932) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557179412) (lf 7969885227341442498568) (lf 3557179412) (lf 3557179412)) (lf 136354006204568) (lf 94562832187399)) (node (node (lf 1269787) (lf 1035927976967716918) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 7969885233938512265236) (lf 12819292335) (lf 12819292335)) (lf 131407143526567) (lf 7114326027))) (node (node (node (lf 872488965) (lf 1026904285038542872) (lf 872488965) (lf 872488965)) (node (lf 99517413499013) (lf 112157300359244) (lf 99517413499013) (lf 99517413499013)) (node (lf 113263389532298) (lf 882806693846089776) (lf 113263389532298) (lf 113263389532298)) (lf 16577781943)) (node (node (lf 385031) (lf 918828888426643500) (lf 385031) (lf 385031)) (node (lf 4228259887) (lf 136355548889194) (lf 4228259887) (lf 4228259887)) (lf 131955422773392) (lf 3162411)) (node (node (lf 99516339658901) (lf 1080962874132398132) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015642841255) (lf 7674512144379207122956) (lf 105015642841255) (lf 105015642841255)) (lf 778319) (lf 100062001020939)) (node (node (lf 86322065875085) (lf 8412670166292385923136) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 855785094336987158) (lf 1597507) (lf 1597507)) (lf 136355549855972) (lf 8486204919017992585240))) (node (node (node (lf 11074183301) (lf 8855256896282189807644) (lf 11074183301) (lf 11074183301)) (node (lf 12416508069) (lf 136353669660756) (lf 12416508069) (lf 12416508069)) (node (lf 130306155323589) (lf 1071961177267748926) (lf 130306155323589) (lf 130306155323589)) (lf 17248952513)) (node (node (lf 7600842271574581133446) (lf 8855473077860397006892) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452263) (lf 5534653800828964536328) (lf 16040452263) (lf 16040452263)) (lf 48384216547348) (lf 3227975)) (node (node (lf 30238650343447) (lf 1035927976699035702) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639129) (lf 828755799320117260) (lf 12416639129) (lf 12416639129)) (lf 6778806339) (lf 7114129419)) (node (node (lf 14966579355) (lf 1026926275271098432) (lf 14966579355) (lf 14966579355)) (node (lf 55530505150531) (lf 8781623039076013375510) (lf 55530505150531) (lf 55530505150531)) (lf 7584211051) (lf 810731502924365848))) (node (node (node (lf 79791760533807327459983364) (lf 85769021292572) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 828759099600830600) (lf 126450683084890) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7449731147) (lf 999913478834339920) (lf 7449731147) (lf 7449731147)) (lf 3178765)) (node (node (lf 14027202705) (lf 8855301945472603127860) (lf 14027202705) (lf 14027202705)) (node (lf 16174817457) (lf 828747002958528520) (lf 16174817457) (lf 16174817457)) (lf 51682952757318) (lf 100064618266635)) (node (node (lf 84122774184073) (lf 1117009268034928694) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819194011) (lf 8781559983183671934988) (lf 12819194011) (lf 12819194011)) (lf 15906676933) (lf 1026937269984591883)) (node (node (lf 1335331) (lf 1035944469373550664) (lf 1335331) (lf 1335331)) (node (lf 1026932878448541828) (lf 882806693040783396) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 62129789599792) (lf 918817891968155672))))) (node (node (node (node (node (lf 155653) (lf 1035911484024619032) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 125351037190216) (lf 12013838499) (lf 12013838499)) (node (lf 6912811079) (lf 1071957877390688292) (lf 6912811079) (lf 6912811079)) (lf 16175177937)) (node (node (lf 684626317392527492) (lf 1035913683316555804) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11745468587) (lf 125351439925338) (lf 11745468587) (lf 11745468587)) (node (lf 14966989007) (lf 7674737355146901635140) (lf 14966989007) (lf 14966989007)) (lf 3162383)) (node (node (lf 1812127763) (lf 1026919677798449204) (lf 1812127763) (lf 1812127763)) (node (lf 12282405043) (lf 882806691161735176) (lf 12282405043) (lf 12282405043)) (lf 5973385289) (lf 1080947482513244184)) (node (node (lf 101715094462601) (lf 1080963973643976758) (lf 101715094462601) (lf 101715094462601)) (node (lf 11946770586) (lf 855785094202769428) (lf 11946770586) (lf 11946770586)) (lf 61029808136231) (lf 125351037190155))) (node (node (node (lf 1204359) (lf 83569326899224) (lf 1204359) (lf 1204359)) (node (lf 12148056227) (lf 16643866696) (lf 12148056227) (lf 12148056227)) (node (lf 48933166948361) (lf 7969885243834116915238) (lf 48933166948361) (lf 48933166948361)) (lf 2023603)) (node (node (lf 112710479126669) (lf 819749697295401004) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390243469) (lf 131948912394336) (lf 97318390243469) (lf 97318390243469)) (lf 53331750363153) (lf 3277083)) (node (node (lf 29139004465157) (lf 8855392017465150701620) (lf 29139004465157) (lf 29139004465157)) (node (lf 1098979476296319124) (lf 5534689831825006821388) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 51683154083914) (lf 918833289090400308)) (node (node (lf 10671595675) (lf 954868679756546112) (lf 10671595675) (lf 10671595675)) (node (lf 532542) (lf 828752501456273430) (lf 532542) (lf 532542)) (lf 9076870067985174806694) (lf 1035953267681312868))) (node (node (node (lf 2483134469) (lf 136349643259928) (lf 2483134469) (lf 2483134469)) (node (lf 56628540203047) (lf 1035940071595622476) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921869) (lf 7305766433879904206896) (lf 44535388921869) (lf 44535388921869)) (lf 17249018041)) (node (node (lf 1433745) (lf 1117009267363840044) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 1103489670912180246) (lf 4228243495) (lf 4228243495)) (lf 5704933443) (lf 3211569)) (node (node (lf 99516339626117) (lf 1117018063993864244) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 7674521151578461880332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14966964382) (lf 1080969471201902603)) (node (node (lf 4228112411) (lf 105559559454784) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 999900282413105174) (lf 13356277955) (lf 13356277955)) (lf 60480320782378) (lf 774702704831594520))) (node (node (node (lf 188423) (lf 1026906483658915868) (lf 188423) (lf 188423)) (node (lf 1515687) (lf 136353669709908) (lf 1515687) (lf 1515687)) (node (lf 936861435992506508) (lf 999906881764573252) (lf 936861435992506508) (lf 936861435992506508)) (lf 3219847)) (node (node (lf 3288473609) (lf 7822239241346715402292) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446957) (lf 7674512142180183867400) (lf 62126769446957) (lf 62126769446957)) (lf 117112149942421) (lf 3260747)) (node (node (lf 711652314142883974) (lf 918834385984782390) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 136902151184565) (lf 891813890684928012) (lf 136902151184565) (lf 136902151184565)) (lf 15369789635) (lf 112156226453515)) (node (node (lf 12953313433) (lf 136352327614528) (lf 12953313433) (lf 12953313433)) (node (lf 97926090784102505085681668) (lf 882806692369694746) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7449960495) (lf 819738701105381400)))) (node (node (node (node (lf 286731) (lf 7822338305145354944536) (lf 286731) (lf 286731)) (node (lf 15235080355) (lf 125351037239368) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177349128326) (lf 828755801064947750) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 17248952497)) (node (node (lf 614411) (lf 136349911695388) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 1080990361923141722) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 7969930297422576746566) (lf 16040714443) (lf 16040714443)) (lf 3293455)) (node (node (lf 14161191059) (lf 136351522029620) (lf 14161191059) (lf 14161191059)) (node (lf 1499315) (lf 972878683709308936) (lf 1499315) (lf 1499315)) (lf 5973286937) (lf 864776894657298443)) (node (node (lf 12416393365) (lf 100062672453686) (lf 12416393365) (lf 12416393365)) (node (lf 4362592303) (lf 972878684514615316) (lf 4362592303) (lf 4362592303)) (lf 15504007367) (lf 16643735563))) (node (node (node (lf 1335435) (lf 1080947480969560088) (lf 1335435) (lf 1335435)) (node (lf 125906229436579) (lf 1117009269511323724) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829979623499) (lf 882806693443436586) (lf 58829979623499) (lf 58829979623499)) (lf 1108019663920054450)) (node (node (lf 112711552966797) (lf 864785693569187884) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062946280693907620) (lf 8855473108646722584676) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 101553901350691461298454544) (lf 3309861)) (node (node (lf 83418980840614172431630340) (lf 1035926877187555380) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1499191) (lf 6272559594774731063308) (lf 1499191) (lf 1499191)) (lf 6510338139) (lf 98962086723595)) (node (node (lf 15944730714125) (lf 918839883542921280) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575601) (lf 828753600967917590) (lf 12953575601) (lf 12953575601)) (lf 16712081639) (lf 1080990363466727526))) (node (node (node (lf 9463472261) (lf 8855211860285916020764) (lf 9463472261) (lf 9463472261)) (node (lf 12282290339) (lf 136353132920908) (lf 12282290339) (lf 12282290339)) (node (lf 43985633099788) (lf 8191327243009885143088) (lf 43985633099788) (lf 43985633099788)) (lf 17181868268)) (node (node (lf 1695883) (lf 1080958476085837868) (lf 1695883) (lf 1695883)) (node (lf 11879702695) (lf 134704134553680) (lf 11879702695) (lf 11879702695)) (lf 14295916739) (lf 3350935)) (node (node (lf 6641530511650192507012) (lf 1080962874132480052) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288719541) (lf 7010456379322219577356) (lf 106115288719541) (lf 106115288719541)) (lf 6510329944) (lf 9060433992)) (node (node (lf 6375858207) (lf 1080969471202115648) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 7674728322658879438870) (lf 13624729795) (lf 13624729795)) (lf 16175177901) (lf 8855211858086892765208))) (node (node (node (lf 1237127) (lf 1117009266290098204) (lf 1237127) (lf 1237127)) (node (lf 12416491657) (lf 1035944469642133588) (lf 12416491657) (lf 12416491657)) (node (lf 1695823) (lf 972886383511928902) (lf 1695823) (lf 1695823)) (lf 3293443)) (node (node (lf 1187981) (lf 819754095341912116) (lf 1187981) (lf 1187981)) (node (lf 11216124826914795126800) (lf 6493929528659879837704) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 9002984002601856041108) (lf 3342673)) (node (node (lf 1253401) (lf 1117004869988352054) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 1071957875780075532) (lf 12953526425) (lf 12953526425)) (lf 1035953273856082082) (lf 112157300195339)) (node (node (lf 12953264273) (lf 112156629106760) (lf 12953264273) (lf 12953264273)) (node (lf 125908377182403) (lf 7305658340891777351716) (lf 125908377182403) (lf 125908377182403)) (lf 131957436039342) (lf 8855256894083166552088)))) (node (node (node (node (lf 548899) (lf 8486421091800106762264) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 16643784776) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 882806693175001126) (lf 44535120453701) (lf 44535120453701)) (lf 811091)) (node (node (lf 1663115) (lf 8412526040109193527340) (lf 1663115) (lf 1663115)) (node (lf 26941055082509) (lf 136355548889178) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297862) (lf 8781623065464292442182) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3293461)) (node (node (lf 14161240211) (lf 918833287144243252) (lf 14161240211) (lf 14161240211)) (node (lf 1466515) (lf 7674728314962298044424) (lf 1466515) (lf 1466515)) (lf 136903762026649) (lf 85769020735499)) (node (node (lf 14563877001) (lf 1026920777712959542) (lf 14563877001) (lf 14563877001)) (node (lf 12953575607) (lf 7969876226739257507860) (lf 12953575607) (lf 12953575607)) (lf 16577781959) (lf 125351037239307))) (node (node (node (lf 1597603) (lf 1080947480969609240) (lf 1597603) (lf 1597603)) (node (lf 12148056197) (lf 1080976068271882316) (lf 12148056197) (lf 12148056197)) (node (lf 113813212455107) (lf 1071957877793341482) (lf 113813212455107) (lf 113813212455107)) (lf 2007221)) (node (node (lf 7527046286980976582794) (lf 94564040376364) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1433647) (lf 1117024664284954724) (lf 1433647) (lf 1433647)) (lf 114912791199888) (lf 3260711)) (node (node (lf 99516339626131) (lf 1026919677798645812) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091751) (lf 7231790286609372577804) (lf 105015777091751) (lf 105015777091751)) (lf 6510338127) (lf 1080962874132037643)) (node (node (lf 1946320908) (lf 1117004870659440704) (lf 1946320908) (lf 1946320908)) (node (lf 17248559289) (lf 7305703369191469744150) (lf 17248559289) (lf 17248559289)) (lf 1974501) (lf 136355548889099))) (node (node (node (lf 10000375941) (lf 819740900128636956) (lf 10000375941) (lf 10000375941)) (node (lf 15503646887) (lf 1035944469373599828) (lf 15503646887) (lf 15503646887)) (node (lf 114912724082829) (lf 891817192172601406) (lf 114912724082829) (lf 114912724082829)) (lf 770110)) (node (node (lf 1433759) (lf 94565114314796) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 1103500669249847366) (lf 12819226795) (lf 12819226795)) (lf 46734814781461) (lf 3293509)) (node (node (lf 7822230220957683957892) (lf 864791190456238134) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526455) (lf 828752500785184780) (lf 12953526455) (lf 12953526455)) (lf 1859683) (lf 125353654517832)) (node (node (lf 1826975) (lf 1080969471202164800) (lf 1826975) (lf 1826975)) (node (lf 15235375299) (lf 7969885235038023893014) (lf 15235375299) (lf 15235375299)) (lf 1080994217999302828) (lf 810731502253277208))) (node (node (node (lf 40133852209157) (lf 136349911564316) (lf 40133852209157) (lf 40133852209157)) (node (lf 1515697) (lf 136353669791828) (lf 1515697) (lf 1515697)) (node (lf 7449747535) (lf 972888582535184458) (lf 7449747535) (lf 7449747535)) (lf 3227913)) (node (node (lf 14026940553) (lf 864790090541957172) (lf 14026940553) (lf 14026940553)) (node (lf 16174686381) (lf 7674521149379438624776) (lf 16174686381) (lf 16174686381)) (lf 6376071191) (lf 3252619)) (node (node (lf 48929945329673) (lf 8486457137089800208438) (lf 48929945329673) (lf 48929945329673)) (node (lf 9150449853405433594008) (lf 7969885229540465754124) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 55531914428452) (lf 116557293027412)) (node (node (lf 105563720745104) (lf 136353132675144) (lf 105563720745104) (lf 105563720745104)) (node (lf 125908377182341) (lf 7305703376888051138596) (lf 125908377182341) (lf 125908377182341)) (lf 62129856716849) (lf 8486367048604578218008)))) (node (node (node (node (lf 1204357) (lf 8486457120597125791768) (lf 1204357) (lf 1204357)) (node (lf 55528894275589) (lf 126450951569480) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535120453641) (lf 972878685722574886) (lf 44535120453641) (lf 44535120453641)) (lf 2007267)) (node (node (lf 80999653353768227677749252) (lf 819749695013699628) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 136354743484512) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395977) (lf 8191327260602071187536) (lf 53331750395977) (lf 53331750395977)) (lf 3293463)) (node (node (lf 46732801122323) (lf 954862083492184116) (lf 46732801122323) (lf 46732801122323)) (node (lf 29140413874196) (lf 8191246156226359771144) (lf 29140413874196) (lf 29140413874196)) (lf 16644776088) (lf 94567060275244)) (node (node (lf 10404098780955983101962) (lf 1117019163639726134) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12819292319) (lf 7674755343157132083220) (lf 12819292319) (lf 12819292319)) (lf 127008828350631) (lf 131948912312331))) (node (node (node (lf 1409359877) (lf 8855464059666025971736) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565637) (lf 1080976068271931468) (lf 125905692565637) (lf 125905692565637)) (node (lf 112163810721930) (lf 891813893100847152) (lf 112163810721930) (lf 112163810721930)) (lf 136356019617974)) (node (node (lf 81605370723245044590002182) (lf 8486421102795223040044) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 1103464381204840456) (lf 7449485359) (lf 7449485359)) (lf 131955422757008) (lf 3195179)) (node (node (lf 117108525703317) (lf 136351522226228) (lf 117108525703317) (lf 117108525703317)) (node (lf 100617327796375) (lf 7969660049559096819724) (lf 100617327796375) (lf 100617327796375)) (lf 1827022) (lf 1035927978913873974)) (node (node (lf 10537312397) (lf 8486457142587358347328) (lf 10537312397) (lf 10537312397)) (node (lf 4765294659) (lf 882806692101259286) (lf 4765294659) (lf 4765294659)) (lf 61030076801099) (lf 8855139800492854706200))) (node (node (node (lf 13221666949) (lf 1116992773615435804) (lf 13221666949) (lf 13221666949)) (node (lf 1368229) (lf 1026937269984690260) (lf 1368229) (lf 1368229)) (node (lf 114912724033677) (lf 891820490707484740) (lf 114912724033677) (lf 114912724033677)) (lf 141303889133760)) (node (node (lf 1187857) (lf 1117019162968637484) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 828739306377019400) (lf 16040583343) (lf 16040583343)) (lf 396363501956268052) (lf 3293511)) (node (node (lf 3691192343) (lf 100062672257078) (lf 3691192343) (lf 3691192343)) (node (lf 16711622839) (lf 7453250294686092181516) (lf 16711622839) (lf 16711622839)) (lf 7181492323) (lf 131950455947336)) (node (node (lf 12819095703) (lf 8855464081656258527296) (lf 12819095703) (lf 12819095703)) (node (lf 46734412161093) (lf 8781650060673777647638) (lf 46734412161093) (lf 46734412161093)) (lf 7584211047) (lf 8855247886883911794712))) (node (node (node (lf 9740205138888510980100) (lf 1080949679992864796) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1400875) (lf 7114326106) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 1071971072872398928) (lf 6375989319) (lf 6375989319)) (lf 3195149)) (node (node (lf 1204243) (lf 1116998272784269364) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497320592) (lf 828752500516749320) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 51682952757270) (lf 9060286475)) (node (node (lf 119307280507029) (lf 100062001315894) (lf 119307280507029) (lf 119307280507029)) (node (lf 12013887643) (lf 828744804740546580) (lf 12013887643) (lf 12013887643)) (lf 15906676901) (lf 1080980467862077524)) (node (node (lf 2617548835) (lf 116555346772040) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276495052932) (lf 891813892295540772) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7583957040) (lf 954846689523990552))))) (node (node (node (node (node (lf 286725) (lf 83569997840408) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 7114276936) (lf 15235063971) (lf 15235063971)) (node (lf 6912794691) (lf 7305766427282834440228) (lf 6912794691) (lf 6912794691)) (lf 16175177905)) (node (node (lf 106507) (lf 8855473069064303984668) (lf 106507) (lf 106507)) (node (lf 11611234467) (lf 1080989262411497562) (lf 11611234467) (lf 11611234467)) (node (lf 16040730831) (lf 7969885260326791331908) (lf 16040730831) (lf 16040730831)) (lf 3211535)) (node (node (lf 10134659219) (lf 1035926877187407924) (lf 10134659219) (lf 10134659219)) (node (lf 1482931) (lf 891813890416492552) (lf 1482931) (lf 1482931)) (lf 5973385241) (lf 136349643497496)) (node (node (lf 119307280507017) (lf 136351656394806) (lf 119307280507017) (lf 119307280507017)) (node (lf 104465551409306) (lf 882806691967041556) (lf 104465551409306) (lf 104465551409306)) (lf 60480052543558) (lf 126450683035659))) (node (node (node (lf 1335431) (lf 1026904284635807768) (lf 1335431) (lf 1335431)) (node (lf 15369281699) (lf 136355548889160) (lf 15369281699) (lf 15369281699)) (node (lf 48933703852041) (lf 8191327237512327004198) (lf 48933703852041) (lf 48933703852041)) (lf 1859795)) (node (node (lf 112711552868493) (lf 8855256905078282829868) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577741) (lf 16643866720) (lf 130304007577741) (lf 130304007577741)) (lf 101553310987325458780586000) (lf 3293467)) (node (node (lf 46732801187861) (lf 1117009267900710964) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 5682263784414951669772) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 51683154083866) (lf 918833285130780683)) (node (node (lf 10537361555) (lf 1026926274868215872) (lf 10537361555) (lf 10537361555)) (node (lf 532528) (lf 7305649325995941199894) (lf 532528) (lf 532528)) (lf 16175128805) (lf 125351439925259))) (node (node (node (lf 4630618117) (lf 1117024659184680984) (lf 4630618117) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 8855473095452583051340) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 42336231399437) (lf 7969849220534656024624) (lf 42336231399437) (lf 42336231399437)) (lf 16711884985)) (node (node (lf 1695889) (lf 94564443177004) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 134702523793446) (lf 7449468967) (lf 7449468967)) (lf 5704933395) (lf 3244337)) (node (node (lf 117108525670533) (lf 1035926877456089140) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 7969669056758351577100) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14966964382) (lf 136352327852096)) (node (node (lf 6375596059) (lf 1026926274868363328) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 1071957876451164182) (lf 13624713411) (lf 13624713411)) (lf 58830449360938) (lf 774702705234247704))) (node (node (node (lf 319495) (lf 136349911416860) (lf 319495) (lf 319495)) (node (lf 1368201) (lf 8486529211176512684116) (lf 1368201) (lf 1368201)) (node (lf 1062963875027697804) (lf 1071964475802632260) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3227907)) (node (node (lf 5435957257) (lf 819754094268170292) (lf 5435957257) (lf 5435957257)) (node (lf 62125695672337) (lf 7969660047360073564168) (lf 62125695672337) (lf 62125695672337)) (lf 119311307415701) (lf 3178833)) (node (node (lf 819738705199775878) (lf 8412634131997808754742) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416622745) (lf 909828289194442764) (lf 12416622745) (lf 12416622745)) (lf 15369789603) (lf 112159514902604)) (node (node (lf 10537345169) (lf 1117024661869035584) (lf 10537345169) (lf 10537345169)) (node (lf 97926681115943859833552900) (lf 891813891624452122) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 110620845065368920025317422) (lf 819738701508034584)))) (node (node (node (node (lf 548875) (lf 918817892907712536) (lf 548875) (lf 548875)) (node (lf 12013887651) (lf 126450683084872) (lf 12013887651) (lf 12013887651)) (node (lf 126457193447558) (lf 828759099599880230) (lf 126457193447558) (lf 126457193447558)) (lf 16174948529)) (node (node (lf 1155211) (lf 1117024659453116444) (lf 1155211) (lf 1155211)) (node (lf 26941055131685) (lf 136354877718618) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972615) (lf 8191291226307494019142) (lf 14966972615) (lf 14966972615)) (lf 3195157)) (node (node (lf 10403111059) (lf 918833286070501428) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 999900281473581064) (lf 12282388643) (lf 12282388643)) (lf 53332287332425) (lf 85770967253020)) (node (node (lf 14563877013) (lf 1080963973644025910) (lf 14563877013) (lf 14563877013)) (node (lf 4362592287) (lf 999900282278887444) (lf 4362592287) (lf 4362592287)) (lf 16577847527) (lf 16644137050))) (node (node (node (lf 1597579) (lf 136349643128856) (lf 1597579) (lf 1597579)) (node (lf 12148121765) (lf 112156629221452) (lf 12148121765) (lf 12148121765)) (node (lf 99739700883462732043010058) (lf 891813892698193962) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2040053)) (node (node (lf 6346382602072256233604) (lf 8855301941074556616748) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062946280693907596) (lf 1117019166726733924) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 132505178595533) (lf 3162407)) (node (node (lf 86321931657363) (lf 98963160776756) (lf 86321931657363) (lf 86321931657363)) (node (lf 34638307581975) (lf 6493920523659648335884) (lf 34638307581975) (lf 34638307581975)) (lf 6510338139) (lf 1026919677798285323)) (node (node (lf 1946370068) (lf 8412634137495366893632) (lf 1946370068) (lf 1946370068)) (node (lf 141300197744817) (lf 7305658333195195957270) (lf 141300197744817) (lf 141300197744817)) (lf 1974503) (lf 131948912394251))) (node (node (node (lf 10000343173) (lf 1116987276057215004) (lf 10000343173) (lf 10000343173)) (node (lf 15503515811) (lf 1117024662674341964) (lf 15503515811) (lf 15503515811)) (node (lf 42336164282380) (lf 8781623053369664536624) (lf 42336164282380) (lf 42336164282380)) (lf 7449862207)) (node (node (lf 1302663) (lf 136350985306156) (lf 1302663) (lf 1302663)) (node (lf 12819243183) (lf 134704671424600) (lf 12819243183) (lf 12819243183)) (lf 14295916691) (lf 3195205)) (node (node (lf 7822122132367603810436) (lf 136351522308148) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416639157) (lf 7453178237092054122508) (lf 12416639157) (lf 12416639157)) (lf 6510329936) (lf 6040387595)) (node (node (lf 1302683) (lf 136352327483456) (lf 1302683) (lf 1302683)) (node (lf 14161600707) (lf 7969876227838769135638) (lf 14161600707) (lf 14161600707)) (lf 15906676941) (lf 810731500642664472))) (node (node (node (lf 1368199) (lf 85768350154780) (lf 1368199) (lf 1368199)) (node (lf 1515685) (lf 8855473099850629562452) (lf 1515685) (lf 1515685)) (node (lf 5436465227) (lf 999907981276201030) (lf 5436465227) (lf 5436465227)) (lf 3318163)) (node (node (lf 11879456909) (lf 8855256909476329340980) (lf 11879456909) (lf 11879456909)) (node (lf 11216124835161333678096) (lf 828744803935240200) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1098995421161226388) (lf 3318163)) (node (node (lf 13745439023113) (lf 954863182601158710) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711688377) (lf 7453340366678639755276) (lf 16711688377) (lf 16711688377)) (lf 1876069) (lf 1080976068271767563)) (node (node (lf 864778000343957648) (lf 1026932871938015304) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 125908377247941) (lf 828755800930730020) (lf 125908377247941) (lf 125908377247941)) (lf 1080995317645164718) (lf 864774696171208728)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855355973274968883224) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078338083) (lf 1035953265466703944) (lf 29140078338083) (lf 29140078338083)) (node (lf 48933166964805) (lf 891813892429758502) (lf 48933166964805) (lf 48933166964805)) (lf 811059)) (node (node (lf 1155085) (lf 8486313016404165951532) (lf 1155085) (lf 1155085)) (node (lf 26391299309604) (lf 1035953265466703968) (lf 26391299309604) (lf 26391299309604)) (node (lf 1712209) (lf 8781650087062056714310) (lf 1712209) (lf 1712209)) (lf 3162391)) (node (node (lf 7748434236364146507923) (lf 8855355988668131672116) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 7969876220142187741192) (lf 1482805) (lf 1482805)) (lf 16644776148) (lf 1080949679992307723)) (node (node (lf 14564139161) (lf 8855464076158700388406) (lf 14564139161) (lf 14564139161)) (node (lf 12953575599) (lf 8191237155624174780436) (lf 12953575599) (lf 12953575599)) (lf 15503777959) (lf 126452897726560))) (node (node (node (lf 7158066364012550996100) (lf 136349643178008) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369412773) (lf 136353132789836) (lf 15369412773) (lf 15369412773)) (node (lf 927853687049044106) (lf 8191291210914331230250) (lf 927853687049044106) (lf 927853687049044106)) (lf 16712130791)) (node (node (lf 7527046286980775231620) (lf 94565114118188) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288719403) (lf 136354877751398) (lf 3288719403) (lf 3288719403)) (lf 1080978823360118928) (lf 3309863)) (node (node (lf 117108525670547) (lf 1035926877187604532) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091735) (lf 7305577262904345001996) (lf 105015777091735) (lf 105015777091735)) (lf 6510338079) (lf 100064618414134)) (node (node (lf 10537361557) (lf 954868680159297600) (lf 10537361557) (lf 10537361557)) (node (lf 17248559281) (lf 7674638250666331865110) (lf 17248559281) (lf 17248559281)) (lf 2040037) (lf 136355549110384))) (node (node (node (lf 11074117765) (lf 819740900531290140) (lf 11074117765) (lf 11074117765)) (node (lf 127005875298467) (lf 116555346821204) (lf 127005875298467) (lf 127005875298467)) (node (lf 130305886871749) (lf 936853188446388286) (lf 130305886871749) (lf 130305886871749)) (lf 17249018097)) (node (node (lf 1695903) (lf 1080958476085887020) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 1103503968992739416) (lf 16040452267) (lf 16040452267)) (lf 48933972254741) (lf 3342661)) (node (node (lf 7822230220957885309060) (lf 100062001168438) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115288719513) (lf 828753600296828940) (lf 106115288719513) (lf 106115288719513)) (lf 6913040483) (lf 126452897726536)) (node (node (lf 10671579287) (lf 136352327532608) (lf 10671579287) (lf 10671579287)) (node (lf 8338874188302428700867) (lf 8191246163922941165590) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1957999) (lf 8412526029114077249560))) (node (node (node (lf 40133852274697) (lf 1026906483659112476) (lf 40133852274697) (lf 40133852274697)) (node (lf 1450121) (lf 1117024663211212884) (lf 1450121) (lf 1450121)) (node (lf 5302214727) (lf 999910180299456586) (lf 5302214727) (lf 5302214727)) (lf 3293449)) (node (node (lf 1450129) (lf 864790090944610356) (lf 1450129) (lf 1450129)) (node (lf 132504104607917) (lf 7969669054559328321544) (lf 132504104607917) (lf 132504104607917)) (lf 5973270551) (lf 3187075)) (node (node (lf 48380189523988) (lf 954863183674900534) (lf 48380189523988) (lf 48380189523988)) (node (lf 12819259563) (lf 8191246158425383026700) (lf 12819259563) (lf 12819259563)) (lf 6778552356) (lf 116554675683339)) (node (node (lf 105563720712336) (lf 116554675683400) (lf 105563720712336) (lf 105563720712336)) (node (lf 1026937276964839618) (lf 8191147092427720228900) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 7584202832) (lf 8855301930079440338968)))) (node (node (node (node (lf 1335429) (lf 954846691000483864) (lf 1335429) (lf 1335429)) (node (lf 10773132750418740527108) (lf 1080990361923141704) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933166964745) (lf 999900283486847014) (lf 48933166964745) (lf 48933166964745)) (lf 2007219)) (node (node (lf 81000833945388945089052676) (lf 819749696221659180) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 126450951569504) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843418185) (lf 8781650092559614853200) (lf 62127843418185) (lf 62127843418185)) (lf 3162395)) (node (node (lf 29139004497941) (lf 8412670159695316156468) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557064724) (lf 7969930263337716285448) (lf 3557064724) (lf 3557064724)) (lf 136354006204568) (lf 94565113888779)) (node (node (lf 85232590831888008332066826) (lf 1080963973644107830) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864796144030826654) (lf 7969930269934786052116) (lf 864796144030826654) (lf 864796144030826654)) (lf 135805726941383) (lf 16643784711))) (node (node (node (lf 2483101701) (lf 8855473066865280729112) (lf 2483101701) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 136353132838988) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 113263322349706) (lf 936849889374634032) (lf 113263322349706) (lf 113263322349706)) (lf 17249018103)) (node (node (lf 1187979) (lf 918828889097732140) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 134702523547656) (lf 3154468903) (lf 3154468903)) (lf 1728595) (lf 3244331)) (node (node (lf 99516071190661) (lf 8486529193584326639668) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015642742935) (lf 8191020978444014092300) (lf 105015642742935) (lf 105015642742935)) (lf 14966964382) (lf 1080963975187660854)) (node (node (lf 86321998758028) (lf 954868681233039424) (lf 86321998758028) (lf 86321998758028)) (node (lf 5033730115) (lf 891813891356016662) (lf 5033730115) (lf 5033730115)) (lf 61030076604459) (lf 1116978479695626264))) (node (node (node (lf 13221798021) (lf 864776896402423836) (lf 13221798021) (lf 13221798021)) (node (lf 12416589991) (lf 1035944469373648980) (lf 12416589991) (lf 12416589991)) (node (lf 130306155323533) (lf 909834889216999492) (lf 130306155323533) (lf 130306155323533)) (lf 3162371)) (node (node (lf 1140957193) (lf 136350985437228) (lf 1140957193) (lf 1140957193)) (node (lf 8781505959783715651750) (lf 828743704423596040) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 46734747664404) (lf 3342663)) (node (node (lf 84022336846697872777953286) (lf 136351656247350) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136901614297241) (lf 828759097855049740) (lf 136901614297241) (lf 136901614297241)) (lf 7181459523) (lf 16643588103)) (node (node (lf 14966579351) (lf 1117018064799170624) (lf 14966579351) (lf 14966579351)) (node (lf 55530505183301) (lf 7305649328194964455450) (lf 55530505183301) (lf 55530505183301)) (lf 62129856897071) (lf 1116991673835356184))) (node (node (node (lf 9740205143286557491204) (lf 136349911613468) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10994466657705893576714) (lf 131948912312410) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449731143) (lf 999917876880851032) (lf 7449731143) (lf 7449731143)) (lf 3244301)) (node (node (lf 1543675923) (lf 918833285130944564) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 828753600028393480) (lf 1466419) (lf 1466419)) (lf 48384015122454) (lf 83571943997464)) (node (node (lf 10268893321) (lf 1026920777310224438) (lf 10268893321) (lf 10268893321)) (node (lf 12752142506) (lf 7231799298206673846292) (lf 12752142506) (lf 12752142506)) (lf 15369543845) (lf 136353669611527)) (node (node (lf 2885984291) (lf 1080980466318344264) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276964839556) (lf 936849888569327652) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16175194349) (lf 83568924098584))))) (node (node (node (node (node (lf 548869) (lf 1080947480969412632) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 131948912263240) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 7674737337554715590692) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 132507057660081)) (node (node (lf 221195) (lf 1117019161894895644) (lf 221195) (lf 221195)) (node (lf 11745452195) (lf 136354743484506) (lf 11745452195) (lf 11745452195)) (node (lf 13893198023) (lf 7969930296323065118788) (lf 13893198023) (lf 13893198023)) (lf 3244303)) (node (node (lf 10403094675) (lf 98963160629300) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 909828288926007304) (lf 12148170915) (lf 12148170915)) (lf 6510288969) (lf 774704900767711243)) (node (node (lf 119309428007063) (lf 1026920777310273590) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564735) (lf 891813891221798932) (lf 1564735) (lf 1564735)) (lf 60480052543526) (lf 131948912263179))) (node (node (node (lf 1597575) (lf 1035911484024766488) (lf 1597575) (lf 1597575)) (node (lf 99517413499043) (lf 954875277229064268) (lf 99517413499043) (lf 99517413499043)) (node (lf 396360752573235268) (lf 828759099868315690) (lf 396360752573235268) (lf 396360752573235268)) (lf 1859763)) (node (node (lf 112710479093893) (lf 1116992774689177644) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739076749) (lf 136355548889184) (lf 130303739076749) (lf 130303739076749)) (lf 101553901283135817486237712) (lf 3195173)) (node (node (lf 46732801122309) (lf 98962489688116) (lf 46732801122309) (lf 46732801122309)) (node (lf 1098977826827436180) (lf 6051198665889813790732) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 51683154018330) (lf 918833289358835764)) (node (node (lf 711654513434574986) (lf 105560230395968) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691389105) (lf 7674584207470803320854) (lf 106115691389105) (lf 106115691389105)) (lf 16711999717) (lf 1080989262411497483))) (node (node (node (lf 2483200005) (lf 8412490002516081475612) (lf 2483200005) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 1117019165116121164) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388872717) (lf 7674737344151785357360) (lf 44535388872717) (lf 44535388872717)) (lf 9445854497302812229816)) (node (node (lf 1302667) (lf 1035922479141044268) (lf 1302667) (lf 1302667)) (node (lf 7449600047) (lf 134703329247300) (lf 7449600047) (lf 7449600047)) (lf 745555) (lf 3309873)) (node (node (lf 117110136348821) (lf 8855473082258443518004) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651826838) (lf 6272586616372495335436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 53332690018385) (lf 112159246352456)) (node (node (lf 4228112407) (lf 1035933474257322048) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 7305766419586253045782) (lf 14161584323) (lf 14161584323)) (lf 16175177957) (lf 8486276976612030644248))) (node (node (node (lf 581639) (lf 8412670146501176623132) (lf 581639) (lf 581639)) (node (lf 12416589989) (lf 8855464092651374805076) (lf 12416589989) (lf 12416589989)) (node (lf 1062962225558880396) (lf 909835988728627270) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3260675)) (node (node (lf 5436219409) (lf 819754094670823476) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446929) (lf 6051207670890045292552) (lf 62126769446929) (lf 62126769446929)) (lf 1098997070630109380) (lf 3211601)) (node (node (lf 819742003801809030) (lf 918834386655871030) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 16711622837) (lf 936849886958714892) (lf 16711622837) (lf 16711622837)) (lf 15504007363) (lf 112156629106699)) (node (node (lf 12953297049) (lf 954875276826345544) (lf 12953297049) (lf 12953297049)) (node (lf 117111747289283) (lf 936849887898239002) (lf 117111747289283) (lf 117111747289283)) (lf 131957436235982) (lf 8412535036313332006936)))) (node (node (node (node (lf 286739) (lf 918817893310365720) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 7114326088) (lf 15235113123) (lf 15235113123)) (node (lf 126457663250566) (lf 7305703377987562766374) (lf 126457663250566) (lf 126457663250566)) (lf 141303419117745)) (node (node (lf 1269899) (lf 6715425585324827770924) (lf 1269899) (lf 1269899)) (node (lf 26941055131661) (lf 131948912394330) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 8781587036667273412678) (lf 16040714439) (lf 16040714439)) (lf 3227925)) (node (node (lf 12013723795) (lf 918833286473154612) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 1071957875511640072) (lf 12282388627) (lf 12282388627)) (lf 53332287332377) (lf 918820090991050763)) (node (node (lf 119307280490633) (lf 136351656443958) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228309023) (lf 1071957876316946452) (lf 4228309023) (lf 4228309023)) (lf 16040911047) (lf 125351037239303))) (node (node (node (lf 1335443) (lf 1026904284635856920) (lf 1335443) (lf 1335443)) (node (lf 11611185285) (lf 1026932871938129996) (lf 11611185285) (lf 11611185285)) (node (lf 99740291179273090748661770) (lf 936849888971980842) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2007269)) (node (node (lf 7526974222789667537028) (lf 1116998272247398444) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062944631225090188) (lf 1080989262411546724) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 132505178579089) (lf 3211559)) (node (node (lf 99516071190675) (lf 1080962874132348980) (lf 99516071190675) (lf 99516071190675)) (node (lf 34088551858198) (lf 828743704692031500) (lf 34088551858198) (lf 34088551858198)) (lf 794719) (lf 98965107064884)) (node (node (lf 1946370060) (lf 918839884214009920) (lf 1946370060) (lf 1946370060)) (node (lf 17248559295) (lf 7674593214670058078230) (lf 17248559295) (lf 17248559295)) (lf 2040039) (lf 16643866635))) (node (node (node (lf 11074084997) (lf 8486313007608072929308) (lf 11074084997) (lf 11074084997)) (node (lf 12282355879) (lf 116554675732564) (lf 12282355879) (lf 12282355879)) (node (lf 43985633050636) (lf 8781650074967428808752) (lf 43985633050636) (lf 43985633050636)) (lf 901214)) (node (node (lf 1433735) (lf 1026915279752134700) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 1103490773510832196) (lf 16040468655) (lf 16040468655)) (lf 116562394103954) (lf 3227973)) (node (node (lf 7822230220957885309074) (lf 1117024661063729204) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107974297) (lf 8191048000041778364428) (lf 101717107974297) (lf 101717107974297)) (lf 53332622901328) (lf 9060483144)) (node (node (lf 1302679) (lf 1026926274868412480) (lf 1302679) (lf 1302679)) (node (lf 15235342531) (lf 7453376400973216923670) (lf 15235342531) (lf 15235342531)) (lf 15906676909) (lf 7527082313574408159256))) (node (node (node (lf 1630343) (lf 1026906483659063324) (lf 1630343) (lf 1630343)) (node (lf 1351817) (lf 1117019165652992084) (lf 1351817) (lf 1351817)) (node (lf 5436465223) (lf 1071965575314260038) (lf 5436465223) (lf 5436465223)) (lf 3178761)) (node (node (lf 14026940557) (lf 1116992775226048564) (lf 14026940557) (lf 14026940557)) (node (lf 132503030849709) (lf 7231799291609604079624) (lf 132503030849709) (lf 132503030849709)) (lf 1098997070629994644) (lf 3285391)) (node (node (lf 48929945346069) (lf 954863183003811894) (lf 48929945346069) (lf 48929945346069)) (node (lf 136902151184537) (lf 7453376395475658784780) (lf 136902151184537) (lf 136902151184537)) (lf 6778798148) (lf 116554273030155)) (node (node (lf 86871888822416) (lf 1035940071326974024) (lf 86871888822416) (lf 86871888822416)) (node (lf 117111747289221) (lf 7305676355290286866468) (lf 117111747289221) (lf 117111747289221)) (lf 131407076245678) (lf 864774697781821464)))) (node (node (node (node (lf 1106053) (lf 954846690329395224) (lf 1106053) (lf 1106053)) (node (lf 55528894275619) (lf 125351439925320) (lf 55528894275619) (lf 55528894275619)) (node (lf 40136939708425) (lf 909828290939273254) (lf 40136939708425) (lf 40136939708425)) (lf 679987)) (node (node (lf 42334217707533) (lf 8855247897879028072492) (lf 42334217707533) (lf 42334217707533)) (node (lf 26391299309580) (lf 125351439925344) (lf 26391299309580) (lf 26391299309580)) (node (lf 53331750412361) (lf 8191291228506517274698) (lf 53331750412361) (lf 53331750412361)) (lf 3227927)) (node (node (lf 1220629) (lf 1117004869854134324) (lf 1220629) (lf 1220629)) (node (lf 3557179428) (lf 7674737322161552801800) (lf 3557179428) (lf 3557179428)) (lf 14564360344) (lf 136349911056395)) (node (node (lf 7969822186296669536392) (lf 1117018064128081974) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953575583) (lf 7674737328758622568468) (lf 12953575583) (lf 12953575583)) (lf 131407143526599) (lf 126450683084811))) (node (node (node (lf 1089541) (lf 8486529178191163850776) (lf 1089541) (lf 1089541)) (node (lf 15369281669) (lf 1026932871938179148) (lf 15369281669) (lf 15369281669)) (node (lf 927853687049044106) (lf 8191327239711350259754) (lf 927853687049044106) (lf 927853687049044106)) (lf 16712130743)) (node (node (lf 385035) (lf 136350985158700) (lf 385035) (lf 385035)) (node (lf 3288719399) (lf 1117024664419172454) (lf 3288719399) (lf 3288719399)) (lf 1080978823360118928) (lf 3326247)) (node (node (lf 117110136283283) (lf 98963160825908) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107859607) (lf 7453151215494289850380) (lf 101717107859607) (lf 101717107859607)) (lf 778331) (lf 100064618610742)) (node (node (lf 10537361549) (lf 954868680561950784) (lf 10537361549) (lf 10537361549)) (node (lf 1153027620231119024) (lf 7969786155846221561878) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 2040049) (lf 702645111196188696))) (node (node (node (lf 13221601413) (lf 8486322014807327686684) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 1080980466318393428) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 972881985465417790) (lf 112713566560397) (lf 112713566560397)) (lf 17249018049)) (node (node (lf 1695919) (lf 136350985355308) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 5460866824533992112136) (lf 12819226791) (lf 12819226791)) (lf 48384216547396) (lf 3162439)) (node (node (lf 1237015) (lf 1026920777310076982) (lf 1237015) (lf 1237015)) (node (lf 136902151184567) (lf 7305658327697637818380) (lf 136902151184567) (lf 136902151184567)) (lf 7181475939) (lf 9060565064)) (node (node (lf 12819095707) (lf 8486529200181396406336) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 7969930271034297679894) (lf 1613893) (lf 1613893)) (lf 62129856929895) (lf 8486313005409049673752))) (node (node (node (lf 9739988966106397196292) (lf 1035913683048071196) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1515657) (lf 125351037239386) (lf 1515657) (lf 1515657)) (node (lf 6375989323) (lf 972891881070067792) (lf 6375989323) (lf 6375989323)) (lf 3326217)) (node (node (lf 1712273) (lf 864790091615698996) (lf 1712273) (lf 1712273)) (node (lf 132503030833297) (lf 8191029983444245594120) (lf 132503030833297) (lf 132503030833297)) (lf 6375923735) (lf 3219847)) (node (node (lf 10268893333) (lf 8855392018564662329398) (lf 10268893333) (lf 10268893333)) (node (lf 12819259547) (lf 8191264172823892541452) (lf 12819259547) (lf 12819259547)) (lf 15369789637) (lf 1026937272333533268)) (node (node (lf 105563586494608) (lf 1026937269984591944) (lf 105563586494608) (lf 105563586494608)) (node (lf 954875284410613892) (lf 855785095276511268) (lf 954875284410613892) (lf 954875284410613892)) (lf 7584202800) (lf 1116998270905221144)))) (node (node (node (node (lf 1597573) (lf 8855392002071987912728) (lf 1597573) (lf 1597573)) (node (lf 10773348923200854310916) (lf 136354877718600) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933703852101) (lf 1071957877524906022) (lf 48933703852101) (lf 48933703852101)) (lf 2023651)) (node (node (lf 81000834017446539126980612) (lf 819749696624312364) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577771) (lf 1080990361923141728) (lf 130304007577771) (lf 130304007577771)) (node (lf 62128917192781) (lf 8781650096957661364312) (lf 62128917192781) (lf 62128917192781)) (lf 3195163)) (node (node (lf 46731190542357) (lf 8486457135990288580660) (lf 46731190542357) (lf 46731190542357)) (node (lf 99517816152213) (lf 8191291192222633558024) (lf 99517816152213) (lf 99517816152213)) (lf 52232909840411) (lf 98965106786356)) (node (node (lf 10404368998033136959498) (lf 136351656525878) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1581121) (lf 8781650059574266019860) (lf 1581121) (lf 1581121)) (lf 135805726941351) (lf 16644104288))) (node (node (node (lf 4630585349) (lf 1117019161626460184) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 8486529206778466173004) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 972878686393663536) (lf 1679437) (lf 1679437)) (lf 16712130777)) (node (node (lf 1187975) (lf 954857685043019820) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 1103463281961631756) (lf 4228243499) (lf 4228243499)) (lf 696403) (lf 3309867)) (node (node (lf 117108257235077) (lf 1026919678201331764) (lf 117108257235077) (lf 117108257235077)) (node (lf 7010591510958326464662) (lf 8781316788803793485836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1826974) (lf 1080963973643681803)) (node (node (lf 1302559) (lf 8855392024062220468288) (lf 1302559) (lf 1302559)) (node (lf 5570601027) (lf 936849887629803542) (lf 5570601027) (lf 5570601027)) (lf 60480320979018) (lf 7527046284777389129752))) (node (node (node (lf 1105927) (lf 864776896805077020) (lf 1105927) (lf 1105927)) (node (lf 1450151) (lf 116555346870356) (lf 1450151) (lf 1450151)) (node (lf 130305886822541) (lf 936856486981271620) (lf 130305886822541) (lf 130305886822541)) (lf 3187075)) (node (node (lf 3288473613) (lf 1117024660526858284) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 7231790284410349322248) (lf 1450033) (lf 1450033)) (lf 48384216432660) (lf 3162443)) (node (node (lf 100615582834835) (lf 7822338321638029361206) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953526453) (lf 7305703363693911605260) (lf 12953526453) (lf 12953526453)) (lf 7181459491) (lf 16644104264)) (node (node (lf 14966841503) (lf 1117019164310814784) (lf 14966841503) (lf 14966841503)) (node (lf 55531042054213) (lf 828753601236353050) (lf 55531042054213) (lf 55531042054213)) (lf 7584211023) (lf 819738699897421848))) (node (node (node (lf 9740205143287027277830) (lf 8486529180390187106332) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 90068884478223274941366282) (lf 16643784794) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 1071975470918910040) (lf 14027448523) (lf 14027448523)) (lf 3293453)) (node (node (lf 1812111379) (lf 98962086887476) (lf 1812111379) (lf 1812111379)) (node (lf 3691421747) (lf 7305658325498614562824) (lf 3691421747) (lf 3691421747)) (lf 1777753) (lf 83568923705355)) (node (node (lf 12416393367) (lf 1035927976699183158) (lf 12416393367) (lf 12416393367)) (node (lf 12752142490) (lf 828752501322055700) (lf 12752142490) (lf 12752142490)) (lf 9003074083391570215076) (lf 6443188235)) (node (node (lf 2886000675) (lf 136353669611592) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 972878685588357156) (lf 1630279) (lf 1630279)) (lf 17248952559) (lf 83569326751768))))))
set_option maxRecDepth 524288 in
private def p24000 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21c0cd424580ca091204fc085013d09fe044827e833f021c0cf440780ce101a04dc085013510be045842e84930194124415d80c60572216c08b085910c60458430813b021404e428181120a02332c6f30cc91aa637986a88d1f1bcc34746eb8dea359a32ec6f50cb91b7e37a86de8d971b2c37546d58d961b52366c6ed0de11aae37686aa8cc31bdc33046a78dee1b32335c6f70d4d005633580148ccf199c00a46658cca0052330c6610029197632e80149a3f019468f46e38206018c3714cf9812233e2658c06f196102d604680b48163023405843258c660c92193c633064d10de04984368877024c21d425780da095a144c091051113a631884e882c301ac0b0416980d605a2057c08d015d02b604680ac81670234059416380d6058a2bfc62f0afd13be31884ee89d718c427544e78c62139a276c63109d90c8e3198322865318cc19443218c660c82323c62d0c8d044e0478112834f023c0d3440d80de1032207c06f081d334e3198cd29b4301446604ca580da32926cfc56307a91ace03581770d653676082816580d605926cdc65b0c953666299864e9a87038c6a14d97839e059e03581669b2b01ac0e7817d02c11b0e2e882aa8d771b0c35d4d938ba21182205c0230062102a6c8c6010971363e0e981ee882301bc2084d8d8c8a146a6c5ccdd0a851a7637a869c9aa3021406f82930086026a35ac0151aa21ad2659c051196514862908618848f0194123468981e2020e034808281771a2405d4d89898e32ba6c3c4bf0c31361624180d88ddf34cc04f46918dde1a426c1c5f3094d3606334866e99c701846714d7f86b20d026bec55b0b811a1605d86e10d0934d669a80ba9a3f0af468f46e18dee1b826bdc0910592036221cc09308711a0e03080bb0d061bd4337807b000a34826bcc0f503dd10f6049843c9aef10842524003865a000a6bac039013d35ce33986bc99c70bb46718d1e9adf11b403083c11add35c60308d6f8836101a372c6e5094d35b607580d89ad702ec34186f50cde01ea6b4c6730dd1359e34180ba9acb183425c4d219a42091a6a9cd530d6935860308d609ac719cc362407f80c201fa6b0c03d00ed34c60308d1a8007018400186ed0d6a091400780051a61000e03086750d36000a69acd350491067600a80bb033a19821c8c1c3010e0e42367c6f30d9d1b7610082ac8d931b2c36e43918722066c36486ed0d4934ce69980ba9abf1a1405d46638176198c0cd4d5d80c2037404d80791ab719cc33e4d59898e355e295852484fb022413e4d558dd61b2c34046bf8d7e354e376867e9aa31bb43354d4f83160eda345c68b0175353613682b09a9714bc3294d1981d63462346c68d0dee19c26a4c4c10c31351e248854090ff03a443f46b98dea1ae2358c6f30d6119ce37986729a8701946a14d4581ee07d266dc04d19b5350e01d80768cf71bdc33d46c18d820baa6a0c6f70d7534d669a86b09a7f03bc24084b89a73019469c4d3d81760274699c6830dea19e2693c0df05260baa43fc08d009602b2424c849109e086443f48838bb2220a356c04b009a06f2336c47f1a4d197e35686b50cbe19b433786db1a651a1e34380ba9a6734cc03d46d98de61b6269dc6b50dda1b6a69cc1ff048d349e0468d26800701dc001815c9a6f026c174867b0d871bdc3614cd999b202ea34bc6f30d2d34d6379868699b31a2466c815c8d8f19b43634d33800e101a68cc08d0376346234ac6f50d29346e03b80bb1a3619ba351c6ef0d4534b669686ac8dc707040ae46d78dea1ab234fc4890a8919a637a86d68cc71a7c0cec6f70d0900260ce869f0d46198c33486850dc602ec004842c8d6704140b046998d321bbc3594d3182ba01dc697c6951a5b1bd43374d2b8dee1a32694c3870ca1349e2298438999f024c6674d258cda1ad2691c5570b7d348635a80bb0cda1a2a68fc1ff0489347617486c181761b0468dc6f50d05346602980ac9a2f08d4673420b8412082c3154d1589421522686c6331a19344e07b81f29a2312fc26c4d0f880613e2686c3030645342e284854a9a13035c2a14d078c6e18b432b83570c8d341609c83698c5a0c141b48322828318c418281410645323e2ed8403191d340e2838403192534060ad832e99ff0dfc1c08311051117f62fe864a99fb00bc018856a99f714240ad84fa99f30b4414444bb8b9a0fb423044b18962031425d4cf78a0633d625f84d699e7080c100838299e30dfc677c38319db024410082d3051133ae2468cc699d3024c24383cb0879339e319835f06413396082814a99c71ab437a86c08a7b0304062853c99c3123466fc1dd0a79337606280d503dd1026037840899b701a4078818901053366377869899af102c66ac58b0b2618aa669c3050641334606580d10069081610182050c55333e244843c999b1914665c1950a39332624880d8998f074c29e4cc588da12a2661c52d0a9933060788cbf80d2064c04141f7817e03340f941f183ee03040f84cbd890612e265dc0d303e532e624184b90182150221ac093078a10d229fc06f0786102a29dc53f01aa14ea65bc1d3196b120c2a04cb380d203cc041443588a211fc21a4cb189021022657c42b0a4532b621585c2995717443254ca9885614a2089c113034d329e26584cd0069329610382d104ad328e29584c70a45328624e84a11479) (q (ReplayFast.packedGroup 6 0x10943a44bdb81a2033c31a85b70bda2bdc5ed84250eb6176c3aa43038c6e0d441814aff80de01b40348419084a2bfa783c5010a061d3a64acc9506e23c1c0668f19817e07d278bcf170a12142c3a74f178e02141c37e4f158d4e0f8a783c36d19292bde037806b00d22c8457b84f5163532567888f0697b701bc0358c9f192a13d45ed4f138bb6193a788c0d1019a150a787c0d1019a01ac7858f0d02e2150c5e14f0d81a203342a18c7c9e17034406680690a862c32784c16d177d3c1e31680d1017e31e425c8e370c07034405f86029e0b02fc0688f038c1212e2780c36d03e92e365868bc302da2e3277fc3890ca53bf600b80250b9a174411e468d82521a3403b430380da01ac18183449df716d41fd4d0f897e343a77cc0d1017e364277bc2b71a41197e32f82469deb189431482109de70c2c1bf4ef183f63bbe16282469ddb12946d5cdab0dd13bae02580e9010513ae00f8027005a00cc65384ea9dd3123c2084ee781aa03140c081f49dcb0f1421b4ee381ea0eac0f9419f8a3e067a770c06303921a2a76fc0eb036e02b276ec3d30c5505de0bb81629db704440b44ed982c60d2276bc63706b6191a76ac61506353b4e1ef8ed18aae15ba1a7c34f1a193b3e1ee856e9d9b074472e4ecb9d8e184c2df44d38c26134c2b94ec98aaa15ba763c52d0a453b162e880ab05593b0e1c483a2816b015c05a4ec1876e3afe16f85f69d7b3194587841718dd3aee57e8c13082e305275ccc0b182e16f460f4eb78cae144c3234d2d9a5a01ea75ac11f1d393ace2ad86189d630a4c5ac4eaf893a17d2756c4a10be9180e30184b89d5714042a54ea987c215ba753c08d01220bd47494ea185fe3a82752c2ff06313a8e046808f03793a8608e83189d13143c7444e9f822e06f274ec4bf0a0a136274dc12506313a660de8e97822e0c622c4c5890c553a5624a85f49d27172c1564e918aae15c2747c4c10a5a32ba746c6330c953a2e25c84649d13130426c4e8780ae02c2742c5e10ca1083e106820f0c5512de2a180c1096d3a0e03281fb0cb93a0604584770dd539fe16181cb0d0d39f60fd821c81db03b414e80b09cf703d40e880d89cf303d473bc1d301b139d6630842118ed39ce27285169ce3123c2074e6f809e020a736c4c10a4939ae2ab85729cd30b8c1d04e6782da05cc5db4e6581ee03ac59c4e638072110c04e4e618a3e10b272fc1c10206066a6bbcd770cf937866ad809a9a27037401c8d13096606a46f04db1809236c272ec09105a6036272dc1fd052209f272cc5671caf18e43154e55818a030c2f546bb856a0ba435d827c9ca715fc2e685cf016939460ea810d02d10f2e24383ca9c9f17041c38e4d84f60df2725c39306160df2724c4bf0a021362723c5550ae139161b383229c8708b419041558cae192a0a7c1550036053a3cbc5d90ca11e163c280870116388c3cb4e41810e022c7114e3f85a60e7271ec6571c770dbc32343cb8796104271cc3df19ed38de32a864a9c6b021404483fd84320a621fac3f5003e0ff2719c453096138c6313857e9c5f14b42a54e2d860a0e0a14bc08501120a5a715c305064d385e0558e169c530fb42764325846a0c92713c3ed0afd38962ec85c29c4714b42934e218d4e1b9a70fc6590c9538760a284ec9c3715942b180349c3312542a44e1788d212542a84e15828e0c9a709c13b09d10a5e17182969c2304940d84e0f8c62192a706c2010511381604580851c09382e1af8cd29c13022c0448e009c0f0bc41db4e05893e112a701c087010a06ba700c5570b8937fe26085289bfb022c23c86ea9adb02346b64dfb80ae02ba6c0c4071b0201ea6c2c1d301ee36126fcc04b015d36560868d949bef17442334df5838e0cb40ae427f81c60af40ff827e9be703840228447013d37c60e783ab03e90a8e15181bb03e137460e881f48b3b076c0b145978b2e167431542a58ad618aa151c3b11a3206ec02982a5054637443188dec9bdf07440f643cf879e0f34315466381120afc3314d2d9a5a091a34cc32d01fa347c34c815c9bdb0ed43254deb83f6358469682449bd30c0c1904de78072108422380791bcb356c04e4de382fe07b26f0c43f0139181e30786070c95377e2aa85729bbb037401c80769bb70b043434dd98b92192a6ebc1c3033537561ce830b0705374e1cb80d89993077c6644dd1829a055408483209b9f058c6e6c0310811372e69783fa9b9312446d74dc7891a1042664c2db19913716246840e9b870f0c6e0c48d081136fe2408db49b7b111c04e4dbb82fe059a6dcc60901d612e2304c6090c06192a6dbc2a70c9536d61e184089b6700cc1fc46e58dd61b926d8c4d5025136be16d85ec8d7f1afc04d427f851e00e413f4dad840a08f26d5c67300f536a6075816b0096020a6d3c3bb080d36961c383a29b4715f41fd4d778ce601da6b9c3c307f509fe13f8d7300ed34be1e483c70c551b8e03b8d2f0dc535d617f83169ae30adc69ac0df00860a4c69a4d6781ee12ca6aec49d089134ee0828162868f13041ed84d6867f0cfc31183469a6f092469d84068013022c0044d35810a34da377c0850ddd34860328d2099c7019469a4cd780de335a37bc2b719c5197e033865e8deb03946bb46f3810a3572378c46f1ae11bb60428d7480f7018403d407780c201da03ec06100f901e603080788337) (ReplayFast.packedGroup 6 0x1bc0358ba5180a03f46fa4303892e01bc0c88acf172e19140ca877706053256136832698470b8c1d2430380de01ac1818bd0959f01bc5678f048f57034405f86030f5612e2567c631199a2b3a5cbcb97084a108c6414b97990a10846454b9189a204a25bec06f056e0b0c15e8c4306f230a2579c0bf002e0a840564aef811207fc3304ae38ba202b2570c62509d9125e034806f160a125c0358af115a2065458c4ad189e61c362838c94892f01a403780cd017e3c5c58c8f010a350646568871f01a202fc24b84b9032201a455e8608892f0644570806f00d2125c5828b0308262c2224bcae103221c3424b8ad095bf01ac0348aef08262bca386c06915be2b8a0c8c70d15a21c7c0c8806f15923c12386c70d08420644568806f18d2125c5cb4ac78526027a386cad115c206440378c5b1722125e322870c832306440b5841b082e2b845688d8d00de1e545638f048323105c24b8ae115a213dc0358bbb16fa19140c8870495c32b84568871f8c8a1c7a604c1fb04892f262ed8584973b176c5ccc3890ca12b865708ae598423c12570cad100de01a457084e515ba2e1c20d8b8895c32b445728ae117112b96572806915a2106c5708adc95cb2b440378b8715c306345e486410a392b4e20b8c6095a3125c03580691df62b445708ad315ca2e742788ae580de01a40358ae516312b4e611806f00d62b4c5cc842509e62f425ccc06f15fe31241368c09180d2b4e035841d083613dc5eb4ad197323c1c06880bf00de12e47858ad115a61822568cf0b01a202fc25c841715a21822785cf170a0e0dc43cf4f079732125c037806b1e0e10742798bbc9e0f01bc0358c6b09ee2f025ccc49700de01ac0348b9916322e7627b8af49733125c037806b00d213c4572c4f315e12b860378ae115ca2e642128b9695cb107420d8b9c95c301bc0348ae515c13bee1398c2301a202fc6b24c2380de308c6d1cda3083a3b8e20d8c769b4731ac6c0c42518d12b3e5698423159d343e0ff8d2097d7086418e4ad198422b423d8c2bd1a711dee3bd84b48e8b1ec4171874496af038c037806d17d62d5c01e82931aee1bb2611c06f00d22c1458584191611308601380170c6218bc1fd4bc989ca2f242728f1a9813033405f806f031607bc0fa81a903760e7c6b88b7295ff01bc0368c2315fe3082603cc09084a301a24bc497192b09043cf4ae595ca10645714bc98046005c746815080070b0c0014af79c3e07d23d5ce1f0e91125e24b87a38a0e15223a4c0cd017e1d223cacc690f23105c62f4703804e005c6d14497848201bc03487350e062c142128f1d18d6125c5c384e50a29125e381806f0e6a01a4582842518d63c740358bbd00da305424b849b0946128412080cd02da00ec07e87910cde19c433a86950cf634ac3638df518a61e545b187a31dc606a409484d10a291e8e035806f177a01b460a80bf00be005c61d82b705d60a2c05880ad08ae319c04586eb038206dc5f2479580d201bc582803b019a027437681a903562f941bc8ee3185a0a3c61d479180d201bc582803b00d62ef40b680768eb735dc04e47038eb61c0c0ca84251e0d1c0e381875b084a1cd4120806f00d6146c5e98b990eef05b4382470381a203343ad84250eee0644381477b8b660fe23bbc75b084a090406880cd0a361c0e2a187028ee715e4325475b8e6a01a40378f1116351d562e880ab08d11d460fd8ef68e6b106c20c824101a2033403485430e691d260ca81f48e6b2c84586871f832a146a386c1910a351c0626084d6880b08642ba4241819a02fc64a8af70482191420287010a2607d2380c06f00d2009c00b8701160a3bec78e470180d2009c00b841b08263c3a37ecf1d1609197600980051b0109061b6871b15ee325412085130df909062da824089b70e1c6a542418b5e2bdc27f82410ea21e8c6878776848319743ad8241022e197426d85b70ef5136e57b84ff09b5197664a8af70482045c27f865d0e9e1dcc3c884db87be12fc26d465d822e128472487488483090457b84ff192a009c00b840515be0fec2d385b10e02128432e877a8e0301bc3ca8403170d197668787aa880b2bdc27f854b0e9d0c0e2108bc8848316bc785803b0e023c7c03581e7192a039438d806f00be3c446368bc3083603f437d874900f21c343aa866f080a049432e871f04820c0c39a4f1f81a20334036854318391c0638d8c950dfb16dc38086fc9e1f3bec5814adf80de2b7c20d842117212b7e037806915c2104c56f471b80d62bdc322806d0e360cfc39bc3870ca51c6e57b8645192a3c3c39b871b08361084037806b177a316c0b684e5170d1c6e57b8f0f0c8a195c64a862d0e9e1cd40ad85b50ea2192c78f871b0e8e127c3adc5b70eb51c6e38f806b1dfa17445d182190e353c7e78f81470e753c7e0b5873d819a02fc0f7473b860a0c8a39bc7371e3e1cd239bcaf70c8a325403780690e6e128478f873d0b561cec2018b049e3f056c57b864500d601a457647378e6e01ac034815b15d93c7620d842118b53c6e01380170af20fea787caf71e1b05ac28b4bdb8b9e192a57bcaf7192a2f6c783cf110e0701bc0348b2108363242380c70109421c0a5edcbdb019a02fc37e8f011e1d2f6e57b83711e19090e6b0866f04861baa57bcc951e2e01ac03483711e22065c7838bdb0c8e195c0fb813b15ee))) (q (ReplayFast.packedGroup 6 0x1a5671a86a50ba21a52382c30b06811c0e0908e9c8d4b382438e46959c121daa225c6950116021439086a508961cca37cc5a90f091aae04580850897127422546a989ce188432346958e4a173434a46a58b8e1a563988e090e591a3631483448cbf0c141bf465d8cba197a305c3e11cd518165588a871482180e29b8d888bd3176c2ec8a1a8bcf0e0c14d8cf0860700e4181454f83f60b0c12244b581d237e224cc0e108e61bba24bc62b1a5e15a401a44558cb218421d8c3bd088210b21d4c58f1dd1081e1038cf8860703746f0807683db076c1ce41918bce035c2f440cd88de0eec20f8447008a0384282850907c63884252409b8a0a1424531407580a2020a034c2ff0c31017e2c18eee802f034405f806d00d6064403a805f03da005c034841d0076105c20d8bb1179a2f5c04d8273168a2edc06e84b31df210fc5ec858304da2ea45638d531de101a6035806915ea13c4386401780d601a40f6805f00ea033405f806d004e005c1d48abb15d206543d583030e9207bc22a839f076206a4575826d15ce192c6b88579159e2b621d4c0d1017e009c00b8417092e0ea4259845507f20c0c3b943a9882e125c06880bf1e06105c24c849708aa117c1d44499882e125c06880bf1e06106c03580cd017e01b45d78b43032a09b43a481ef04e62e9c1cf81a91ae22ed224bc06b18422b0a22ac06b15be105c20d8bca83ef06dc05741ed83ee07b46c6805e8753192c181c3b30e9107de0f6819500bd07b603a84f700ea07dc0f6841d0836153a0fbc79f09ee09020f6cad100d2033406881ed0a862c820f6c4f700e9017e0c8806900be07b40fb816d02de2c2a0fbc1ed00ea01ac0348aed083a2f020f6c19100be05ac034807500d607dc5768ac1083607b478441f780be05ac03a80cd017e13dc0fa871b0a3507b606880cd017e180c57b84b880bf01d4035806900be2bb427b805f00d201d40f68735161107b6034805f157a3c1202fc05f01c6037403a841b082e07b461e8c3901362d720f6c0d1017e359403a841b159607b4302860b0c9507b6037807508361e5402f80dd16ce06440358bbf01fa01b460c8acb0076033c05f826917fa07ec0f6845f1bda0bec05581f683db02fc013801707f202c424c856d05161a4c355821e80bf064401d80770cde1a54338807508360644036806b03da0c0c5df8c1901fa37d462a805f032201d420d806b177e03f46108d2b0cf600ec013801708aa0fdc1fc84d10af20ea40944455887e115422b8b67013a0ea60d481f706e70ebc325405f832201d420d806b177e03f40368c190ce234ac337803b00be009c00b8c7101160f047418aef17fa30bc381857d09a20fe4094812b03520c545798efd08c90c0e57281ed80ea105c0368c130836317c33a86c70cde1b5c06880cf017e01bc034802509723be42f8860d1d7a30e42c182bb05d634e41458289185501d606880bf00de125c03a8ac903da3c747818c6883db125c03a806f032200ec0358bbd02da0c0c63480e501fa01b460a805f1e2231b40e4847106e607b461d82b71a8619bc3758089010e30b41bc8be483db01d424b819100d601bc5de816d01fa00ec0f6830318d203947888c6d039211c41b980cd017e0eac0f981a90752134434643a9804e005c1fd85b50a290dce035806f177a01b460a805f067e314c161832d0df23362181c06f01a2033405f809b09723be45b185f10c1a31bc06e807718760aec33886750cf61b1c176839f1a2507b624b806f00ea2b247828da280eb125c0c880d1017e01bc0358027002e09cc181807503da399c6248425188e1dec037809b16be037401d843f06e619c403b437381ba01bc0358bb300da303c01d867b013a027c13681ab17e62f841488b7d185237ac1bc832d188507b603a83031842064424b803b00de009c00b80e306e605b407e83a901362bfc15b8d430cde19c433a86d71a5619ac363826d180e07ec12385810932117c0f683fb0ada087c32583b30c8616cc3a241ed8932033405f801709a20fb409481a9015a0a2c17482eb073e17c40f683710b71126605f8027002e02bc1fb81a917210ea61b9816d01c600ec03783a915fe350c33786710d2a19ec335826d180e12645b8842516e512660fd8027002e1264149843f043e15b41fc43a981a202fc01380170ef6114421f816d01c6308401d80770cde19c434a867b04da2d5c15b84990752182465c449980de027404f81ab158e0a3c3bb8bdd06f22fba1d4c06f00be2dd45b781c91d010dce071803b00de01ac5e9842502e62f4403b86710cea19ec363809b16820dcc21f809f052609b45d2437380d601bc0368bad056e034405f8027002e12d41fc85f10afa0bac1498ba4813730840688db880eb0c0c6108191092e09cc037806b032a1eac322826d0e0a05b403a8bd117662e941d48bc701362d0439e8499036e03fc5d0409b80d601bc036816d175a065401d80bf00be0214149809b035204746c78e7d17aa1aa42388e7e81370a4c0fd82b71a6a026c1cf867d0d521ac473e8245062a0cac1b9449980d601bc0368bad056e30843d58bd1032a02fc02f80170e7a06dc5cb8ba10d4a1a8c04381c30d8e02ec24c846d05d62f3c145845701612e5e035806f035206dc6eb8ba087530ea43a44acf88be0fe204dc29301351c1632281950e0905760e4815c8eef) (q (ReplayFast.packedGroup 6 0x37b415882130aea2a0c6518a9695670fbc70e4a1b86a60cfa3afc0170ebd1dee5488ca31549134e018801f02a104b65e6893a814b02945a284d304f610a450d877b025a389437c85a9156d1dee269877b015609ec2148ae50b8a185434a81991d31286e26980ab04f6286c0aa842915652b9e30b852895a312542fd44d389a62b44539815502592b462698ba9050a02ac4de8ae6825b18bc3258285050602ac4de8093025a1d5423f843d0062007c1e883d317de0dec5684ba982aa2fcc54849bd804e2ea2269c42909a630145398155137a297c2968eff1c4625d40cc87371de530162608429158d2fce260842902aa3012269ca5515062a440aa89c914f6140426983d71c2d134e05584df09ae134c10982b105be0e925a2c0a5050a09ec5a28c0f17e5308613d8e00981f10a437c8e01174e16b45564c079c022a1a5f9cba717e629cc2608ba7085230167638aa497e72e9c5484b95929e2e5449d4ae7825a1d5423f843d07a62b9a5f7c1bd02a203dc0f0c1e101b124861eb8ed0923b07441bf477b850a09ec214891d168a1dec2148920968b18bc0558e1f168a0fa40968ba981a210f25a2c62f01562d125d0c3d3087904b604983e907e210f401a80c501aa06940de812d03e9247613d8429123a2ea4214827b174224b4700892895cb38047128a849117130456346958d2a17123bdc5a915c90a76019843c814b029414e827b08521dec53a8e2514e51dee3bd80a5053a222a5f0c2fd15bd222e13d842917c238944454be195262234260812509b2140c512477b885209ec052829d0ef52f760ea810d034d2f5e1c488ea8aa704942e285530c26185418d84dd04260f5c2bf4bd1954a2e7e5e68a90972b1d644984acb9946295214ec29d018a03545658b9495bf06641bf4acb8cae07ca563c5370a452af65e68a8e94370bc45634921926e24845e6892c91131554034487997ae29c214ec0a5172a0a74433c0f709710a7621e8031003e054c1e283d307a21e94674842908d20a8414e8e530c5a09ec320863d0c560dd443385af15be2b2c7008a1a90cf16bc433887911122af4280852f17a2326c2f98c9e972b18b43254adf95d6380456f8e25150a2aac440852d0bc204945cf4889955e28845388a8f11122e525ecc62d0c560dfc31b839c97af176c5354889911204945384a1d8bb2178450e487990f2219a5eac5d90bc22a7a5e9c5d90bc229b25e8cc4b189a19346224867929625144968937120e176c29684a11939029643380a49797135c27c84130a912f1e4c58bb78a6e3bfa50dc933143624f2433c433095a03441798866974b24b45d0cbcd126d2b2e700890290cf2e9c142809308522b2c23480a9006a16cc4334b41942629fc55085030a6e178464f48678626025413d886706fe0e1c5a0486784f606645d08867174a29ca565c45715960ac402e83fa814b0bcc21e83c507a602943178bb58afe0a845a2c60908d102965d780a5054210f41e2802708d212bc766837f0c3a1822052c43d0b6e2ebc0138b9304f610a41588095014a3b347798bb5168a380454d8e011796328c5284b4593c62d145528bc7176d2ed65d48bb4979f14b477f4bcd89823b1a5a2c97507122d125e5ce01178e328c4374bc7824a06ca5dbcca310e12ed64968ca3126d2ece29686529763039c3724baf887a00c45be4bad9cea2c2a5cac52d07be2e525d4ce011252328c4994ba78c5a38da433ce0110ce38446ff886e974b38446ff887090f321e452f4ba1974224747008929172e24ca5d0c921125a24dc5cbc4c11aad2e4e141809305ea2dd421e802700620f145be8b931c3e11a430e84af1ba60dfa5c9c2f516ea024c05280d91c3e0e5c5c8c61d06fd2df60e681a696eb12b4245845482ab18b40aa4b7381a607d25b8c2010afd2dbe17882b09117222c0928e4915492d7e2f48a20956738047128ab296af01742344b45874626f25a1c1251d492d065a08e011a962a6a5a0cd4b15492bfe446812514e92bde2ed865095eb0bd422a4af3802e1d3a577c21306392bae7008e25153121d670085c514b621d430a8e9a90f321e454b8a0f024a0f7c2818b9295d3049418e4ae7846215fa572ce250df2251a564cac909b12b7e7008e2514cd2b662868a2295a318f43154acb8afa0ac2564c6130b892b1e11882b0958712842a84abd93f62af45354ac1907a210450d8806957b12846474abb839a036250dc5e11a05219e0d78866923b247470089208f5713643d3c61706311e9616a85ea8f2b1434485477b929e38944a6477781ca3bb2331c1c30cc51dce1ee8ec8896f120c25b4699838e1a6237bc0e30ded1db607a8df08ed3010c56347598bb23b2a0cfc1c5033d1d260708dbc8e8b0b3473d473d81c2379a379c0390de50ec623683b08e6b076434f4177839e05da399c36f1d6d1bb606e86ec8e630c141be434f82720d3a392c5ad08211c761e284ec8d57160c32e46958c2614a2225c6ab0896021404486950f5a1c742e383fd0f491a5622586ab0e4a1a52396c49105aa0362392c08b011216b43c286f98ab6171234ac6950e4a10fc2e9808b011217142ad86f88e4b173c2e58e090f4d1c763d685cb0e391aae22586a50d2a1aac3ac472187c2113238dc11706391a5604580890d2a171c2e6870d8ed638943b646958d2a1da42e487a70f4a1a9604580891c49) (ReplayFast.packedGroup 6 0x2ab21d0c6390ad218aa1c2c0a50b9210a46db8e1115ca0e1450184ed022e0e846f58d530a5a388c0cc8a390ca538462148dd70b5a366a6f5cea5130936de21485b3150e328c54d4d65840e0df212ac6250c4209521d0c30b0742041c1c14b938b9226f4049830b172632240d28ab3194e11a605383ef08d12ace0498ab3006a0f1423481b909d932261c1837f188b0b4c1444b938b9211fc21a8bd9087a0f44276813b172530ae3188bd18b92387a5d4c49b0a912e9630b8ec695d72bac445c28511150e1631484cd070a31141c14b758c2e24fa57acaf50701095612a85a295d72bac5a24b71989a2bd613d85c49593066451cc38707010e1631484cb099a2ea41c24a2f8c2632ba501c5c908ae30aa49fc31b127e15ca4a2c3dd1da1250e08b8ea4927f0f5c08b84ec9223084c74848c789fe333245dc64d074522ce6c68aa0912b18e424b455380ba016427640a58b6e029453985b70aa51e56316830b0c6e18aa37cc6f905111c062e58af48aa716cc2a980a50852348c2f085ad14dd15d61ce837c8aa70294534445587c21c02052c0a50b9617242e384290aa616ac22a88bb0b8615d41f084050c2115d651c8bcd1461115605285c9087610e424585530b56172c2e383c508fe10a42ba84550f2a36dc44a8d8d179a234244ac8c70ee622ca3cacdd70f2915d66c689111129154e05285c90b8e172c214855315222e945e688d3147215d454b49138c320bfc4b145538b5a154a052c5b7014922ee49f8913128a1dcc48346f98aca2dc2052c6f90b6e02923cacd8d117511563ca84551d1e363454a445594ee280c22a8a808f2b28bc51b8a3f0a5a18722a9c4290aa51afe0cc827b070518762f0864e88ab17841ed849b191102962d980a485370f6c2868700825b094c6b240a5814a10a4096829b098211542ab8e0104f6396c6ff429b885223346eb8454825b04b449840a585361874052828b08521e5454d86bf14791e561458795179a1afc51a4795950e3a3c520461d814a250c48b8931127613043ca8cfc814b1874052888b85e63b1243ac0d700660a2214dc29b0b6e1be62148bd08c2323245e688d28b872a0c5e68a96853716cc14d45539b1a2a845e68a8c853706a414d861d1116049421485531a4617845f584291c2216ac4688bcd118d154e21484551b1a16ac5408bcd1529115654d8bcd150d0e86185838316ea069a14dc4390876035c23f848b006600c414d828908aa035406b81a918990a6e21d83c507a600c421c848b08fe035406b888b024a06a42148af5189a09ec70085530c220b7c14d857f074216ac37c8ac90a0628521d0ce011482277454385c3098232bc32683a08aa710a432a85531c0206a45208a871d1e21d2445c4291cea37ac4454e75885216dc2d28d8d1291396e30c819905fa0e0a626c1a71899222e4458928989b31341c046bf87c2348c70085e30c161134224821b1cb6038435f4e678616392c1c9863706ae081c1a04e598a5e193a729c63706ae0d02488c9111b6e24f271bc2f9076d38d61c48d4a979712fc2978bca9c43263c6de88d69c3b14bc39b837e9c2f196432a89e288ab0be422a4e119da622da6fcc5b7129937c62f089489bd7348c6f58ed30b56242a6f5c5e11da624126f3c2531afd378610c83169bbf08646ef4dd784323a426dec2191ae936de1f08e01089a0a443054da387a23b726cdc8db1b1b156c2f085be8aeb08641f085749ae30c2c1c9837e9acb18e43824d5784260b7c1554d539d4a263a6a1c213062d184623f848b0c2134e63d384dc9a6b126c2a84d138a023332681c4bf19fb0f8426b4cf986163962666c52f0a95323e11882aa989b069c6ea4c4985fe2fbe26386188c3b029430e81cd03a20e025bac30b07360df230ec0a50c3a2dd41c0838306160e7406181f296eb02945f7861d8cb20bd415582ad16ea36dc21e861d00620e0c623c37d188b075c0d34c2b85e60ab25ecc45108fe139c265843c9087210c2858a22976b11fc25c4ae595ca26f4622828501562d14575875508fe024c65384ed0276219c5c9cba70a352d160498ca709ce13a41e2813500692bae04983c509ca00d40d281bc95cb2b945da8b93168a2baa5dac285012626f46228ca707da311c2734b45976a2d145728b93050a26f4622827b02aa024c65383ed09ce10a428d8c2b070e352c7128aa6976b10a40aa877a97270a1404989bd188a329c1f684ed09ce18c45d3851b02622ed2572cbd9050a024c4de8c45194e09ec5c98ae495d718c46cd4ae588522b946518aea97e714dc3294bd998922fcc5ec4c2b8126329c1bf8313185600d25f9c4ff17e531265ec8c478c6219043254bd9968a0a1404989bd188a329c27383c5087a00d406a8bd9175f2ebc5f94bd986260a0c0aa8bd90b5e33f2622c01f18870fbc0548c39887a11fc2344c2b878a06342764c29818a03540f94b93981e2e4c5a28285137a024c61481f1031a060427683c5006a0c4c08a4c29937a024c27384e9078a07c40988034981f007c1f780a9087a12b42344c0581aa0e725f9ca911c5e2a925d7ca230a0e2a925a2c285137a024c5d78ca7168a2fbe0e681f3034e0314018843c976b00d41e98bb4975f006c00f8ba9834e035421e4b45833209ec2148b93175e03540d3810709da0fb422b8b450d2a2b925a2c0d5034e041c27683d70c62)))) (q (q (ReplayFast.packedGroup 6 0x4ec0de8c8903ca00740584a079872119a502c97b1952258a3b2c51b09cd0b9629d82e48e3b2a9c51e8a130856357224bc42b0eb10b9638e83ed05ca281451084b11476125c29785070c9e17645034497892e2f643b0c49f0936281a24bc3f307d60fb43178a3514661d843b289e90bb212842978507193a326c0c884e10ac218d4607849694771714215852d0c3a29141f68a4294430e3c5108a090a5e28c6283854a944314b42e2861d085616945234a058e3a0fb41728a3b14422a3c5188a05093e292629787a2944314b45248a210a991e9e3d385249443127c24d8a2094930fb452489f1158f12843d14a3b871e292c5488a230a5a126c2a648418ab6178472786508e3b1c7417288411476231c5754aa3893e17d251dca8f152614bc30e85a71515210631785c70b4a0e3c70f8a8d1522156c2f08e85070e2e7c35f471d85ca1c7451d852d154621042e2861d0856290c522c5d90c9d290e52685a714892106420852d1e26330c24f8a4b0b4e290a420c52d1572131c6ac8d4b03320e1c1c2837f133a18a467d84e70a262102551c5cd0976119c24a854909fe139c27786250c5206e46788e26947714b431785c70b4a0e3c563864b1476171430e842b148d28ee2968e171dfe194c4cf838706160dfc0cc8a3b0a492a7e24d8c9694ab2b7c2924a3b897a185c52a45f98856363229cc2fd062d0e3e2e38ba6866318e46f342e595962a8c51d8a7d0bb20b9453f8deb153e270a172cacb14fa1764462877f0e3a36dc5168a7f1bd6270c733897b05fe250c27784ed0a2612f450088230c323acc24e815b0abe0cbc198864f0bf20e3c29c82e51ded37ae6f58b9912f537ae69483849b6f3a5425d4a9f8af2055251dcaa315961c7454f8a3b1b3717645014cad8bb210ac65687970b7e09ec1c38613070206646544a3b8c0628ea54fc4bb092a2a7c6a1c5d90be92a7e55385a7153e14dc30e4c4d88563894615c27b06fa30861c3879695472b2c5514c0f862618aa572c5db0be92b2e5658ae4973f17045b8c30b1c992b962e38ba714fd2b2e38e8ac71596171c5d38ae5085628f2572c5c7174e16944594acb8b8e2e9c5524ac78c5e182425d471d81261c7424487350a82034c0ef8cfe8e3b0c5438e4a6b8b6a170c38e8a6b0852171452c4ab38c5e17343254a6b94c629ac2d38a5c94d710a46c6471d8e3a170c3bd842914d6169c2e28d8d118e2a2a535c77b0b861c7421485c51473231c54945c58a5a388c76381990c2617143298a2f84f628e2463c5d91cb121d626d83848e3b1dec2e188c710ea1c72501c5370c9d1c762148a0305fe28bc38e4a559d2e13b2517c2ff0b9a0fb45178d430afd280e4c68a0312f521d67258a55087221d421d4a2f8c4a28ba52ac3ed0b9a26f46b88e4b034a1be406180d7050e10f41e884b91565280e2ec8e250f2e16fc13d83870c262b941c048c78b6a18bc32d88c70c960bfc2e6871d863210ec08b83d10e39231e31784290cb6192c2e6843b07a222cc67c898e870b18dc185837d06fe081c0d181a5070918462898a0286370c6c14c80951d3d170e21488c714aa2b1c53586110b860f7c5e68a048c2329542148611085210142e14abd870e3bca544c2e30bed17ee24f85fa94d710a45654a558ef6231c5638429157a29545cf85a714d5295653985a714a929ae52a8bcd1511295652a8b7114d52af655e8a70980f08647234497806a0c4424b4bf5893e2f662978548968b100c5e448c7918e0f5c3bd8b4508522f6465188c9080a2a0a5ecc3d711a6101454b48c78ef62d145638bd9118e139a5ecc77b085212f431084cb087a035c0628bd9151e2a444648a83043214bc60382fb13920b8c6ba865317ea26041c3835b04b61c12603ce670e66260467d882897b312f47634ac788522b1c53d4bcf86da2f0a5c9c3c508752d162148aa319462d125b8c52d1e252d165478aeb9522169c544ca8915cf176c72c4ae5833214a2551caa315492b1e2638ac6954729ec2d38a9d154614dc7894a2f87da13b42e689bd0c4e15941e98c89087a041c06a847f1566069a3bdc2550b6e10a43bd4a03827613ba4cbc5cb0c95222e6de899e84ab16dc12a438586921c141ae816284ab09541c28931122e24ec302c52d1b110e1612a843b078a0f4400f8033137a02941c283a116890e1612a8439091611fc1c28701087600c406a80d70852313413d86051c02301c5208a9b16e214b4517460584aa10e4245847f070a1c0406a843b0062035c2e583c507a60f4405284290afe084c27681171daa2dc2234c219127d0e1612a85b3085216b43028dd71b35095612a893b126210a46514255814a17244de8093070a095460784691116329a234c38504aa02ac2e480a5181e26f42348aeb0ea911a6052843517b20e86276813b0a3509561c280a5185617244de809308520e8431484cb087a035c06a84ad08d2329c4cb8255073a30841be46bf930a0e244e64255899610f42458629097a33a4214825515ca1afc7004997814a132c21e848b185633a450185a504aa265a501c4290b66280a572c52915c90e866158429074216cc4cb855713ba38845d2893f043222be4578bcf114d27764c28dbd1199265e5438a9b13ba2f3c4cb43a18c6210a41858b930b660e8450185571c0209ec6cd83830432066449f8ae715cb36345464a039b1a) (q (ReplayFast.packedGroup 6 0x14bc3ce8875111e194c1c4899291ff1cdc1c2488f8a5e194c1c4864f0bb226523cec52f13b229144ed4399911e1d3c1cc853b111e1e743a78d4b070e0dfc1c082fd04f623fc1c4831b11462294484c5d90e3923fe297831b115a2914455479d90ea3414297874f1a960e1c1bf838106220a2416482d511fe1e745eb48ff91ee291447c431b84320c6a475c13b0a2613a21ccc30b0c6e0d741c2838319e20e6410381e505f60d140be82789167155c30c488f95be352c1c38cff0f43030c5b9479d8712223c47685d905c6313a3abca3b01a6074467f474f8b922e9a1d9c3b30cbd1d2e29585488e8f0864397c3170c2a15c2394c3050e47051c722471d8aae170237ccd591369199e49086108bf3048475244cf9252340c486420f99120e0c0178033099e083a2e3c30519e20d9c66944c5860a0d8c26245c38a0e14243fd457f8a0614143ff457b81aa07d2261c9e1093e26ba14dcc950645034606a84b2804f04440b240178b6a009c1828d170b6a034400b412783320e1c32f4017802e16d453f8aa5002e16d40138305147a10ac62681271165005e00b85b50536296453984c3085628aa261c7591b1a29bc2d28a74853716d42618a9114460a6c52544c38b6a170c2da84c2898b33c419044c38a5a130c286854a89873a3c4f9444f80ae06f2224c975103a131c2958cfa87d317645cc43b383a20e3e1c18e3f06fd0d1e4b78a05098225ea143ceff131508562448436824f1694553411b83fa199435e827c812f35d402382ff00d2157c6578619195207142ae80ff07d1009e0138097002e0b9448b890b124a0d1c4984097850e009c00b857b02360e3c504898515221e243c588cd146a14341ed849b05fe135c26f844f0a92112430984c3098a049c04b84770a6a0c5c10a82910cca17042f18686871f2e5c1c7829b1d1e288a1c7ca4b12d6171429682ff0a4216ec327411b802e15ec0d4898f147a284c3d0879d076629fc55283d505fe0f6c6578619085611341c781c50abe1574020811b07d3066c3518666850f009c14343d5947a0ecc53f8ca915490a1e00b857b061615fc1ea85f919120074019828707ee1be42e383e909821a5408b84d915b214344f98cad14491a560de80eb016117e60cc8b970b8728d450483f187b633da1eac30b07060df40cc8387172e28d450483d507b614341f884bd09ad15fe51e8a1314fe2a9421583db1166169438e457b94b2298c53986051455158e2608ca889bb10ac34a43f18c5e158472b43e994722a421eaca911d0a2a321d9ca7f0982298a1c7c4dd14c50b96485893b0a1a249216ec5831ded033e0468093017a032c7454027802e009c1f883e91566034406782dc8043023c0108c0e819f079c1d781b502a2008c60740a3819e028a16ec0d115660ecc013857d1d4618bc2e680d107e20fa455981e71bda07a41d7808304f201b4103822b94860df204dc0a30a02026c41040a38146298a068cab30b66196a052c08f00563222013c0170a2a009c2e680a50ac616cc2bf822b04da034448a893a81a314ec49d852f18f9029629d80a505c9028e2818a12804f005c01380a3019f140428389fe814714ec052822b014600c4559865b0b9a158c2bf801f04da16a400b8151005a009c28a81e9075e03442148ce914d6170c067819115821d6441640d188ce11840db84b901ae33fa067c1211715028e29d80a51566196c2e68a07011a029c05180cf01a2290c1d7837c804f14ec052822b1566196c00b85150b9a18bc172802d0062158c2bf85a904da096c1348191071e15ec31d862b004e0ebc67f80d7081e0f5453585c30a762d02013c027005a068c1bb837b05ba07a40db80d90866119a2bdcd710726068c1f9c163067d0e3e019862907a232240db846685cb1734503808d014e028c06882e51595034606889bd09721182172c565044a15fa067c6f9019e0a1c565422b9b6e2aca052c0170b9a18bc052860908c1005e2bd83eb07e6005c17283051a0a051c1918ea3064e0d8c1158cf11596068c78c42e58af60fb400b838f05ca35742fc852f0e52153200bc57b07e60fac1f68723060a051c751832704562b2c00b87470eae1d3c302874a8e470b942bd83eb07da10ec39184b10a76357429788eb12121524394c49f094223f2391c62f0b8e387c2bd83eb07da10ec17283f30a763574510852f11d623fc0cc8a9f15be146c5218c990e521cbc2158722953f04ec0f28e870379288631785c70c960b942bd83ed0a76357429788eb11fe0664510851b0b4a17fc4a68df1193d23fe475852f1bce2ea4483860511fd23ae283890a8fb31f644758a9f1c23131c67d4deb8ab6175c2e04a9f8a5624b21d0c3a109cd245628385090f9917e62d385f892132454497894b121210ac54f457b8b6a15ea2fcc915125e252c2fc89469abb249c4878603126d2e560cc8cf08af716cc2bd81471aba0b945ca457b89de15ec28d4de79ab2243248ec91d147515ee2d98d5d09da18a46f382e50af60c9c5cac94d1262245c2158b949bcf18bc3258db783ce196a6aec5b31566196c0f38c390eca173431286290996389c67881b9140d30e628d84ee981f0dfc1c0809114852e7e047809107012bae284882c95bf02f406381f49597290c01a8a8f834a322238ec71d14fd291e6ac88cc94870c441898034947706f407581f49443) (ReplayFast.packedGroup 6 0x17641074299812e049c552839113aa3b0c4c78295042639ac1ef8a12824f0e4409383050532045c724429986be0c8a093c391024e0c1404b834f172e066414c434f869e20b42878ccc853333c414ac34d19a5049e04b8127115e2332093c0970722049c4cf86671309049e14a89e30712049a14ac1a90766197c398819904f611541c48e010ca60e6c5cb808b0a6a14cc109878917320a6414a8e6b0c16178c2244455972e2732224c0df008a34f21d9c38712220e6e1828327022e04e41d187f71d1227321c8c09714c629cc2ab85fb14b10e16445894c86df2774498431b8dbe19e2107ce910bee0a3438e41278746278a04bc20f024e005c04b831b14b6130c53b8e67130e20bc29d84cf02b614dc5e7431b841e049c00b80971cce261c54b8a7709820e1429c8097841e049c00b809706de29da04bc20f024e005c18d8a37152e1e4c3c781a9130e0e4452d8a770e5224cc17f8319098e025a1c8c20f024e005c18d8a37152e1e4c3c781a914ee13042b181990b8e24cc17f809706310e1649982ff1d6616bc54a431b824e005c107874f15322a5c18d8c2107090c6e1078127002e261c4e7874f15320fa454b420f824e0c6c107893711a6086472385af15390dbe1a88384841f0c14262820e86a30e1c5f94287898e14dc292420f824e0c6c4e8830514f6083c0a383230a6e0d44143420f8636049c4e8812714f6083c5e3434786163594382431b824e0d1c733831b06de0e6c2ab84c70a6e32bc489890e8637049c1a38e6706de1d3c1cd81a9073e155c263853717e6186418d864f0a4a0c0417f85e307210e6e2ab8927118a25ec10c82ff0c32112425f8a4e86df14e41a3c127068e0c2c1c2838710822fcc1d985ab14f10d1e09383470aae18141b788c5176e227a1b7c127068e0e6c2ab860508aa08641b78d750c06258a22ac6f9124d0e6e093834707360e141c384548b7700bc54744558e9e2fcc1d9439b8e9e16ec1cd84551b360dba37ccbb711cd18164e188f51892254a1d9c79714f90dbe4938dbd12f50d1e1828723060a0d1c1a8891106410d1e09383051a0a18141b786f9068e06641d94347976e0d1a37cca4f104628b425f850519f90dbe1b789b68c0b0c14391874f024e16ec10786050737227c1f488d4841f0c14682862d0c6e0e141a8839b041e0c840d287568c0b049c3a785bb0df21cc413d86048e670e244bd46058e3a176430246f98e9e0e1c7348605931a2edc53e45bb9386366c4e9436f86de14143f74455931a36f449c436f938611544d5431b948a24e2093c1271cce005c18d852f0b762a0c4c984c706de130c67d88388b77005c0938e670636181437c8733098614bc2dd8d0b10491cce29787330b77171432785218b761482399ca510e06079c41246f98a5e24a40f386f88637049c18d873288930bfc03484bd127d0c6e733844909861e743df852d098e356465188bd0332148413d861506361f2467d88a28f3b155c2fd8e670a5e29142db88cb1b7a260a224c79d1cce1efc1b7ce670a5a352c1c386571ab222f40cc809119fe0b241db836f1d5611223dfc9811b7a23223cec5b70aae17ec2ab8e670a5e291452b898305fe361a399c1271cce181429787330f3a199c30e85ab12551cce733864f0e661e7649681e70fb11cce2ab85d9125e131c2908ec68df323a470887d48c0b049c29cc305098b0d8c26281b50645133e7288165005e0c4c64444c38e66188447543998a5613e2093c0170732049c26184cf0a5e14e43028eff0f3a352a29cc653070e0e241c28964899f14bc329838707120e144be44c393b226b44e2842b0eb236344ed85ab13ad049e1cc84c3024e133c29c86f90a5a181477f8d4b19460e1c29083850aaa26742d589988df314e42968eff111e199e2ab85fb8b8a14866a58d590bf6148229cc6670a72181445545398c0a23dc10c8d4b1ab20e1c0cc853906fd199e29689af0aae131c3298d590c3217ee1c38be0899f049c2618017073217ec267852f0ca60e1c1c483851139133e3df86f90a5e3bfc26788751301133e26786671219133e30582190a02133a486c87512d91be62978eff0df236941c247bf8b6e28ca2fdc9cb139214bc30e85ab138d049e2fd852d1ab2049c32945fb8bf63414182852f1dfe1be431b838506a20e6c190832302661d5e0b1825b06891be668587e28bf7130c2fd85b713c117ee2fd839909861efc215890d1b1a0c140528d050df2051c3ab81991c45243628084548df318b437c89bb033218d410747bf8b6e26c22fdc4c30b6e272a261c39909861efc29685fb136a194c1c3838912e917ee29682e3136a3bfc2fd888e917b35645648d4a911f21d44b347bf87321efc26189bd111e176449682190a5e35d44c5488f973214bc4c544c38a5e223c2f889b50986152428389a68f7f28846828399121a14b461187bf117a1f2424f8a6a8f7f14b43ac842b1a161efa486cc23121928865108a4a94d714242a44a21860a35641b38a20949714bc4474a398a5a193a510cb95064126d62968a4491ff04843d5479d870e0e144c94399873206643a7879d136a35642978eff11fe260a502c3d70ae526f62978a45119126d66ac852f1dfe262e6a5864f070e17641c2898092eb0e14451490d8a5e342c3e1479d8f3a14bc6ac888f948a27223cecd5913950e6600b874f0732))) (q (ReplayFast.packedGroup 6 0x2c8c16b833d01b207b40f581608dcb0ee4667444d97362cba006c00d057617cc073846f00ce1b941e083bb08992f3e12c8b2e978f2cb415d80e708361aac5d4cb2904c7098c5974ba783b6060e0b38b2f0306061c56b841d16752e6e0df8dba972b39445924b1d80be2cd22c6c277165d16262c68588962b2c7458a841b190d2c762098417163921864e08861024a23ea5c1cb831736111459c4b83888e110459b4b41857222f2488c0e51b562442579c1cf02c52bc607e881c857f022415f491188822442015c02b055d2bae0728425095635a403c4ae19aaa129a434c38303ae0df2427c7b910d2048442740f381e61f6256cc01d00660fea565c1471d452b262e683ed0f392b0675380168057006401582f304790afe15f881c9567084c1544a9f811a02447494a9d82da2e0a54bc091011e38b2547c5cb174d29be1f68ae10ed115962b282290ed10c061808119063129ae6ad86ec85db358c1764a5984be0eda52ac2b7048d116e22d8dfa8fef03943fb4a4f88861dda428c86b02422142525c161005e095a523c1cd1af128ee1af838494430db470343498e360d22502c2df111517ee1a0834503b617ec0b149e9803a36ca4ecc0e31ac1274e07881ee8f930fb427341df89221f220ecc1d903bd22562e28894937b18bc325845f0b9e3a1a4dac06100c6019c5784025806600ac012801d04550ba61748d6081d3012c07449af80b6139a2acc5d90b810f661498013000e1abc33d866b01be087c2ac83d90add1aae23e86aa8c2f037403d44fd8902103a197c32f0c2e13f24d5c16b02c50ba66b182e893330b0c3754993878211d4203498b807201e24bfc01b12fd1aee0ee816683fb07f414686ba92ff00c41fc4975982a0cb4629496d8daa1a024b3c1cf14751c6e086871a92c70134672495381e207d24a6c3c5042924fe32482aa925b172c155491386d60e122efc5df1b31244623684a6921f017411e490d860a18aa475c5b50ba521d643a879690bf23ac42f48f78bb623d457b4875870e21d2475c8f710f621f42d788770bb63afc47548f78b6e21f247ac3871d8123ae43e85af06da195c43b83b7070e16dc57b887a86970d2c6f448e781ce11c468e488b8aae222c2b848dd80ba1bda469c5cb1c3d232628f8bde918b039c6c148bd80c235aa459c5950a7d22be60d832d18ad22ae071807a914f0c2c1a2435986b20cfa3afc4bf09f10906579875f0a5e0902451c2131c8d227e60a888f89ee3072445c71d042609ec155487585be0eda35ac1fb0d6a153a41cc0ab1bed1da62e68e2681bf037c3b44177820a05da121c065048520760318cd88fef108401f80788a33146456647d9809a020a184c16906120c8a3eac11f09b11f261678e788f7f2e2c585816d17811e7e06980d50bd51e76046809308cd03260af83448043023c04880c70192375401040e981d202c22cfc59f0c55042e08581bc8f1f016c0a84757806a0694607474987d6132c2764737811e02441c14731984e3ac45f6472998a2318c3268c648def024c37b41df83be0dfa391c1a5026606f2068c0c101a11c6e0ea81628df301143a446f7878a00d2373c2f5056116761a2859d0681199e29b852f14fd17be16d85ee834306840e781148c332c8461b8c4b0dee3092305cc7d0c9a31fa302c03b00f117ee1a281110c55171e183830900691716186830f0069158e29785628b8731ec3268c548b77329c01a813509d115ee05584648ac714dc52745398a5e14dc41145338a02170a292ca610a062842290c6370a090426084810b0c55143e062857a8a0b0c3c1a041e183ca0782262c49b0989133e250876113d113161ed850d190d13061ca8dd288d311a42828503100911a640e850b13f51156706873088930a4c18143d5818603041ce4391842639aa1a8c3c308190a6e166839c85330d3c190409787c2025a103c6e10dcd049e2d78a52814b16bc4bf409787be27ca00bc299002e0bf418280a5012e24dc6f088d2812f025c0528017060a24ec314812711ae0bf414d40a5814a081c04b88dd024e005c31483508537155c2344207812e02942ab80170616081c4538c491199081e05281270aae005c17e862908d1029600b8305012e0e444984017812e005c53f80a51c42029404b8017024e235c10c85370536081c1ac8737068d081e29b87370b760df41bf820703463b6214dc62105350ece5f9838714a90dbe1f384ec814b005c04b893b002e025c0938147064e0c8c3cf80a506dd0e6e1a983858cb238da1a8c21905370c7418b81170c2a28142764017802e049c04b829b070a14b41a88199148e149410c84bd0c262dd21a8c35106fd0e4604b83858cce253200bc0970a5e0a6c49888cd043214ec1c28127002e0e441cd83591802352c1c3837d068e0804310823d00ba13b21cdc0970a5e2bac2a543918e3624c21c2c29b070a025c4ee4385812e24c214dc127028e0a6a1b7c3650466088c653851b09d10d3e11182330069049e0938299812e005c107ca9b15622a1c2e285211471049e04b820f11ae049c49d82191d222a92107c097041e237433388cc841f025c1c88127041e0bf4185838506de1304459420f812e0e441078a91172e066470e420f812e0e440938e1d03322e5c6eb8930824f0c143198097024e0a647058cf10332083c5538bd107a9083e04b8aa511ae) (q (ReplayFast.packedGroup 6 0x7246e08b3c8173004c59180b9065a2cc405b81c30b0207f4128832b0d062cbc1308b2d074e0e72130c031075202dc68281fd038616046008b2b00262c8c05c832d166209840fc808717d9098659f80310be60982128c2cd05a62cb45958d05180107f6018846b081107b65988e5d1655070e018840c817300c42068dcd091a2cf40098b2308d607242408b391a5a02dc2438b370116018c3458d250b0216541248b2880f702e403d417f915602e6002824480db0cb41224013806202e459f81c304e22cbc0bf801301722cfc16c8b2900da0b545958d1f06561a0c0b3406d802602e459f82d9165201940868b25059e2cb4682806d01ae021c05b80310d62164434341c3802602e459f82d916520b5459582cf165a341416d8b3101ae04345928111021e2afc2c0859703862cd205cc01301722cb416482cb16562ca40f686af03fa16043d841fd83da1abc00980b9165a0b2c59482c9165607fc58e801301ae102a0f6c01301722cb41648b2b05962ca40ff80d7016e00c46a082810b7a0cca05cc1ed166a02e4594801301ae00c4128841083db02e4594858d15ae01840868b2500260b5c59882d11656341406180fb0d0611f433181a903da0e7c6f18b2e83db34140fe8c24830734142c1875103d902e601880b91a0a01b4032810d164a021c05b86870026035c018868308122cd42c186e519c60cac0c1406d8026035c0868b25038a337c59e40138222043c0188abf002601b466b8b3484c332c459c40bb966e16041e5406d81762cfc01480230d06004c06c806d165202dc06d858d1cca14c43558ad68177004c1308b310222043c55f85890bdd004e009858d15ae038c651401384c22cc40098b2f066a2e6a009c46b00da2ca4032810d164a021c05b801b01761a2c34386a31a4a1b6415e8b3f0b32121c23f8b351672160c009846b018a101c378841915ae292c0414599821a2c9404380b708d601b4594806501761a8c15e8b3f0d0e1b640628261166203ec00d8b37033e2cf42468483166a2ce42c183c11ade101c56b8ba702be020a15ec0fb0922122c15e8b3c8387070c05b80311802164623a8333887a2cda15ec19f166d09c67748b3484c304341c3810f06fd02e6239847d167232c459a406d80da02e212ec265057a2b5a05cc111021e00bc55f825701722cd42cd85a10c5502e655f8111021e00bc12b80b9167e043459280b704e2098456b8ca904ba071459e848316720af612f8bc684bb2afc05c826115ae2cfc23e8067010e097415e427199ca00a4011868301b2036c55f8111021e00bc12b80b9167e11f4033810d164a021c05b825d04e20af659d8d1a84e300a4011868301b2071459e8e651cf22f1a12ec68302d6059a05bc2b304e22cfc01780b704ba164412b425d816e097459682b9066509c666c80b6817316642cf40b796520b0c59882b7165a00a405b80230e8902de59482c5167e122c59b848f166a0f042488b3d00460af459582b7165a0b0c59880b9016e03ec018801b0052290c1bc8b25033e1a842f38b2703f6199401e82709aab07240e28b23164a043469ec683172b2e540b14d0f88e60b1c3434cfd83023512341ccff0d0633f459c8d0f166a03542108cc08d0733f459c868308e2074c59e4d1d803e020a341ccfd167234b468e8263165206fc2c681cd03a22b5c5928b31010e0b0c3414d2d81ca33fa68ec5811a1e2cd406a840e9a1f343c0e98d1789ee2cf2138c27115ad343e0e78b2299fb03540608cfd1b222cfa682c0e319fd340e6da8b3486670ccc5984cff8b1a2b5a67ec1d303a22cf43268b3099f70f34276447988fa11e459a8ce9166d33961308ad69953038c6544cd9857632a212ec25d165d33066da8b32995b039445e4b3b807a30920cac4f5032a2cea654c25f165909861308b2e99472cb464fc273165d2ec62f98bb0993305845914c95856a0a3413e4c4b89ee312a627c5f305d530965978259164d07b60f68b26830f061c59d4b9582fe2cba0c3c187165d2d06732846f08da11cc59a8b37167e163c1e546db83f60adc073849109162cf436d8b369497061459d46db811611bc0338531184a1b6c36c8d250d0e09140e481c506562c8c6ca8b24801b14c40338b2d01ce00f403d866f0dae003459482b703f61b041228b3f065612442458b3d166e3a040e481c5172a2c8a006c531165a039c01e807b0cee1b2c337866908d600342c08bc7167e12442458b3d166e022c27b84f116462cec0c08a4b0e360cf45928b3103862d02006c46b01ce35bc59b848b167e17cc00684aa989b03c47328ad70a6200f46104c4b82d22c8a61bc00f048930961e08475080e309459f858304ca2ca2612cc25184e2c8c344c1cf0d11309e27b8cc716791a260be816300361a22612c0d509222cf427884f716762c8c0c9816300363302610c0e500f509c61388b2e8a63106c20c841315ae2cec6d08b32866f0a34175406d866e2cba006c41b0de235bc0068b370a6201b459e433386662cba607cce9166930060448d0e97db0de45924be1996a2cf25ebc6c104d51b962c1847d0db21ac420380138026017a360c0e7058a106c35541f9856e019469086c103f207fc1458c45165509ae56b81ed84d62cba000c001001634b2036c489012601b40df846f0dca101c36c86e9118a10fc10a873500622c940e181c11662) (ReplayFast.packedGroup 6 0x38aa124c5f51a46110476842478062007c0a542458126122473b42438c920eda0ffcbbf171205b458441fd8a5e29e20fcc52f14f907b63df81ed16f605cc57641ed82e205bc56e41cb85ea0eda0c1cb1508422c620bfc3850b71056632b8a591ca502fe215852681771a3c094407f87ae10a441c407b85620f5c1c84073806a329c1b7406d8ba2005a009c0a707de119a006c5d10af5002e333864e800b03f419686b48007026c5c5400197522cbc00082b704e62cb2000c00116822ea42c68ad700162c9c0fd800101b6000c006866f0dae091400986b9193e2cb464a8b2b048e0564591800506f2090c0e08b248027002c59381fb001a19bc36b82450006000406d858d15ae018403f80050dd500360058b270b1a2b5c01e8001018a39940e182091a062cca005c26d165d0016044808717da2caa001c001000a000406d858d15ae01840ac8b231662071c00586870d621bac33780c503062ccc0068b29065a000c671817f00f6160403982090a7e2cd2006c15916462cc40e3858d15ae018400080db00161bac337818316662cbc12c800d164d002e59881591646000405f80130112022c0058b2b166e02ec593820111ba2ccc0c1866f0dae01b45e78b28830700042c68ad70386399205dc08b166e05645918b310002098c594832d0a9e1b5c3378c4d181d003600080c5001901ee7328000801b31344598b34800b03d45964001801a2cd40008005091a355459e4005801a2cd46518263165200040028b23038e2cc434181c1164a023c03781c9167a332459f8183167217cc72e8b2b056e341403d86750d8e0cdc597826d164d00160c18b3904ba003459a806f1946098c59482b70b1a2b5c009868302d20cac03d866f0dae347c1228249165600142c08091079614fc06c8b3716660b540fe8b3e80f7060c59c800d166a163456b81c3198100060c18b3904ba003459a8ca304c62ca415b858d15ae341403d8b33007e108445e8001011602ea03dc00d166a0f0c0068b350812060c59c825d001a2cd46518263165234142478487167e2cdc2f9808b081a160403d81f91661070e01f84211841060e0c1800d166a072c1308b37167e003459a84810d0601bc0f681c31cba2cac2de8263165207fc65182b70f621abc6a0828083db098459b808b001a2cd4240825d00de328c1318b29056e34143418267180201ec0f64267801a2cd40e5c58109f901ee12e8ca304c62ca415b858d15ae341403080130d063484671800506560cb468d807b1645070e59884810d06072c0e14261801a303a12ec479167e003459a81878b1e39c20acc0131a7900360098683172a003203fc32b00261a0c0b58159193101ae0c08162801b2c8c0068b390d0613dc5f0400d87fe328c1318b29056e163456b8d050d061b04006841b08de2cfc32e8581030e2cac04882d501b201ac591825d0df601843758687117a19bc358800500fe056c122425d838e0974598418784c62ca42c68ad719460adc2378d05083619742c086c1167e0ffc00681870bde2cc212ecabf03922cf46e485ff0bf9061e1318b2903fe0224237858d15ae106c65182b71a0a0184009868304ba1bac343866f0d6201fc122816b065a061a12ec58d15ae106c651826316520adc68280130d06071c591825d048a1b5c33789ab00fd09760e38b2306561132128c28b05d5082620d8c2083fb12542108b8312220ef461085d70cde1b7c217407b82d60582011c46f0826369a006cb351652008c593800d167e1b0467f4023856e019c696846b00261a0c5eb8b3f0916124459b8b3d011614c4011868b0dd634943378c4b065601ec13540238392008c591400d85be035c34186db001a2b5a0cac2090676095a0c3c1631645060e07b86010173121425c40b787860ea2011c0130d0613c40c38162802702e459a801308f611bc59e8cb71671004e1388b3d0d06004c68482bc802702e459a8013164609745948271167a008c01480b7038e2cc42c6825115ae2cfc0c18d8516721b045968e790756143c0ca8b2e8307035c66340b784ba2ca405c8b3504ce2cc405b82cd05a60b6c5968b2b167e02240ff82dc816f09840098b2303fa056c1338b3101722cd403180b70d0e19cc165825d1652060c59280b718020de459542cb880601fc67f41fd84e22cf40fe8251167d099e05c8b3500262c8c12e8b2900c602dc19681fd167e099c34386730d620b2c201854f00f609ac59342cb816e09746718b2883fb07f412e8b2901722cd405b858319c609861388b3d004600a4341808b166e122429e80d884bb09c459e825d01ae1a0c2a2425d859602e459a826104ba2cfa165c271167a008c0148d8516710af601180290d06036c69680d909062ce2133c0310116099c59b427180262c8c05c84f71669099e245843c8307060c59f826180262c8c05c8b3509ee2cf4128c491198d060e0c181fd81ae02e459a8013184e2c8a0e1c5451679060e0e180b9166a11f41318b2900262c8c0e0808700c602dc3458d2503fa0944596818300be2b5c002815b1a3509460098b2304c62ca459780b9166a11f40e080b7010e018c3458d250b06099c7788b2683fb02e459a847d00262c8c0e080b7010e098c594858319c5070e05c8b3500262c8c01180290d06036c69680d91672120c68b40b9838602e42ca8b288173004c59180310172))))) (q (q (q (ReplayFast.packedGroup 6 0xd12083c30519ce0d7c1198cf10e76041c0a648e7860a0d7c72146bb8d762f02104c53704111a8e0a38acb0d4523765d98a128d471a8c27448c58aae288a3a8c5d90ea122ce2ca8016916336f448541758a1205d2457c7d709d122ae0618cba844f089c455844308822d82455cc5d088e2d92113cb6718e2111462f4073815606f40d28ea3028638ac11380728b2f165c3aa46db8b8a0d121d0c3e707410c9e38d896685bb189431482dc85b70b6c193424184821b6a360c2410d811a8e12086a284430904110413f848204fa0afc24102bd098e1208262848b09041224073848201ca44ac2411c3508ae120822a83bf09040ef475784821d5a0f0c24103c11bde12086f68983090426045bb848216ea2e3c2410b8d171612085c4869f09041a7487f8482290a428c2411d99213e1208d7a8e8b09043a24821848235b240bc2411b09036612080d8806b090401a47d78482329a3eac3e10ff11efe18283651c851d8651289f3012e1d8450947bd824a34423d8cc0711e11da62e881548ec3127c64342af8ba202ac1574751940a17da3a5c42b1a45025e4ff8097143104be097829984820a62085c2850156042c1e383d11bed042e1208757006a0de408546eb87ce139a17bc2410156096417782f7037a1bac256800d091238ac3bd472d87760f8a2c1cc6b1836160c63f42598156096209cc1390e751c064578bc08dfb15541ef856e8df718d4323444f80b6113a378c37b0c5505061b081408ddf110c37644b5896a364c43f46eb811e2aea373c52f0a6e249a146c28d16a51b96042808b16990afe07e82be8db7329c27641f383a207ca15fc1c7057d1b6607a83ab05f51b260e488e68d8b2a7458046c181221cb235cc9ef14520f7c51f46b792aa100c4c446b58182035425c46b388e62ec2358c26f16111abe0e781688d57284c2848808800f31fc5ff8c7718d6001c60d46a38c52132c266834f1c29168e05585d1140d0b7616e85a28d1b1f2431287688ceb025455944f981c213e20a9c031003e054a117c05d0afa35ca110c221045e00d227cc44308da1bba08fc4f910a2047c08e892489f320843de81250fb90e66550861d15490836263868c80df33a465883a9081a1024062848d00de083427c84ff0b5219d41ff83988ceb144c5488a09150e16b454984a10d4619d464b8c9d0b7a30d2351c945146913e62898aa509f219862d48a9a89f3144c50986290aae15bc76783d7147a1984276406f80de144c27c46978c62376227cc4ff07fe131c33384f88d1b14dc27c4399898e0e62037c5131412144c53f8ce908121234037851319620ea4065813f0d1a1a5c06b862915221a8c3558261146a126c3298c970b7a30d4144830b0e021afa355c0cb14851a8e0658629193a126c51a826114851a5e204848d075232c45488a930942176464e468d8a26199a341c4a1093a28b209fc131027e00d233ac6290976198427683d70a5e29dc7688a7a82bf057c44a466189ca04fc09d846315c6118232ec5031795187e0e981f48c3711cc46245998c361662299c6570a65185e0c787d88bff073c67e406b839e01aa2fec17912c517d606e898a8bdf00e430b402d89161e92010c02d004116862e586e684e706ec1394281836a0a0222dc0ef08b5008600c802084a30f0c67d42098a5e28020fbcce91b7e1192074c0eb1bf5019e07581f680871a5c3588c371be9001e021800716d1010e0fd805f0dae19bc02182091616087413a8c3e800f07ec02f86b70d92160c0118c610d621b141628213047e019c6398457000e30fc13c80e70be60944074406783f6017c35b86c90b0617bc3578067078235bc58585a11dd517be0fd805f0d6e1b242c1808501161e145b48c730b5216b47198c77004631842f3c057078a115c1fc45a199b605f45c58bc1008e03f433040078b063bc436b866f0bce001c10485a08bcf160c77886b70d921bc42d0c27516150eb61d6864a85ab0b54706447d858a11f22cfc6210d19060e0c18b15083a106420a8b128307060c2cf8423083e2c5a2cfcc83084a2c420c1c1831909166e37e8c688b33187c313827087a7195c1e942e185c217742fb459785be2b422cac5cb1c1d16466558016866b128419a4589926e14bc2c4458d83a6362a2c4c9071bf2252c49b84a10f4624da2bfcedb0d6613a22bdc34317ba0dfa2b0c5610ed1153e1298a1a8a6718d471d45318c5e2f6a293c4bf0fa9133e2e88e0e8307060c64544918b9e0bc464741cb8cb2072a1eccc3316d60a3c620430186022adc2f08ab8860317642ed8ab4843b07ec03282930086021435783d90cf619ac3308d510602087223ec47d0b0634da241c2d50bd911e6299857f13ea142c40b444d89ca0cca205c0f503e905d60ad8174880f14bc68542d784f20b5c12b41d783ae0e721e9c363079f0c843118646874f140428388b0872311bc253433b808a0f8c4b6809c866f2fa45fb832d17450cd6283874a8667016c26983fa85d70254147873085bb0f3c20442db803a00bc0a642d9909e0b6408f81250fad0b6640d811d123d02ce07580b285a311dc73042cb86ce390a15ec107034d0a060838b7c84e703ac02980ae82eb04740ba4271879e1032135c4cf0ec228ca133c18f01e508e61e9843a8287050c11c42638b8e0c9a130c3ef09d90976116829484b3174415842398472) (q (ReplayFast.packedGroup 6 0xd8e0dd846686bf199c63e434b8d8a2ee2184c83b07be207a165c03107f502b6056835f049b334c1168016829b12c43b04149944a27cc24f8a12828316dc28d40ad86be02b205cc8070ff2127c3ff40ad815a050405c80f1029104560a68114846b0d8c419849d101d08ce1a58b04820f041c57e40ef82da2ef205cccd3015a088c11980ef028228ec0e881ef017a02e416583c9049a08d431985ad061218ec486430984b603bc05682230466050451d81d103de02f405c82cb0786196411a851b069e1a5c66e8d6711ce33b417c85f1073e0cac08a8308859702b40778141147607440f780bd049a1d9411ac5b701df03bc165823481df02b40a083cf06c20d3c0778368869f0d3c35543d389ce2b243eb43cf815a0504165851a870728745af40b98b8e02e21b1c49b094220521b0c6570df5051e0fc85370d0503be1cf814701dd08d611a85b8869713dc5764329983605c45d54321995a22f406e8b6683c732845268a75098a2a9a08acc6b1dc62c2a083cc1508363062056c107015a0d7c1b140ad83c6041c08a834b015a19641af82f90b5a0b5a083c1e3045a041a18fc22713e50c2666e854304121862183c3f506490a86150838283c70d840f1826f03120ca20f1c361015a196417c85ad0b6e14540f18309063e0d2c190830705ad0c7e14080ad063e08b4677891286133434184427f97d22d541488c0a815b0e7c18a80ad04fd0c261848196874f030c06981ee815b0e7c0564369999a284a16bc2d7076d051e05682cb028d0526737808302920ca21b1ccdb06510c962cd83250f222c220a3c141028e0d3e283850b10690a6663d8c710b7a30ba0a6c14d16121064582414d883a36020a3c35f0282146c09b858102820534635814716163bac137826504ea2da45ff8c1b187e07ec10e8a54828f106c20b834f18ee318432484b1019e0f9c1268147053213a20a6cce90b1e164c6398c7f0b7a30c40488633029a0934486434f8836105c63b8c610962116470742cb91ce0d8c1828cd30e7633c422a82bc829b189c2b385690173244419140ad815a02e209ec2cb18c102e61af8479027a053405c813d029a145c23c8cdd10ce31dc250883510fa149c531414d88f2145c32b8647079e188c31a8323032205342f48c7e827b04f4422888d1d6a29d209ec4790a2e195c32383cf0c4618d41918191029a287463f40b990ca27fc2938808815b0d8405680a30a2a04f417680b9142617642978c7f18fa1e7c6a340b98172298c769866081730bb428a80a3094231dc05c85d918fd0bb65128aa70cba29d20f5c49b149904f61b08515014604da056c3610cae0d3c2998191015a2f5463f87f10a4902b61b08657069e0f4c71e862306460624299819105da0da42f48c7f027a0d840f5822d04d202b41d38d4f19da0f621b4c3d30942141c1b48c77096211640aa42ed86c20f4c71e86230646062409e853305da27f450e850118fd0bb61b0816b0a0e07ac116826904b602b463f8b0b187e306c5b482c501c60bb46ee41f98a6e07e2192cf1d08262c0a13fc0ef0b1104de18089aa81df03bc09b814104fe050419289fb0a02283a192c5030a0e297a13fc3610ade09fc2348a73097e288c55c8aa5094231dc25885cd09ae13641eb8117064915be13f851488d309fc5588a731c72288a13fc34f04fd0da66308bad04de13f4165cb0b082e31aa13fc3611c7a188c191813d07a6195c0b581eb059609a412d826f044602b461f8d4f18362c2c5b4827f188a30c21a7c18d06d104de0778137108613fc1a78468826f03bc09b8aa514462b0c55c456599ba219a09bc8e706c615941828cd30e7633c422a8137034d1596473810689770f7c26b86130add0d3e1b186570c8e188c191862107a6139c09b8e8d0afa2a5c4738223069e0f9c2e9414d80b20534018840d18d616d413783fb12c503be07789a70a0e2742077c9a713c22744250855113a101565378ac907da17343a48a0700aa09042b280ad018a03bc21e84ba899309647628755001a0804048805d078a1d5a192c2351c620c92015c5cb0122023401582ac8237132408d432586ca0c9208dce091a463804160811a93df20c424f8812937b333c3bd4895828a04d444a49af8eaa1bdc00645978b2e09624d5c19118fd262e2508a3683431f5c1428ef482cb05940b3810f0341098620683cd09cd051e3148260825f0c140974073828e01ca36cc2cd0db125b632b8a208c3f03dc30f46e5810e1b921b7c4cb06dd05661ab8158800b019400246b385761aca175c2df05d50ba607182e892cf03ac4de422b973e08aa4b1cad316150b7631082dc92ab007c054805b140d15d6434857490eb0f7c1ee880a853304dc14c434f92220d3c1944261860e244413085c68fe3176443a85f6849b0d7c31484cd09960a62108c24d042104be1b2812f0e75084614282108bd71f9c1c487f085b712142f541fd8a6e07f20ebc30519a60b6c0eb8cf085b70c146698e0d06f9045618382da814306943ab81bd0706045405083af1dce21424a5c4ff1c261aaa0d8c199036100060a7800088ab034c1cb8454844b1334112423786162102112c237044a00d205cce55017112be25784ad01b10e6e1c9839a928b33c400b8112926f0134276491182922442493c9af09d1244609b803481930c3c064490787260d4c0964105820a) (ReplayFast.packedGroup 6 0x16743bb85c581ee3064062843f088e3b9460945b98ce617ba2d0cafd007203dc60c8471149e16762ce80c50b4236d460945a181ee306421080f115f9167607b80f1020d08f611e8c0a866b0b54605407f8aae01fa182c5af14b90a862d985fb0c5e16d432d8590850f3694779413382860c140d28723054204ca136c285002d072e13683870396277c1c4899b06160dfc0cc8287151909b60e583a313bd072e55081cb070e17120e5c5b9066a172c32c81cb04da16842ce8887036e2e44325459d81a61674319883f12923a844cd463392260cd2156c283055917165d98a8c8b730cd42e285b8866b2a8455b8a8d066a287a2fec3010c9d171646d80d3129216746de899a8b7316cc556459d956a0e6c55b88c7154116662be83f48ad7216c092897886370ef422282d106360272282c4e50f1d11f627083fa88ab02246ed40038a3a000a1e7c4b118f10eee3418898872309ec484435f944a284472c85af070504b61ad812c86930cc41a442638146098c31884ef0996192c02b8967159d02f600c80bc845308ec114803482bb03f40ae4327856e3022186cb07161a147c57c423d8402034c11e42078596081c1d842cb88da110437a424788260e42104c6df076105fe4b283891359051e28782cf16e617b20a2c6ab037904f600d82ca826b103c20680c51a390416330840c80b32d8c56d841b16cd013602680590b5e051a02cc04d028a01640a3804d028a18ec66d835f0b6e18dc186810508f231ac1998c610776306c195813d08fa26aa082c6370c66139c08285bb19b612c437386c8820b091c0a585c5020901660a3863b09d20822026c51b0b5e051428d863b0c6e145c02c804d02fe04d4185859c82ff145c6d084ec809b016428d8637028a05fc2fe804d048e1b6a0bfc51b0a2e18ec31b830d0c5a13b418587951a5e15aa02cc137028a146c31d835f0b6e145c0bf8327089a016432084cf09621412193c637064e229a02cc637061a16dc02c8279079e34ec453435f8b321e52126c0d11a89051e1a7835e828b05142db8454828b1ccc3a482530b7218dc09b826504be096c0f88147028a145c32386490499051609b82530b721d2413281f1028e18dc316824b026a051401a84b104a6143c207830b1a5e141619286c8841311e42824147864e12c429d86fb03fe2e340a382088e9304dc12f825b04b207c2282c50517151cee35a8d448e67005c0bf46fb8a7612c405c86eb8a7231e2242c4850bd91b9e1a8844d022905fe0f8813782fe16d41a9851b069e16a42d981368bf70bc411882588a0b14ec2828c7c8ac718842fd45058a721b9c090856282ff05641c9835302fe0d4c28246c98a7606441c1820919011ae60418075126d1abe41082b089d7091c27546ab839a102a30ec52f0c390d9e1b3849f13d91a8e505840315291a362578464844b15fc34682250f910a962bb82a48d07230c092884c8b7f00342148bcc80ff3b4403f85be8a4b14942584661848e09420acc30b07260562290c24706dd0fce29083f28c7718dc31685fb8c4a18a42fd463587be166a2ddc57f0b760fbc0a284ee8c67006c49386290b39166e2868cf483ef33a40fb846683b30b3c0ec43e18ada1ae41f0859a83d7144c683414982922a9c0f58a24834308840d0461989422b9202cc0590479174e30384648123024404682ac8a9f0a14012450584a618e42a7850515e50c36017830d049616722e6c0a716ad171e6ad85ee8b7b039c0718b088b370f744fc458f8aaa2d122b4c81110320f6c400456790ea159a1e9c3ed07a508462b4821080870cb4021457f89961baa1aac62912890c4603186c884c7252c051404781a636b2002c0470009084618882108217024408540438586010a099c0310266098a1a6c65911650d26185834906fd0a96312889509d90a561aa827902fa286a050c87f0b761f5c01a84e5014109765358ddc84471abc0cb421d83f6087402f412f9a5e04ba102c09718c104be10282a481a704bc12e8017025e0d3412e82950446343418280d288ab0d3c28d835e817b02f40414367893a262a15ec0a318c1025e22a80968513280c5044099918628ac04c886a817308d405c422d847e15542c341e38bb62a220a6c733138504be0a6857f045a04bc17985cb056206ec715414d802e15fa069cc89057a034c1448868825f05340978367015a078c4f289a106022e62262c27b0b81078e056812f06ce0534180858f060a13141c381e307120df44cd827b1af9131609780ad06ce053457b84c48b1f02b4097836713c605344ef855b0bb20c14328838706fa09ec2ac414d8b5205322b7c9e51d8626821b2c0d704ad078e4f18389133d05360978367015a0d940a6865b0c6616440f8414d825e0d9c1b284b10ade026c28e83f5029a078c22a8c868adf04bc1b383650ade15fe09780ad06ca07c22b7c51b0d45159e3fd87d51001150e0e7857e8a4f30a44334525976a119a126c1bb056104be126812e89af035c60243d98a1e331a1c7cbd310f10b3e06180c50bd9076616782fa83af07642a1412f952e0f6409780310f7e0c1405681d701a60e3a0a6c3f5029911a62ec8a7488ab11542348a68898b0c044ef8b99133511a61ed83df148111561ee83df14550526650814887b302b40f843cf81a6030417d438f834e0e3a1b4ce911c8e2ad21afc53b06bd))) (q (ReplayFast.packedGroup 6 0x13cc6e08c1c8033336c57e80191832014c60d80f3182a304c05880090fee19dc36582cb01c5040e0298c1b0032306404f8103083e10946098afd09c605e435c410380a6306c00c8c1901e630546708c1d0a8e00243ff813b19d2305c60e8a0117ba2322079c053183613d40bb8baa8163151c6758c1c80a702c421f80528163006460c84e5182602c426880090206063c0794103803230642728c1301621344004809f0fb203ce57e803f0fee19c4353872d07c630541de80e399d2305a058c09f0842185c57e405389ca304c00c8c1909a2002404f8053182a185c6748afd182e108401f87f708820ef4058405389ca304c00c8c190826063402940b19e2a19c2029c009013e1fe428d80b9088e2d540298a8f01610116004853b008900660df8019183632dc0bb8c1d01a313cc5d54019803210fc268800904ce139457e8c13007e06340688c151d761cb436a86770bea01e45aa80e305463032068c4810d2e219a00cc019031a306c2bf8cb1182a13d42788bab183a077465a404f89e2040a022c53918390066004801909ca114460d8c17008a30741408bdf0a3e208c28387fc808b187c32c8cb88033192456280190c12219a00cc47f06c63372004c04515fa013c04f816b0032306400481ef03e22b140688bd10d6900260d48019183205ac56280f3036a2f7c7398c130c1200245aa804515fa00e406e80191832027c65e84b9183a11fc0cd40f3803230640228afd170205b45d585ff008a2bf45c0816d02ce2eaa022c019183205ac04f8ac51966011413380db81b603cc61c851c81e716dc39d84b10cae164206dc1ef02821ad2022cc1b003230640b5809f01e6020c5c0801b02de2bcc5d5400982d6036c00c8c190386114c60b845d087e01140db8bdf03762e0407f81a9158a05b40b98bab183617fc0a8853b06e637b460e8c11181a11dc28f82b901c600220e1c019183206fe56286090961036e7758afc808b05ac04f81ef1b522bf403080191832116c609816b037e07340e981d1039e2f7c60e8c111756021c0b68b81054609cc606843f08a6038c15c8c17077a11dc34282d08033011460a809f02d600640f781cf1756074c4474019803205ac04f81bb1702036c57e816d1756073c0fa8167839e05ac09b816682a30714081c53b1839036e6d48018808b00640b58eeb0032125457e804501b62e046748d191b2609ca06dcafd008a304c0b5816d1756073c38d8bdf19d2373c60b848d183a147c2978206808b00640b5809f158a01145c0816d02e62eac60d81cf021e059c2b18cd506a101160b581bb03de03546da40198032304c02280d51b6a036c5d5804503a6227a022c04502d6102c02283b501b62eac562809f02d60064609815100ea2bf40b68b81038630440e3806316aa03840f781a9036a192c5ef810303be3074238866318160a7c00b41df81c2021404f8dc3182a11bc3318c0b05921b041228c1f182e0b1c6998e6283870b341d5839c82a30cfc0b583ab0815036e0228019182605ac0bb8b8101b62bf40b98c1b0a36073c0b3876d07e5036e0b5809f00e9011600c8c1302d6027c03a8044819b0384570809c808b2bf4022804f98360ca40b981771701011600c8c1304f215f402e8afd008a034c5aa816b013e11345c0816d1756073c027843f088614d41fc404f80723084338867b01c202740d481ee808b12540b5809f158a01d457e810704f210941e1822f183613842728b8102da2eac08780cc80332d54070816b013e111c00c84130842305457e826f010609d45f4801f181a0a4c06f83a90cfe307c36382bb189d00665aa8447008a0f5c24a804f05aa036c0e18093182e118c1de83e301a61344014801902d61c9c0a881211701070e16f8afd00c2111c070808502d6077c0e186710cee19cc33d86cb0df21bb425381a9051617c46bc86d9037e304468785f681b7013c57e8b550daa036a16ac04f15fa30345aa85b9088e19f437486ed01be186c145828f17d20cd460f40cd99aa1032027cb5505aa007c02780cd17d10b760358baa819b111c022816b04ea303406f867d0d021b3c365861b183e0ea460a80cd0e5a306c268851685ab05ac04f808283bf11cc2388c1f03be307215ac4470675066e18d8c1681b719dc2f7409f8a7a307406280c10186208407a8b55181a0ad45c082d50d42027c16e8bdf038a06ac07f819a813f0b5433e80c1018603144108b5501e22bf401c80f71832036c6f986ef013e304c60b843f1dc90b5615a8b810182030c062882116aa03c457e82d50b3a19cc2fa816d02e62eac0878c1a856b14f460e828117be071416a80c1018603144108b55010a03c457e803901ea303407b8c190a7a3074238859d06420ae415a8c1106ea302a087c10f00d514d61e28c1685bb0b5431386230c522b1414786f118150b5629e80c5158a168416a8c15030e103c16e8cd485ab030406180c5183a20845aa85fb182e171406080c3018a03dc60c882116aa02140788afd00c203d4606859d0b8e0a2c149828f17d2302c16a8c1f0a6a1aca2e3c0c1018603144108b5501e22bf42ce85c70dd917ee07b8c1901ea303406080c3018a20845aa80f115fa11c41e084430bf61bbc33c86df0a5610b22fdc0c305160a4c1478be91c1a302a2d0cc1d01d62d5407885fb0b42305a2fdc0f115fa00e407b8c1908e2) (q (ReplayFast.packedGroup 6 0x10c2011c045091a30745d581c9002a2bf40728c1f00c2003c60b808b004619bc339869d1a1e30441bc819f17bd008e00a8afd01ca00645c0803b001201da00ac04f1836011400a83c3013e0144041817d0161005600c8b81182601240078c17077a005460c8441009e306c26a841f07c61b44348800900a61fec4f3817d08c62eac07e80231b61014e027801909dd013e00a800f00322e04004809f032636847758b55044e118c06980110f9e06a40d5812517be202c0e681130d71005600c809f158a00546d080cc802b01146df8045090200545d581cf02fa373a00acc1b182601142408ac504de2fa400a8db916a9005600c8b8101fa018c0078c17077a01240458053009e0052029c00f182e0ef4222801917021354024805307ca03f400482170256013c34940538da6013e36384f3183a014c65c404b801e305c00c8b81001200ec072815100f2304c33b86cb094a10fc22180e916a90116025804f03020112027cc15009e306a025cc15013e2eac02584f709ea307460d81931b1e06a47758da10032027c5628b55019a0042025cafd00962eac60a84f7183a074c0498cb5020d024e0e98019170200ec0078c17182a0f0423a8009196e306407280790cde19dc33486df0d96264c21784a70bae351c60f406b996e3072025cbab0096019e60c843f037d012e21f800f182e3054221844116aa304c02b80e900ce06a45ef804b01ca2bf46d081408097125400c8b81182a002427a8c1b1b422bf4083803b00f2040c3374023835212d200dc5ab0a29003e05b8b550cda306405d8009001e304c0258afd0fee19dc365866f0cd219cc0728061016e2d5404a802301b62eac03580af039e006c5ef8087012607140798c1c812711bc0078c130126027c34382b301b2122c60f84550bba0aec6058247181a10fc07640db88de00240078c1300962bf43fb867301ca018404f84f7183a1cd41228bdf0566021c0e0868681a300645c080fb01fa0b72025c0b716aa025404f804b197d02de007809500322e0404f8ac5016e2f7c0d58011019a03446748eba81a32b1404f8019012a003c5c080b717be06ac00880cd15fa304c024800901a210fc0bc40cd8326036a05bc095015e2eac39a8c1d09ee02ea007c09500322e040078b5519d2305421a801103562f7c0578bab09ee1cd460e40af821a01aa007c09f08ae003c60c847f0965003e04f84571d0e015c05783c507ee179c2b684d100322e0405b8afd007606a46748c150516024c004841b01ca01e43388d2b0cd604a407d800f0452087c5f440b79b42025629d8c1d183613c405d406f81ba1d6a008c0cd181a02dc57e8011012a017400c8b8100de03fc5ef80fd175600242be80e30de60a2c147823c81c72bf402e808f18322b140838425078608bc60d840d0e363944270815e819b09a404ac095016f00645c0806f01fa2eac008809f02fa01d204ac09515fa0024181409583362bf400c8b8100de03f45d580ff17be075407d8c1901c2010404a8009013e09fc42780770ce219ec7318c17090e122460a8c1d09e201ac60d406f816e33a4008806f183602dc60a80cd087e253407140cd98323054237806f183602dc0b780e100322e040208009013a19f4340868f0d960334094416f883202ee6748c14816f01bc60d80111832038400c8b810082002460b8443013a19f4340868f0d9604a405d8afd02de10642868c15198a09d405b8c0d0be6307a0b7c0191702010460c8c1b182e110c070809d0d021b2c23680cd8a02129205dc42501a101be60c80e100322e04020800900de2bf405d8c171aee398a05dc06f15fa004400c8b8100820024674810701a210fc5c9406f9b4200460378c19012a0024609873d15fa0044209841f182a306c6748463032608d2008cc191826002439e8afd00322e0405d8c1b002213440c9851680231be433e868f01c2010415a8011025102ee37c867d0d1e038426a8db100220ad2037cc1901c200645c08041001201bc60d80cd1826107c26a86f9056a19f400880ba819b01bc60d85f11832038400c8b81008203341e1816f182e110c236809d0d021b2c25485ad0a8e371c60e416f819a16b41e540cd80de306c2f88c1900322e040208c15083211bc066843f0886305c4a68c1501c6306a037c06f0be230640708019170201040b78c1519d2305c221846d013a19e434086df0d9612a46d08ce9182e306460981bb876214ec2958c1c82df17c460c801917020104237816f1826111c20980cc82df3684037c5f1183200645c0804100122bf439e8c1300de17d40688677087e110c3658c1719d230540b7894d183905be070846f095613dc5d5806b021a05ba037cc1900122bf439e8c13158a041c1a885930b1616ac1e185150a361384037862a83372bf45f48009089230320bcc01917022f7c0d58afd0012304c39e8c1908fe359a0b7c443182e111c60983c5087e00645c08bdf0356002424d868915fa1bcc145816f0302306c2a38215183905be0e78019013e058c0f7801b0d29059e21f844307ee015c5aa41518fee35a4165414189ea306a058c0b11755040e34e8e5e81a317d406e8de480a717c43068601181a307c15d8d2680330064029853b01a103ce2448cc681a3307460d817701a1038e2788c1c80a7063428b401980a6306c0798c1502062eac00c83c30163) (ReplayFast.packedGroup 6 0x27a44bf82d702c201740a581ec822b16dc2758725086e045418f414f8b6e05bc2d98659069a16441fa814e82f30e141cb839501ee07bc560834d0b6612bc28b83f500ee053e04d82048007053c08f800282df18c4051851882cf354c03f4165815614943aa40f981f212c42e8852482bf36840ff41578dba0ac20a8c6590b2905062a78016826713bc02888ae8227080c1008c4719e501de1b6807681b701944cc407781a601dc2c480db0c3a01fa03bc5b700ee036c08680db026616dc1af86fd026616dc089407780ee195c35440778b6e01dc099811381b616d454c861d155d01de09980771a0e044c2db814117d622920a0c0db0aaa15b41eb8141042615ca0a0c76905e2195c323862106c2341c1fa89e905ae336c27441338266036c2ed8ebe8267036c2ed8d290cae0eda096c459096104ae47a8650822701dc752410f881a103c019836481b716d432b836100ee036c2db8113025604b408788d8825b195c1b080db0b6e341c03b8113025603ec752895882572344703838717e629e2089c11317d62a52089cbeb155614bc5228aa8821f136c70340db86c2034c03f80db0a0e241206dc0d3199a01fa03bc6570c8e188c08b832301b60d8403b890501b6195c3238623022e0c8c1b0811300ee247c28185b5097624f203bc10f0226036c1b081e7025601dc43b412b821e079c06d83610b6e04ac092888511063962095c36101b6044c2db8a6d01f627e2094c50718f9043e08980db0cae191c311811706460d8431682d90b22044c06d8361021e28a40908812821f044c06d8361021e04ac40d883d106227bc280852f025104ae0908a6d001e127c2978509025331dc25b8c7c821f16c423c83f5021e048453283e118c1043e40d83f11005036e32b85b701b6045c323862109d204360078ae70c3a29c206dc10f021a049409080db0b6e16d40f3835f10f618d444040db89a2036c2db85b510660c242cd410d821a195c3238623022e0c8c683807f0a0214bc094806302b61aec63e41298a5e140425f810d022e13ec0ab81970ca60cb41328c1a821f195c3238623022e0c8c0878ae700fd043e0928121021e079c2da80db1c722b9c417410f873e2b9c42f410d9a0e16dc0878129021a04ac092885915ce2152095c129022616dc683812a821b04a408985b71a0e0434095c97715ce003a086c5b703ce04a40878d07024204343f241298226043c1b08d0712e60494090885703ce1fa2089c6570c8e188408b84e8821f195c32381170c4213a468386570c8e188c08b832311c6341c32b86470c460c8c4708e390b6a23a2086c1211a0e2b9c0f387ea820f034c4a7410380ba011a080c1211a7103fe29785f113e605243d140fb8a5e2b1a079c35b0b6a0132076c35b01a60132071c5b706bd036e40288090b6a202406d865706da16dc3f8835e81b7024c3f680db06be0fa43ef85d90ca21c741c38b7081b716dc40440d9805204ca068c3c708f903365648224817700f469840b7852606ca058c093015f16d42d9835f1446027e2ec8288812728642db809313ee344c50540939432027c4ab8093134a02b43a981eb06ae013204fc09f0a5e282a04fc093134a02b448182ff013e218c0578e9b13ed02be04f8093134a02b4481886314320d7c75088010a2614cc50a8ae71415027e5058093134a286432b862d06be16441b385490a0227dc26185091001024e04f895706be024c5ce8a14813f0d7c057830b06fa09ec50b8deb013e2862057c38706be2bdc0498a14813f04b450a40938b5e286203fc93b0b6a24040498935126601fc2c78938812b38e400740938b5e24ea03fc5b7127501f617782ac80f30bc41cf81591ae2241c1cd839306a6090c5b781b701d607340f7829502d6064414583011806310462c82b905d209945874077824a003a035c4ff0975018e3e680630fb61f4c250891517b1019e0c88c6e80c716dc3ee40538cea06ba027c7d11aea1f82025c0d3121501262b588ee808b0ac449f80a9050a00d2011c5d900fd006e6ce802702c9006606988ec8003047c000401183322af2007ca63001e26dc2db8018801f0e7c00d8a6300222974069800f1235006e2d78a628033298432b830506da23da00ac1d113a500462da8a5a801f003c53085b714c5003e4db801112de0c2c00740118e5e086c10b82191d9215543b8877500d23a941df81010cca1af4170827d1bd6297a007c84114bd00260248c19001e0024035400f80923064022802308120f3420780111826005457e8019013e108c60d84b909da006a004c0191702005457e803b001201f40078c1708ee012c0088c13077a19bc36f85370859012e0338049801e305c0088c13002a2bf400487f702a219bc36f81ba80470044609801515fa01140078c17001212042468c19183a1fdc0a8866f0a560822008c0191702005457e803b008a003c60b8009013e0f0c6df835108120ea460c80cb01ae11ac2468c1f01ca30740118c1b084a151c03c804b15d61ffc33b81a90be217cc0f386cb002230342528b5505f616bc134816700ae08440508262804701141e1840907520d4456280d10046043c0c08d970ac63352011c045091a30746df8c1908d616045d580230392005457e80e5183e01840078c17011600645c0800918163ae422a82c10ce63b846af86050d9a1b842f28537093a)))) (q (q (ReplayFast.packedGroup 6 0xe8c1c3837f17ba078e1ad834283bf29f40fc81dd9462012a0ebc35b10e507060578caa828b07040ac8144839b145c03b41c1828a2a441cd81cd152505160a281c1152207362ec800a8387034c4988747119907060a28a93038607040a28a87039a0bd42e58145152216b444585e1039507563b9804a839b05144ee41c3828a16cc54941c181a624c40a2c04b01a607040a281c3123238e42da8928838707040e181cd03aa01dc27f85b50f7a21ba0eac14514a216c42d38a5715ce294a0e6c1c303820514025806b0b6e03ec52b406b809601ac03b41c383820514069807f10da25ec5a1800e838314ec06981c10a5e070c47281d500c5070e0e0852f0a76070c0e6811d10a607560ad836d1b2e2f0a0e6c52f009601dc27f8d150b6e20aa0e1c4071d4a1f8a0e0c0d300fe21b44bd8ea1104506e6011801682a7107c025414f8832012a071c1b902a502be29d80af01c618b4318814f01462b52071c62d0c62028c316863101c5066e07b8850829f18b43188cca82572b940e540e38a2a2b32058c417009502be316866681271784049409f9552176455540938bb62aba025c1cd06be066c02585e91cb1012e025819b141901662968058809702bc0498581009616dc4b683831a51024e2c081cd06be0e0c049827b1afa02c44ad8b9d134d024e057858107060d7c04f804b0b6a024c7238d570bed02c60e6830b0b020e0c32883870b020e0c025863706b602c41168340815f02bc04981c10e3204ac0258ec30b6e0d7c07185db0bee2bdc17082e703860e34692814e8383024c603812b01a6224402585b703c60d7a095c04b0256195c1b685b711ee0d7a095c8a9015e024c06987b081c715542ed858508f63c4a04fc04b01c6034c095809f038223c42e88c23112104ae0e088fd03aa173c2c4812b012507562f888eb0095070605881d5013e075c02580e303aa308c45a81c107d2226a0e0c1d5184622d42ec804b0c6e0d6c0e041d78e8e22a20eac04b151e17441af81d513e2283c2d785e9154507560258a8f06be17440ea88c713d507560258a8f06be04ae2ec8248813f012c04f812b151e17444f8835f009601dc27f8bf5141d04ae04f80ad0b1202bc049812b013e256c6de88b4833716bc025409f8336027a0e6c5b70095066e324804b06da1fc2095c04b013e16bc2f483570c9204aa04fc0e30097288c025809f06bd012e025839b009626a4504875d142614b45118287074615340cc838d1472388c1d2842b0335012e02581d512ba282417f81cd1a9227fa0eac5b3118a024a0e6c1d50cb216540e641d592ba26a41c488dd141107364ae85b3012622dc06988b081131cc4044828d16b902de05b831c838b26f43bd843303ad000e1b6800281930d7406441bf938206fc2d789ba838334a41a341bf938206fc0e089a28387176c2aa8e47064e161a0e0c1c10b1e26fa0e0c5b7138106fe2da89b8837726146ba89308367132c6cf40db9d5a003a016c02d01b506960168af0817700b405d419f805a0c42002c02d000906760168d30833700b43594179805a06720b7c02d103905860168686829f00b4345414b87de1f5a0a2c51300ed04562da882481f316bc49540bf874a2732045c4b1177d022639882eb05222fc2043c82d106a0d3c717408585fa1854615855880f316a40e540599c3216fa028c23100f100b6701802d00b20454016870b00a21c1c0438051005a1c1c04280890b660ff43884087852e1c5202cc0d30e110146016805900a2021c3528798810f3814701870e80a301440438a8f0f59021e01680510116380c38a8d8d0b561e1202cc051005a1d3c0cd86a51c061c4a028c02d1c061c5a016c02d0f5e052c016c115002e02fc0a7874f02c2014434f802c80a31d3c0b0806d0182035421e83c502c900b605f814f0e9e05840368087010a02240288b47169e06f4141802d12aa2d440858059073a19345a54059810e02143ca8b491742062c2874051829e02fc02883791d8a0a6c0bc840a80a3153c0d280bf029e1d3c0b0862d0b2201b404280f90eaa26bc2e6805b00a20abc12c837b028a33a41b8816f06620164364416f86e2190411140f98e9e0584316859108a203e4762837b0b4618f46d1416180da022c042808908ca2d6c372828306f20b6c5b68b79197205820a7c0bf011602140b7814f033e0d745b2419f8a76053c0458085017e2ddc0448b5b0dca0de45b68a8f03f2067c3a083890e7105e6042808906ba2d620b7c16f0a1e10e20b7c50f017e021404586e501122d6c1bc8b6d03462a3c042808b01122d6c3d2854116f205863268b76829f08e421d83d10f2a2a3c0b08179029d02fe0558087011602fc32a85950b6205bc3b38e230ec505be0b78087011606cc3bf8dff001d06ce04580851c821c843b7416f810e05bc3c940bf833602ac0cf877f0a6e02fa0cfc08b1c0a1d8c3ac876a8337021c045879b1c461e1a05fc0870ece1e6405f877e82f338143a18787176e1cfa0b7c779172e1e0a0b0c08b01121e64712879a829f022c044870c829738243d485b30d4a1eca08ac115029639043c5414b81a63904395814b0dfe1c0c3b786570896383a0a5ce4100ee144c3b7865d0e9904563bf84c7010e022c294400382d616dc28d85ad0b6e05ac0bc85b3070a0e5c1cd82f90cb2053c0f78cdd13a6000c0758697022a) (q (ReplayFast.packedGroup 6 0xe069800283670fac0d940c98c6e032203ec5cb00f907ae2b6856682cf228c107409f813e059c4a7409f809617c404f81eb041e2ebc69184291d5e3b446a1891707ae12546c941eb8b66079603f80a5129d077e28d85ba82cf048c02288fa82a329340a2c8c7175d04e64b58ec31365042e38e820e8153034c01540978936012a04ac3a3037d0036179800d0b96353404a80d30b6602ac5d78011041e025c7684095953e048c2e58094801b048c2e58a9f001a02564558c290151003600682d3012a24b2006ca9f0246172c006850f0153077c04ac213175e16cc03dce91041d00360458a9f027207942d9812303c2135c185800d00f60e1c5d78011012a02a400d866718ea10ac6a58a3c81531234183804a812b091412a407b953e022c0e8812312a604e40f084d7061601ec006c1c5001901ee0e8812312a604e42d981930022025c1fa82bc80b7292402540458cce01141cc86531dfe0e1c02d898e808b199c0ee402b8b662ebc1078011038200ac2e586670a761dec03d80a91242364c24a8095021600bc01981130089042e0f587d7022e139c27f851b0a9204fc0b3810b073101ee2e58467028a01ea008c5b30b9600ac00880ab116614ec3bd8839028a055c0504011802205440fb8ec312d507e6761898e83ef2ebc00d86671b1105460a88baf0b66083c4d985571d9e012a008cbaf0036199c2638caf147a352c0088d5883df16a410740fb8b661d1c10740a581f6012a04fc0a5129d024e049809e83db0c2c02341e383c60e8a050c3e7014107ae3ce824083c70e1c02d41df83a21d1435741d79342267c24b896a8387172432c805281430fbc050419b972e06fa0c1cc6318ba147c5f1414d8306012a081cec90f8d02be0578102825f02bc0974145815e174a095c0af04e104a60578590824f02bc1d64123815e234a08ac0af1b9504260578108821702bc67c40db815e082a04ac0af0c0d022e0578608810f02bc6974053815e192a023c0af0c5500c669f81f6804702bc2a98046803700c42da801b0046014c04389ca80a7006c01189c50062014c2d789c680a7163c025401b80a60254085816b0062006c06d80ad009604544bd815b011612740018a7c8117042c06d843f006202b41b680030115045629d810b01b610fc056804b0062126c297836d00060f3a085c05303ce036c018804b0b5e209c3b9811481f30c9402540db80a600c406d807703ce145a06dc0af0062195c02980950986006c2c888b312c228b440684b102b609ac1b68bbe812b036c01885af012a16dc545807709fe012c5618a78812b02bc01880db0b6e16d403b84ff0cae034c0258095150a24bc07c8cab146634d453e40f9980e232a04ac0db006216d41ab80d300a62b9c04a84c30f02013204ac04b15ce025401885b514ed036e01180310b6e272c09189c715ce270a011c02301a6036c085892881b7034c01180310b6e24bc06d85db01f1036e011803101f208b401180db11ca00c42db892f06b62bdc0188637070e1c1206dc0d30046021c49783890f2e1622052c5d90b11008e76180310b6e00c401180a501b60d74095804b006229f429d81f90a0e31f4289863514ad036e01180a5025604a41d282e30e5e084c02580db028a33dc0938030828b014c1eb83dd07be289c2cb88be81b7176c76483df01b504a6018835d00a6144c308853b07ae16bc0258ec914f207f409440a5806202942db8982814b00c40528ae712f504ae76180310b6a04ac4be4023828a008c1cf814d00620e7c56f810b01d905364bd814d05fe34020a2c407004700c408a80230e8e1f0a011c8290062014c1458145101a2a3c41582a1004620920a2c0af0f8600c40a28655132d0516414882b0bb23abc025412b82160c2c541812310822a02091c5af0061042e2da8030810f16dc018405b84a618e418583488063012c0188a3500b6021c543405d87ba012a02dc5b3152600c451a804b093a16a4095403180a6051454981230f1a005c2d980310b46042c02e805b05ed042e05785a3015617241fd887f038601cc0e285d302ad00c600b85c9015601f40198031003e26bc30784ad095e3b140d1810b037a066c0f0865f0742134a0e1c5a301420fea0a2c145150e014c1508016837716a40258619039505e667b804a828b014c0e180231521048e057859100a504661ed804a817f140c02540b787be012a043c3dd1da22a42029c0530b6e0462029c145139a29fc08c85b301a621cc0a28a8715220e8c1c380bf05720b7c4988053119a086405b81bb023a0c2c043833106d1014e0698873028a0e8c1c389310aae1e24145805304f6170470086bf071a1934143854d033206b40d7812309f104660bc8119028a3b0c4e141798232075c0a28ec3139616bc57389c68233075c0bc8119028a034c47289511306260461183a3074a22741c382df00a609ec6f580a480a70df41c082fd0332014c18b41d7823205144e68ec3130905e608c8853028a3b0c42e4119823205e4439863703ae0c2c2bd41798232077c1c3879710e104660ef8145023227340f183870f2e272208cc30b023229fc31b81ea823307b40ef814506160e8c1c3838d07160dfc1be819904f6078c3c48a910bb217040d680bf0aba157c091811905ce177c0bc41e386160dfc5ee863703c507b60a280d311e624c431b830b03d7) (ReplayFast.packedGroup 6 0x1565768031800201dc27285af06a201440ff802f811604b2012c52f1311007e18680b1006100462d78000801b323464d8217163d002e2db80018036000400885370bf9000600085371406002c5d78d890b4a08f2000c00b0b52000400581cb0406033427f820c8017016c006805d0022002c0698079013e007c042801b175e174400080250ac2083c2ab875118922682012cbaf00b2084c017807b0002174406783ed00aa08ec1e980250a3606cc09f40858002002c02c8079003e034c04f828b085233a404283b9099615fc290836f0036045c0c7817b0a6e26d40438aef0ac1021e5d7820f010e148c10d811a810b10a4000800b002201e400f85d1019e2ebc069809f010a10f400d8537012a15841078e0104f608ac09386c2812b000402c8213005e33443eb80870f9238a4098851a810f2ebc000820f0aae2dd429140858ba2310a00fc01f175d01e600580d303ba07bc000807f11ae08642028beb0ae20f5c08b861309da006c314853707650176483800a803f002c00885a9041e0524768805d003d016e107801100f2235c07f805a80f30044069874703c9007e02d8a3c802316b4005c1cb175e1784005400181a608c40428001003e0164008800f10fa2d0c4c740018002021c46b400180b200045d78079118e21f203cc0950432083c00080990be204942d48078813300040dd800e812b000404a8145001d025602c8ae90129021e02c831511860eec724400180b2000404281c305d9000604282ed024602cc069808704620dac069808505da048c08f800101361eac04c408785da16b405181cb02ce021a051c5b305d9021e04282ed0b66083c0698087124a048c4618219014614545ff408781460bb42d98241041d02160438059010a29d40838aff04890216054808501a601644308244810b021c02c80850192308c42640c981a602a41168125048902a65d7808708d202140df8a8911850256689887c810f02540bc8087012b003406988c301f62492043c5b3016e083a039c1b500e6006a03ecafb174605b45bf4051843e03bc5c3404988be179c02b81b700360fe429d83c3008101160c1821506190096674802508c10106039830d043e00c66368be50a3e319a015c5af0afa18dc01586250c4e04ba015c30b04b603241ae8637008e021c6bf83450e6e076c1108354804b00c4258401f920e05640918e4b06022ebc13d80510215004629780a30a95003600d800d010a02a4022400d808a0214006801f06160df413d801100fa083c5d7802503321c742f1843f0516012406c886b0efa003c0158095035e0e34020849919850366042800d003e0c2c1be827b00fa083c5d7802503321c7445d8e6c8093066c4ea4045810a003400f830b06fa09ec0128199175e137402289b2803f034c00f402b835a21aa00fc0250332004404f801f009207e429687a6803f027c03e820f175e155c042802b003d00965d78085001a01f4107865f1de60e0404f827b01b200ac01240d9810a0044006865f1de6027c1bf82fd063201260248ec310c102165d780d900fa083c2ab808517de006a06ccbaf0ade08dc0e581e313c901f62d9807c80f32ebc0e580d900f20a440d840ff91be082c46b40db96ce2f9c0d58b8881572efc63b817119b62c22017c02f0225028606d82788123317c58480b118d1023e245843680f317846be8a2f0ca101a600785371cd901660088016803f131c00f842b0a4601a4295898e804b155c700842b189225aa00fc06912d5004600d801f002201e41078baf004a048c0068ef300b210ac09c40598aae2bd2012cbaf003e00945538a4d085601e41078557174a2fba00fc025002204a400f865b0f6a0282012c0110be200942e881290cb60ed404880a0804b01e41078baf0bb200943a58a3c804b2ebc24b80fe8023009402c808f004a0bc40088aa700f2083c7628391175d023e01280110cb6070402cc143147900960088079041e0164069809f175e155c0a881290cb601e4107801100b2034c04f8baf0aae054405585d1011e0a14012812702ad023e03c820f0332004402c80d3013e2ebc2ab8151011e07140dc852d1cda29d20e2c1e703bd054662481d680b3050c008808f00b20544094865b1c96079c13681de80b300440cc8079041e07145d78059037229d202cc1f700b1071629681c48023066400f8143147a14b400881c59cda28aa008c0d30021050e3018bae814302ac00f80d3025217440de81e9076a079c1d784c902ae0dfc292831301421e3a06ccbaf03960c046be40798b6601e403ec65b0a6101e603c85b30b020c045d7855b098a1242039c23918e1007e0e080ab0caa1964006807d0042050400f80d90286197c4d781a3095d007e0e08655001a050432c802100e602ac03e81e1038a1dec4de8313003e205c4d741e18382196401080ab00fa0a842e8868d107203540d181bd03c20cca0fcc1f913a901ce0e0865500e600aa122c0bf1a2107ae0f58568848302dc67a423d8bb2293211ccc790a3e2f9a11aca951c6a275a0eec52f03b908b6116801a846301fc1728ccc845b01fc0fe8e2e8097109c02542298802012a112c4130095088e251804a843f106c0254217883a012a10ac42100950846288804a841712840254209882a012a103c42500950816285804a8407100c02541fd8a0e012a0fbc50d0095))) (q (q (ReplayFast.packedGroup 6 0x1fca02ec6470001015e00188ac808f1904000403f8a26000201ec371000100d600183d88057000c6e840298002011c01a806b0052017c0158090805300d4358800100e630f402b803d00120adc01a804700ba144c01485af045e103c6e28c5f08d631e401f819d00ba011c0e4806080d700d4137800100e601ac01a804700ba144c06986410b5e16d420780f90b322b640e0890e80e709a401a406b800611ac61e806b09ae3152035c057007a002415b806500ba011c014806b02c2010c030406b80ba011c0e3806183022efa02bc05d008e064c2de403d84b600d600085b70002011c02e85130b5e16d401a818706a2018463d40358002000c01a823f00be01745fe8b09007a09e402b8c71008e144c63480f9078206040c680f500d62efc5c481f3000a3152030c06f18bd017e02e8193008d015e023805d17fa00d40fd823f0022015c0c9827880af0004001804700ba33a46348513005216d413a8b0901f2179c1fa8b67087e09746ee828b0cde076436b805f18f500d6004826500022ff4023805d0a2600a458480610c7e097c2d785b5187a16f44ec866f0ce21b7c33d807318d203e409e83f515b210fc06f8b67011a015c2f3803501a231c41dc83c908ea10bc0f68191194a0a62039ce7119d2043c0958c7b18e2093c0ca8339057637f45df81c718a9017600085af0002017402a85b700e601dc63d835118be16d40374077891e17b2039c0d7081d01be04980b7071d01766348c77042e2c24023817d09ea2efa023c00100ba31dc008804718d2085c1048b0918be3bac03a827516ce16dc132826f059e30f40048bfd043a31ea023c011008d01ae0008da1161206a401486410b6a0fd421f806b00de2d9a035c45f00a50176008804718d213fc01482030aa220c202cc1c103d5011e0148dc50dd500a6069816b00b200a40ff80ab008e33a40488505089a000431f85770211011e001802900b207fc0b581f10a1e331c0394029800600040e78059161205ac0bb81631b2e2e240148111061e18dc0b9804718ee3c340f882a501d9016e132800880b3000c000816b12a607440e98c790b6e16bc0a385c280ab0d44130404b800607c2018c003037e3b0c4b981d512bd00661ad8000800700041b68001000600c4007807709fe0114000802f0006002c018800f0022006432b8a6d14ce352c60383871c0e2302018c00100ee13fc25f8ccd000201dc27f84d900620064001839f001e049442f401f803e006a024c4ff0481010605b8ec8806300040f380030399009e101875e8033002c000801900ee13fc069807f005e01144a040198016034c03f80a50002034c001806b1245005656e821f170d000e000836d000200540138003003202d422f81548047010400d40198002000c00a80270cae133c0744003800201dc00a801106a2009c28986570006048c00c84cf0a6225fc7038cdd1b4216340e884390036069c0204019800201dc28980270ac9000e00080770a26000c013800b0ac9000e00c80230092000403b8513000616dc3e540038002009c0568003114a235444b81751095008e00080190b5e01242da8001002a0f5c03b851309fe008c3e387c50406082c0254023800201dc00a84e5004e02b42898023119e224c4508175108d008e1eb80231d922342011c20b1b2e057a00cc00102b200042da80010062000c03b80ad002a16bc1a880270a26008c02a80590032251c101815b1b2e2ef202cc059132a05d444040599b7a2fac08e885880ab01fc4c68dbd1531008e0008077006218fc05680150b5e0d4427284e1004e13fc1cf805510be082c634802317fa080c424405580aa04745c48b8717d6082c351405580fe01161058550806300042db8001002a00c41f680770a2602b403185af07ae011400080770a2600541eb80ad00c60fb4202805b105d0116202883a8063000403b8513004e16bc00a84e509c20e9c6d0800b017200c431f85b5015e27a412b8279148e036a018c7b90f762b9c3db402f8b6a000200ac00100ee144c01782750c8a009c32b8015076d00be0008077004e144c2db8565000216bc03b8645004e02b4289810501f1009e000865700ee191470785af005e144c2db81e9006202f477586b904ea09bc1328083026a04dc26580270036090c356812909820de42588001055214ec03b8645073e02240048045011e0154162805d00b214dc631405d977a31a461d819f18d9016629d82250a6e31e202acc6518f6089463740458926089c2ea8a39117100c600086570b6e00c409484b0803f007c0c14031800201dc01786450b5e16dc0f48031003603e4206825101f233a40da804500e5012600080770a2604da018ccbd1b8a03e2017c00102aa00042db80010af216bc03b863f0c8a13841eb80ad0a2607a409b80751b2e00bc031803100920bc412f83ab00aa0164417883b00b72b9c41b40598432040a02ac3370fce391c3f44031800201dc27285790b5e18fc32284e10cae008c1538e0700b606f2017c00100ee144c322865709ca04dc6cb81e900ea15e42d783510c7e138402a8031005e2b74582805900fa008c703805b86ee04ba02cc00100ee18fc322821300920eac12f86c5001208a400240498002195c05082d6805f000403b84e50cae383c0de8967005e012202ac00115da01545dd80b1042a2ef45df85af09f9) (ReplayFast.packedGroup 6 0x5e0428000802b1c7c000401380020214009818b0169004e000818b015e000466d818b003600d4006400f807a0002004c019000100160e088a080030044005800f002e00a410f801f06a2019c004800f005e004c00b801f06a214ec0148473000a000410f8bbd01ca00fc0b5832b18da072401280150dc606745f282c106f230b200ac13d15b200a410f807101a600dc01d803907f61bdc00a8b6301c6008a012c02908e6039410f816b000a0d64629825b058e02ec5fd401f800a01c404180f9061604aa00bc0010012003c023800b02d613f42588017004e009400f4027896210fc01c80dd1bba19c433d809d035202a200fcb6101622d8a00bc001008e04b4029401380020604004400f8a7600040048013001e2c340c08e710465004e00b826f00122c34587802f0026060400040178002002400b825f0302007a012c45d00a5007e0028083114d005e0028001001205ac1958017161e31046408c03030a063c5e28b8f02ba1a6c692832700b5005e0178005001e2c3413c8013067a1934580401380160004004803f15da004c0378b0280270d4427b8b04801f00240c98000801300bc00280d301260132002c001000a06046cb8005805e002c0048011000213fc0078013000a090400f8b9d1531004e007800109fe14bc01380251c6a2642007c00109fe003c022824100f5003e01280788013002c004807f001e000427f852f008a3bfc4bb400980220004069803f0012018c0058017008e00ac00980b30e8e00b2009c02b002638d45ce883280571fac3f48ae70fc9004e02f807315ce01aa004c001007e0044069808d0056103c0198009089a336c07c40098052000401f808d081e012c0d4803500a2002c05180431dd6368400980090e51010e5c6834b0c9a2c3a019c001007e002c052402d83821f1a012c0490001007e1208986802f000401f86fa801308945de8b6318da071c07086f908e2099433c802d0011004e628822518a5001e2aa8ae51d9212541eb8bc907fe0532002c2411529000e03f894309d1000600d8001000a001c04a800b005e000c04380170c92004c00f81991ab201a200fc083089e0c2c08a4013812a03140098165005232e423f84810a4a029c76f801e802f00140038003005e002c25883f50052004e0098153040e2c0a009cc61042a2c2a003c08304ca1a244534005800a0f5c00080950016001c23f84b11072005a003c00500020254001802f0022002c0148013000e0f2c05c40138006001401281530002026c01780110026028462b40258232025c0074013816e00c2003c3d700da1182002c00301323184000809b18ae035c008802f00062b6412b80090586019409e808d02d611ac06a800b06a205a46358bc10e02071c02186b702c214ec111860b090a00a2001c0030002002c00280870c92023404a8e130112004c014800704ca1a242cf4013819611fc25880130296092c26684cb0342005a003c14f043e2c2a002c0010a860014003808d02760252003c19701190016000809b0196336c09981410129000e0038003000a081c0a9801100aa000423580c518b62c1403a8cdb04ea09940b5817d170e13a461d80090b3e2ef407e80e7056e026c0b781c718a5001e0018005040e004402a80010656026c2a18bbd160a09944ba40058052006c0058cb90022015429b8c6c8007004402a8c6a8003002c433800102d60044014802502fa062413a826f04ca000c61f8b8b01ce103c5e080290022002c0038c6b1b5e120c2378c570e020afc61840038052004401280010312000c324805d0c4213a404c4003829e00440128265001200040c4817d02d6002c0018daf0906001405e8c2d177a1a645c340058022103a001c14f02a600440128265001209bc13a8001031205f404080f102d600bc001803300aa35cc2088b8518a22eec5fc83b9000900ce05e82c3017a2ef46378b8718760cb40e38473017d000e42880030556005a012c0251616085410f8c610a7e31aa012c153040e053c581853f16090006008800b01a6103c061808f014602ac66384790122031c0e881cf000200cc12b870118fa160c012409181220322047ccc701860044207808f01e20326006801a811f331c00d800d00ea1f64277400d8a6e0032015c08f0055030e0058866817f039c0d240bd98a6053c62b403380660534137802f029a09dc01482650016064405c8007029e316a05cc191044a054c0378c92813302fc0fe800e806700bc56c400d801a00cc58d814f164100ce103821f1921007607b80f100660314204814d003a00bc1fc80eb0132192423280c50539026607b80f100660314204814d003a00bc1fc8087017202f404380c3009600f402e8623013102f601980c5081203c407b814d003a00bc09483f88173004407880f5194a080413c803d016b04a40254003800607ca059c003046902be001824c815b000c6f740ab80061e82000c0f3000102a60018526814b000c39d40a38006051a050c00302fd027e00185ea8137000c26b4099800615d204ac0031851024e0018ade8123000c4a9402180060082047c00307a90236001850e8117000c48e40898c220002043ced7000102163218000810718dc000407f800606fa03ec003136101ee00189da80f3000c4e74077800607d2039c0030fe901ae00187ee80c3000c47c405f8006)) (q (ReplayFast.packedGroup 4 0xa002c00d12e5000e006807f000208b4008800f0e06017a000c00d005e0024116801700160004001899512ee155405b8ea91bbe25a40e088a4800700040058017005e08b4002800300f636f40e08056800b003411680050002002c01780070e06299a003c00d0002002c2aa800300fe3aa403e400380062e62002c0010016004a000c00500020072002c00d0002005c0178009001e08b4027881904323b2402c87c080030004002800d00fe00bc004858100620062002c01b11fe08b2000c0150002001c1168003005e005c00f8a8900122e64002401f801a1c0c03f401b8016006c10880130036084400ec02f0012003c020809f15ed004e004800f00261faa00dc00d0016043200ccb9d12e1004e7618072801b008400a8013002a13bc2748019003a052c00d80c50182151400584b10002005400880550019006600a84e90c52003c00c808b034601da00cc01509d218a40078019015a0dfa00cc01509d213345be40138022015400940038012000c2f085db00162672001c0d30032000c2ed800b00c1006600180d3001e018c1c4815b040a080c19740039d8600644448015097a000c00c85db016e008c108801e8047137c090801f801e002c03940198bb60064017800b00f5006617f85db001600bc00783891a0220ea000c2770001) (ReplayFast.packedGroup 1 0x34c0178011000e000400180091d860012003c009001e08b40008007106e17e44c84007801e08b400080b7000e04043f440079d86))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24000 : (runProg 6 (evenMask 217) (s24000,get4 s24000 0) p24000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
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
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h80 h84 h93 h94 h100 h107 h109 h110 h112 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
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
  have u191 := (R Z3882 u208 208)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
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
  have u60 := (R (R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s24000 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4843 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5680 u100 100) u109 109) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u43 Z1767 43),(R Z7528 u28 28),(R u43 Z1767 43),(R u43 Z1767 43)⟩,(R u116 Z2910 116)⟩,⟨⟨(R u84 Z181 84),Z5044,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1049 u29 29),(R Z5823 u109 109),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2010 71),(R Z7767 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3380⟩,⟨⟨(R u1 Z396 1),(R (R Z5356 u100 100) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u57 Z1245 57),(R Z6839 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u43 Z2243 43),(R Z4022 u112 112)⟩,⟨⟨(R u80 Z579 80),(R (R Z5484 u109 109) u117 117),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z7097 u28 28),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,Z2613,(R (R Z4624 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4866 u60 60),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z891 84),(R (R Z5702 u100 100) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1831,Z7613,Z1831,Z1831⟩,(R u121 Z2956 121)⟩,⟨⟨Z287,Z5216,Z287,Z287⟩,⟨Z1108,(R (R Z5845 u60 60) u112 112),Z1108,Z1108⟩,Z2047,Z3445⟩,⟨⟨Z456,(R Z5378 u117 117),Z456,Z456⟩,⟨(R Z1336 u94 94),Z6878,(R Z1336 u94 94),(R Z1336 u94 94)⟩,Z2313,(R Z4267 u100 100)⟩,⟨⟨Z626,(R Z5506 u60 60),Z626,Z626⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z7181,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,Z2659,(R (R Z4667 u60 60) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4898 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z932,(R Z5741 u60 60),Z932,Z932⟩,⟨Z1925,(R Z7696 u28 28),Z1925,Z1925⟩,(R u116 Z3114 116)⟩,⟨⟨(R u71 Z320 71),Z5274,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R Z6194 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u57 Z2089 57),Z3545⟩,⟨⟨Z482,Z5405,Z482,Z482⟩,⟨Z1389,Z6910,Z1389,Z1389⟩,(R (R (R Z2451 u109 109) u112 112) u127 127),(R Z4443 u112 112)⟩,⟨⟨(R u7 Z716 7),(R Z5615 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R Z7253 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4774⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4989 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1004 84),(R Z5771 u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1971 u110 110),(R Z7744 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3319⟩,⟨⟨(R u7 Z338 7),(R Z5315 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1191,Z6741,Z1191,Z1191⟩,Z2164,Z3663⟩,⟨⟨Z540,(R Z5456 u109 109),Z540,Z540⟩,⟨Z1432,(R Z6993 u28 28),Z1432,Z1432⟩,(R u121 Z2535 121),(R Z4522 u109 109)⟩,⟨⟨(R u80 Z785 80),(R Z5647 u117 117),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨Z1729,Z7346,Z1729,Z1729⟩,(R u63 Z2836 63),Z4803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4847 u60 60) u100 100),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5685 u60 60) u100 100) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1813 u100 100) u107 107),Z7548,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u116 Z2921 116)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5051 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z5828 u109 109) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2018 71),Z7811,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3386⟩,⟨⟨(R u65 Z421 65),(R Z5360 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),(R Z6843 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u43 Z2249 43),Z4059⟩,⟨⟨(R u80 Z583 80),(R Z5489 u112 112),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u63 Z1560 63),(R Z7132 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u116 Z2640 116),(R (R Z4641 u60 60) u109 109)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4879 u109 109) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z897,Z5712,Z897,Z897⟩,⟨Z1871,Z7636,Z1871,Z1871⟩,(R u121 Z2963 121)⟩,⟨⟨Z292,(R Z5235 u100 100),Z292,Z292⟩,⟨(R Z1123 u94 94),(R Z5853 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2054,Z3491⟩,⟨⟨Z462,(R Z5391 u109 109),Z462,Z462⟩,⟨(R Z1340 u94 94),Z6888,(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z4282 u109 109)⟩,⟨⟨Z652,(R (R Z5596 u60 60) u100 100),Z652,Z652⟩,⟨(R u80 Z1638 80),Z7211,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u116 (R u84 Z2696 84) 116),(R Z4687 u60 60)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4932,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z942 u20 20),(R Z5747 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7714,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z325 71),(R (R Z5288 u109 109) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R Z6542 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u57 Z2102 57),Z3611⟩,⟨⟨Z486,(R Z5410 u60 60),Z486,Z486⟩,⟨Z1393,(R Z6922 u28 28),Z1393,Z1393⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z4474 u100 100)⟩,⟨⟨(R u7 Z723 7),(R (R Z5628 u109 109) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),Z7265,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2812 126),(R Z4780 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5016,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5777 u60 60),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1976 u110 110),(R Z7749 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3324⟩,⟨⟨(R u71 Z361 71),Z5321,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1203 u20 20),Z6751,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R Z2185 u110 110),Z3691⟩,⟨⟨(R Z545 u107 107),Z5461,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1436,(R Z6997 u28 28),Z1436,Z1436⟩,(R u121 Z2548 121),Z4531⟩,⟨⟨(R u80 Z798 80),(R (R Z5655 u100 100) u109 109),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1744,(R Z7491 u28 28),Z1744,Z1744⟩,(R (R Z2873 u117 117) u127 127),Z4808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4853,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z859,(R (R Z5690 u100 100) u112 112),Z859,Z859⟩,⟨(R Z1817 u107 107),(R Z7588 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2928⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5196 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R (R (R Z5833 u60 60) u109 109) u117 117),Z1082,Z1082⟩,⟨(R u71 Z2023 71),Z7827,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3417⟩,⟨⟨(R u65 Z428 65),Z5368,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6856,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2257,Z4099⟩,⟨⟨Z588,Z5494,Z588,Z588⟩,⟨(R Z1574 u29 29),Z7145,(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R u116 Z2646 116),(R Z4650 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4884 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z903 84),(R (R Z5728 u109 109) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1895,(R Z7648 u28 28),Z1895,Z1895⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z296,(R Z5248 u100 100),Z296,Z296⟩,⟨(R Z1128 u94 94),(R (R Z5858 u60 60) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R (R Z2077 u100 100) u112 112),Z3501⟩,⟨⟨Z470,(R (R Z5395 u60 60) u109 109),Z470,Z470⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z6892,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,(R u43 Z2408 43),(R Z4299 u117 117)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5605,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u80 Z1649 80),Z7223,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u116 Z2703 116),(R Z4722 u60 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4950 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z950 84),(R Z5762 u109 109),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1951,(R Z7733 u28 28),Z1951,Z1951⟩,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z329 71),(R Z5293 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),Z6614,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2136,Z3637⟩,⟨⟨Z490,(R Z5435 u109 109),Z490,Z490⟩,⟨Z1424,Z6931,Z1424,Z1424⟩,(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R Z4490 u100 100)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5634 u112 112) u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1703 65),Z7273,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2818 126),Z4789⟩⟩,⟨⟨⟨Z141,(R (R Z5032 u109 109) u117 117),Z141,Z141⟩,⟨(R u84 Z1013 84),(R Z5783 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1986 7),(R Z7754 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3352⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5340 u100 100),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u84 Z1219 84),Z6757,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u43 Z2194 43),Z3824⟩,⟨⟨Z555,Z5467,Z555,Z555⟩,⟨(R u84 Z1440 84),Z7017,(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z4561 u112 112)⟩,⟨⟨(R (R u80 Z807 80) u112 112),(R (R Z5659 u100 100) u117 117),(R (R u80 Z807 80) u112 112),(R (R u80 Z807 80) u112 112)⟩,⟨Z1757,(R Z7512 u28 28),Z1757,Z1757⟩,Z2878,Z4832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4862,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z882,(R (R Z5696 u60 60) u100 100),Z882,Z882⟩,⟨Z1823,(R Z7592 u28 28),Z1823,Z1823⟩,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨Z267,(R Z5206 u60 60),Z267,Z267⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5840 u112 112),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2036,Z7837,Z2036,Z2036⟩,Z3427⟩,⟨⟨Z446,(R Z5374 u109 109),Z446,Z446⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6865,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R (R Z2292 u100 100) u107 107),(R Z4205 u100 100)⟩,⟨⟨Z599,(R Z5499 u117 117),Z599,Z599⟩,⟨(R u93 Z1590 93),Z7154,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2652,(R (R Z4659 u112 112) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4890 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z907,(R (R Z5734 u112 112) u117 117),Z907,Z907⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z7689 u28 28),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z312 7),(R Z5261 u112 112),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1137 7),(R (R Z5869 u60 60) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2081 u100 100) u112 112),Z3517⟩,⟨⟨Z478,(R Z5400 u112 112),Z478,Z478⟩,⟨Z1378,Z6896,Z1378,Z1378⟩,(R u63 (R u43 Z2418 43) 63),(R Z4343 u112 112)⟩,⟨⟨Z683,Z5611,Z683,Z683⟩,⟨Z1659,(R Z7248 u28 28),Z1659,Z1659⟩,(R u116 (R Z2713 u100 100) 116),Z4746⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4963,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z998 84),(R (R Z5766 u60 60) u109 109),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1962,(R Z7740 u28 28),Z1962,Z1962⟩,(R u126 Z3305 126)⟩,⟨⟨(R u71 Z333 71),Z5304,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1174 71),Z6714,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3645⟩,⟨⟨Z499,(R Z5449 u100 100),Z499,Z499⟩,⟨(R u84 Z1428 84),(R Z6972 u28 28),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u57 Z2515 57),(R (R Z4499 u100 100) u117 117)⟩,⟨⟨(R u71 Z746 71),(R Z5639 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1718,Z7289,Z1718,Z1718⟩,(R u63 Z2827 63),(R Z4795 u117 117)⟩⟩,⟨⟨⟨Z163,(R (R Z5038 u112 112) u117 117),Z163,Z163⟩,⟨(R u84 Z1017 84),(R (R Z5818 u109 109) u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1993 7),(R Z7760 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3372⟩,⟨⟨(R u71 Z370 71),Z5349,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1226 84),(R Z6769 u28 28),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R (R (R u43 Z2210 43) u59 59) u171 171),Z3915⟩,⟨⟨Z574,(R Z5471 u60 60),Z574,Z574⟩,⟨(R u93 Z1487 93),Z7026,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u116 Z2598 116),Z4567⟩,⟨⟨Z811,(R Z5667 u100 100),Z811,Z811⟩,⟨(R Z1761 u100 100),(R Z7523 u28 28),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z4838 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4844 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R (R Z5681 u100 100) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u43 Z1773 43),(R Z7530 u28 28),(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R u116 Z2916 116)⟩,⟨⟨(R Z189 u100 100),(R Z5047 u117 117),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u93 Z1051 93),(R (R Z5824 u109 109) u117 117),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2012 71),Z7798,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3382⟩,⟨⟨(R u1 Z398 1),(R Z5357 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),(R Z6840 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u43 Z2244 43),Z4038⟩,⟨⟨Z580,(R Z5485 u109 109),Z580,Z580⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z7128 u28 28),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,Z2632,(R Z4627 u109 109)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4876 u109 109) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z892 84),(R (R (R Z5703 u60 60) u100 100) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1833,Z7614,Z1833,Z1833⟩,(R u121 Z2957 121)⟩,⟨⟨Z288,(R Z5218 u117 117),Z288,Z288⟩,⟨Z1114,(R (R Z5847 u112 112) u117 117),Z1114,Z1114⟩,Z2048,Z3446⟩,⟨⟨Z457,Z5379,Z457,Z457⟩,⟨(R Z1337 u94 94),Z6884,(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z4270⟩,⟨⟨(R u93 Z628 93),(R Z5588 u100 100),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z7205 u28 28),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,Z2665,Z4674⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4899 u60 60) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z935,(R Z5743 u117 117),Z935,Z935⟩,⟨Z1928,Z7698,Z1928,Z1928⟩,(R u116 Z3115 116)⟩,⟨⟨(R u71 Z321 71),(R Z5275 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),Z6202,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u57 Z2091 57),Z3546⟩,⟨⟨Z483,(R Z5406 u60 60),Z483,Z483⟩,⟨Z1390,Z6912,Z1390,Z1390⟩,(R (R (R Z2452 u107 107) u112 112) u127 127),Z4459⟩,⟨⟨(R u7 Z719 7),(R (R Z5625 u109 109) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),(R Z7254 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z4776 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4996 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5772 u60 60) u112 112),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1972 u110 110),(R Z7745 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3320⟩,⟨⟨(R u7 Z340 7),Z5317,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1197,Z6743,Z1197,Z1197⟩,Z2171,Z3666⟩,⟨⟨(R Z541 u107 107),(R Z5457 u112 112),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1433,(R Z6994 u28 28),Z1433,Z1433⟩,(R u121 Z2541 121),(R Z4523 u109 109)⟩,⟨⟨(R u80 Z790 80),(R (R Z5648 u60 60) u117 117),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1734,(R Z7354 u28 28),Z1734,Z1734⟩,(R u63 Z2840 63),(R Z4805 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4849,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),(R (R Z5687 u100 100) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1814 u100 100),(R Z7568 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u116 Z2922 116)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5052 u60 60) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R Z5829 u109 109),Z1076,Z1076⟩,⟨(R u71 Z2019 71),Z7823,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3388⟩,⟨⟨(R u65 Z422 65),(R (R Z5361 u60 60) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z6844 u28 28),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R u43 Z2251 43),Z4071⟩,⟨⟨(R u80 Z584 80),(R (R Z5490 u112 112) u117 117),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u63 Z1562 63),(R Z7133 u28 28),(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R u116 Z2642 116),(R (R Z4643 u60 60) u109 109)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4880 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z899,(R Z5715 u60 60),Z899,Z899⟩,⟨Z1879,(R Z7644 u28 28),Z1879,Z1879⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z293,(R Z5243 u117 117),Z293,Z293⟩,⟨(R Z1124 u94 94),Z5854,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2055,Z3495⟩,⟨⟨Z464,(R Z5392 u109 109),Z464,Z464⟩,⟨Z1341,Z6889,Z1341,Z1341⟩,(R u43 Z2402 43),(R Z4283 u109 109)⟩,⟨⟨Z657,(R Z5601 u112 112),Z657,Z657⟩,⟨(R u80 Z1640 80),(R Z7217 u28 28),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u116 Z2697 116),Z4698⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4934,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z945 84),(R (R Z5748 u60 60) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7727,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R u71 Z326 71),(R Z5289 u109 109),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R Z6550 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 Z2117 121),Z3613⟩,⟨⟨Z487,(R Z5412 u117 117),Z487,Z487⟩,⟨Z1421,Z6923,Z1421,Z1421⟩,(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R Z4482 u100 100) u109 109)⟩,⟨⟨(R u7 Z725 7),(R Z5629 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),Z7267,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2813 126),Z4781⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5019 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1010 84),(R Z5779 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1977,(R Z7750 u28 28),Z1977,Z1977⟩,Z3325⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5323 u117 117),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1205 u20 20),Z6753,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2186,Z3696⟩,⟨⟨Z546,(R Z5462 u60 60),Z546,Z546⟩,⟨(R u84 Z1437 84),(R Z7000 u28 28),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R Z2556 u117 117),(R Z4539 u117 117)⟩,⟨⟨(R u80 Z801 80),(R (R Z5656 u100 100) u112 112),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1746,Z7494,Z1746,Z1746⟩,(R (R Z2875 u117 117) u127 127),Z4810⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4854,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,(R (R (R Z5691 u60 60) u100 100) u112 112),Z864,Z864⟩,⟨Z1819,(R Z7589 u28 28),Z1819,Z1819⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5202,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R (R Z5835 u60 60) u109 109),Z1088,Z1088⟩,⟨Z2024,Z7829,Z2024,Z2024⟩,Z3418⟩,⟨⟨(R u65 Z431 65),(R Z5369 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6858,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,Z2284,(R Z4107 u117 117)⟩,⟨⟨(R u80 Z590 80),(R Z5495 u117 117),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u93 Z1580 93),Z7148,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u116 Z2647 116),(R Z4651 u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4886 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z904 84),(R Z5729 u109 109),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1898,(R Z7651 u28 28),Z1898,Z1898⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z297,(R (R Z5250 u100 100) u109 109),Z297,Z297⟩,⟨Z1129,(R Z5860 u60 60),Z1129,Z1129⟩,(R (R Z2078 u100 100) u112 112),Z3503⟩,⟨⟨Z472,(R Z5397 u112 112),Z472,Z472⟩,⟨Z1372,Z6893,Z1372,Z1372⟩,(R u63 Z2409 63),Z4303⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R Z5606 u60 60),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u80 Z1651 80),Z7241,(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u116 (R u84 Z2705 84) 116),(R Z4723 u60 60)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4958 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z952 84),(R Z5763 u109 109),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1954,(R Z7734 u28 28),Z1954,Z1954⟩,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z330 71),(R (R Z5294 u112 112) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),Z6638,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2145,Z3639⟩,⟨⟨Z491,(R Z5436 u112 112),Z491,Z491⟩,⟨(R u84 Z1425 84),(R Z6949 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2507,(R Z4492 u100 100)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5635 u112 112),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1704 65),Z7274,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2821 u117 117),(R Z4792 u112 112)⟩⟩,⟨⟨⟨Z156,(R (R Z5034 u60 60) u109 109),Z156,Z156⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5784 u60 60) u117 117),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u7 Z1987 7),(R Z7755 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3353⟩,⟨⟨(R u71 Z367 71),(R Z5344 u109 109),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1221 84),Z6759,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u43 Z2196 43),Z3854⟩,⟨⟨Z561,Z5468,Z561,Z561⟩,⟨Z1443,Z7018,Z1443,Z1443⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4562 u112 112)⟩,⟨⟨(R (R u80 Z808 80) u112 112),(R (R Z5661 u60 60) u100 100),(R (R u80 Z808 80) u112 112),(R (R u80 Z808 80) u112 112)⟩,⟨Z1758,Z7515,Z1758,Z1758⟩,Z2888,Z4833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,(R (R Z5698 u100 100) u117 117),Z884,Z884⟩,⟨Z1825,(R Z7593 u28 28),Z1825,Z1825⟩,(R u121 Z2951 121)⟩,⟨⟨Z268,(R Z5210 u100 100),Z268,Z268⟩,⟨Z1103,(R (R Z5841 u60 60) u112 112),Z1103,Z1103⟩,⟨Z2041,Z7843,Z2041,Z2041⟩,Z3428⟩,⟨⟨Z450,(R Z5375 u112 112),Z450,Z450⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6866,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R (R (R Z2293 u100 100) u107 107) u112 112),(R Z4206 u100 100)⟩,⟨⟨(R Z620 u29 29),(R Z5501 u60 60),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1591 93),Z7158,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2655,(R Z4663 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4891,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z909,(R Z5735 u112 112),Z909,Z909⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z7690 u28 28),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R u7 Z317 7),Z5263,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),Z5962,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2082 u100 100) u112 112),Z3519⟩,⟨⟨Z479,(R (R Z5401 u60 60) u112 112),Z479,Z479⟩,⟨Z1381,Z6897,Z1381,Z1381⟩,(R (R (R (R Z2448 u107 107) u109 109) u112 112) u127 127),Z4350⟩,⟨⟨(R u80 Z689 80),Z5612,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u1 Z1663 1),(R Z7249 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2731,Z4748⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4964 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5768 u112 112),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1963,(R Z7741 u28 28),Z1963,Z1963⟩,(R (R Z3315 u112 112) u127 127)⟩,⟨⟨Z334,(R Z5305 u60 60),Z334,Z334⟩,⟨(R u71 Z1175 71),(R Z6721 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2160 u58 58) u170 170),Z3649⟩,⟨⟨(R u43 Z503 43),(R (R Z5450 u100 100) u117 117),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R u84 Z1429 84),Z6976,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u57 Z2518 57),(R Z4502 u100 100)⟩,⟨⟨(R u71 Z748 71),Z5640,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1723,Z7291,Z1723,Z1723⟩,(R u63 Z2830 63),Z4796⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5039 u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1023,(R (R (R Z5819 u109 109) u112 112) u117 117),Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R Z7762 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3373⟩,⟨⟨Z387,(R Z5350 u60 60),Z387,Z387⟩,⟨Z1232,(R Z6796 u28 28),Z1232,Z1232⟩,(R (R (R u43 Z2212 43) u59 59) u171 171),(R Z3927 u100 100)⟩,⟨⟨Z576,(R (R Z5481 u109 109) u112 112),Z576,Z576⟩,⟨(R u93 Z1490 93),(R Z7043 u28 28),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u116 Z2599 116),Z4578⟩,⟨⟨(R u1 Z814 1),(R (R Z5668 u100 100) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u100 100),(R Z7524 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z4839 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4845 u100 100) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R (R (R Z5683 u100 100) u109 109) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u43 Z1779 43),Z7532,(R u43 Z1779 43),(R u43 Z1779 43)⟩,(R u116 Z2917 116)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z5048,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1054 93),(R Z5825 u109 109),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2013 71),Z7799,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3384⟩,⟨⟨(R u65 Z415 65),(R Z5358 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z6841 u28 28),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,(R u43 Z2246 43),(R Z4042 u60 60)⟩,⟨⟨Z581,(R (R Z5486 u60 60) u109 109),Z581,Z581⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z7129 u28 28),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R (R (R Z2634 u52 52) u59 59) u179 179),(R Z4631 u109 109)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4877 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z894 84),(R (R Z5705 u60 60) u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1836,Z7627,Z1836,Z1836⟩,(R u121 Z2961 121)⟩,⟨⟨Z289,Z5219,Z289,Z289⟩,⟨Z1118,(R (R (R Z5848 u60 60) u112 112) u117 117),Z1118,Z1118⟩,Z2052,Z3447⟩,⟨⟨Z459,(R Z5380 u60 60),Z459,Z459⟩,⟨Z1338,Z6885,Z1338,Z1338⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z4271⟩,⟨⟨(R u93 Z631 93),(R Z5592 u100 100),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z7208,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,(R u116 Z2693 116),(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4901 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z938 u20 20),Z5744,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1931,Z7701,Z1931,Z1931⟩,(R u116 Z3117 116)⟩,⟨⟨(R u71 Z322 71),(R (R Z5285 u109 109) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R Z6410 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u57 Z2093 57),Z3547⟩,⟨⟨Z484,(R Z5408 u117 117),Z484,Z484⟩,⟨Z1391,Z6913,Z1391,Z1391⟩,(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z4462 u60 60)⟩,⟨⟨(R u7 Z720 7),(R Z5626 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),(R Z7256 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4777 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5000 u60 60) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5774,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1974 u110 110),(R Z7747 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3321⟩,⟨⟨(R u7 Z341 7),(R Z5319 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1198,Z6744,Z1198,Z1198⟩,Z2177,Z3689⟩,⟨⟨(R Z543 u107 107),Z5458,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u84 Z1434 84),(R Z6995 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u121 Z2542 121),(R Z4524 u109 109)⟩,⟨⟨(R u80 Z795 80),(R Z5650 u60 60),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1737,(R Z7355 u28 28),Z1737,Z1737⟩,Z2848,(R Z4806 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4851 u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R (R Z5688 u100 100) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z7578 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u116 Z2923 116)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5054 u60 60),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,(R (R Z5830 u60 60) u109 109),Z1077,Z1077⟩,⟨(R u71 Z2021 71),Z7824,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3413⟩,⟨⟨(R u65 Z424 65),(R Z5365 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),(R Z6845 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2253,(R Z4074 u100 100)⟩,⟨⟨(R u80 Z585 80),(R Z5491 u112 112),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u63 Z1563 63),(R Z7134 u28 28),(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R u116 Z2644 116),(R (R Z4644 u60 60) u109 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4881 u60 60) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z901 84),(R (R Z5725 u109 109) u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1893,(R Z7645 u28 28),Z1893,Z1893⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z294,Z5244,Z294,Z294⟩,⟨(R Z1126 u94 94),(R Z5855 u60 60),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2059,Z3498⟩,⟨⟨Z467,(R (R Z5393 u109 109) u117 117),Z467,Z467⟩,⟨Z1358,Z6890,Z1358,Z1358⟩,(R u63 Z2404 63),Z4291⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),Z5602,(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1641,Z7220,Z1641,Z1641⟩,(R u116 (R u84 Z2699 84) 116),(R Z4711 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4935 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z947 84),(R Z5750 u60 60),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7729,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z327 71),(R (R Z5290 u60 60) u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),(R Z6554 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 Z2119 121),Z3633⟩,⟨⟨Z488,(R (R Z5413 u60 60) u117 117),Z488,Z488⟩,⟨(R u84 Z1422 84),Z6926,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R Z4483 u100 100) u109 109)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5630 u60 60) u109 109),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1700 65),Z7268,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2815 126),(R Z4787 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5029 u109 109) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5780,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u7 Z1981 7),(R Z7751 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3326⟩,⟨⟨(R u71 Z363 71),Z5324,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1207 u20 20),(R Z6754 u28 28),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R Z2187 u110 110),Z3756⟩,⟨⟨Z548,(R Z5465 u109 109),Z548,Z548⟩,⟨(R u84 Z1438 84),Z7003,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2560,Z4543⟩,⟨⟨(R u80 Z805 80),(R Z5657 u100 100),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1755,(R Z7502 u28 28),Z1755,Z1755⟩,(R Z2876 u127 127),(R Z4826 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4856,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z869,(R Z5693 u100 100),Z869,Z869⟩,⟨Z1820,(R Z7590 u28 28),Z1820,Z1820⟩,(R u57 Z2946 57)⟩,⟨⟨Z247,Z5203,Z247,Z247⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5838 u112 112),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2030,Z7831,Z2030,Z2030⟩,Z3422⟩,⟨⟨Z436,Z5370,Z436,Z436⟩,⟨Z1288,Z6859,Z1288,Z1288⟩,(R (R (R Z2289 u100 100) u107 107) u112 112),Z4111⟩,⟨⟨(R u80 Z591 80),Z5496,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R u93 Z1581 93),Z7149,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u116 Z2649 116),(R Z4654 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4887 u60 60) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z905 84),(R (R Z5730 u60 60) u109 109),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1919 u109 109),Z7679,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u121 Z3046 121)⟩,⟨⟨Z298,(R (R Z5254 u100 100) u117 117),Z298,Z298⟩,⟨(R u7 Z1132 7),(R (R Z5864 u60 60) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2079 u100 100),Z3505⟩,⟨⟨Z473,(R Z5398 u112 112),Z473,Z473⟩,⟨Z1373,Z6894,Z1373,Z1373⟩,(R u63 Z2411 63),(R Z4322 u100 100)⟩,⟨⟨(R u80 Z679 80),(R Z5609 u109 109),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u80 Z1652 80),Z7243,(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R u116 (R u84 Z2707 84) 116),(R Z4724 u60 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4959 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z958,(R (R Z5764 u109 109) u117 117),Z958,Z958⟩,⟨Z1956,(R Z7736 u28 28),Z1956,Z1956⟩,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z331 71),(R Z5295 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),Z6690,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2151,Z3641⟩,⟨⟨Z492,(R (R Z5447 u100 100) u112 112),Z492,Z492⟩,⟨Z1426,(R Z6961 u28 28),Z1426,Z1426⟩,(R u57 Z2509 57),(R Z4494 u100 100)⟩,⟨⟨(R u71 Z742 71),(R (R Z5636 u60 60) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1706,Z7275,Z1706,Z1706⟩,Z2825,Z4793⟩⟩,⟨⟨⟨Z159,(R Z5036 u112 112),Z159,Z159⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5786 u60 60),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u7 Z1990 7),(R Z7756 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3357⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5345 u112 112),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1223,Z6760,Z1223,Z1223⟩,(R u43 Z2198 43),Z3866⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u140 140),(R Z5469 u117 117),(R (R (R Z569 u16 16) u28 28) u140 140),(R (R (R Z569 u16 16) u28 28) u140 140)⟩,⟨(R u93 Z1484 93),Z7019,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z4563 u112 112)⟩,⟨⟨(R (R u80 Z809 80) u112 112),(R (R Z5665 u100 100) u112 112),(R (R u80 Z809 80) u112 112),(R (R u80 Z809 80) u112 112)⟩,⟨(R Z1759 u100 100),Z7519,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z4835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4864 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z885 u20 20),(R Z5699 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1827,(R Z7594 u28 28),Z1827,Z1827⟩,(R u121 Z2953 121)⟩,⟨⟨Z269,(R Z5214 u109 109),Z269,Z269⟩,⟨Z1105,(R (R Z5843 u112 112) u117 117),Z1105,Z1105⟩,⟨Z2042,Z7847,Z2042,Z2042⟩,Z3441⟩,⟨⟨Z452,Z5376,Z452,Z452⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6874,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R (R Z2294 u100 100) u112 112),(R Z4239 u117 117)⟩,⟨⟨Z621,(R Z5503 u117 117),Z621,Z621⟩,⟨(R Z1604 u127 127),Z7163,(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2656,(R (R Z4665 u60 60) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4895,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z915,(R (R Z5736 u60 60) u112 112),Z915,Z915⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z7692 u28 28),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u116 Z3102 116)⟩,⟨⟨(R u71 Z318 71),(R Z5264 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R Z5990 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2083,Z3521⟩,⟨⟨Z480,Z5403,Z480,Z480⟩,⟨Z1384,Z6898,Z1384,Z1384⟩,(R (R (R Z2449 u107 107) u109 109) u112 112),Z4358⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5613 u117 117),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u1 Z1666 1),(R Z7250 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2735,(R Z4749 u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4983 u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1001 84),(R Z5769 u112 112),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1966,(R Z7742 u28 28),Z1966,Z1966⟩,Z3317⟩,⟨⟨(R u7 Z335 7),(R (R Z5308 u60 60) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1177,(R Z6738 u28 28),Z1177,Z1177⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3651⟩,⟨⟨Z514,(R (R Z5452 u60 60) u100 100),Z514,Z514⟩,⟨Z1430,(R Z6982 u28 28),Z1430,Z1430⟩,(R u57 Z2524 57),(R (R Z4505 u60 60) u100 100)⟩,⟨⟨(R u71 Z749 71),(R Z5641 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1724,Z7313,Z1724,Z1724⟩,Z2832,(R Z4797 u60 60)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5040 u60 60) u112 112),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1044 u29 29),(R (R Z5820 u109 109) u112 112),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1996 7),(R Z7763 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3375⟩,⟨⟨(R u1 Z389 1),(R Z5352 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,(R Z6808 u28 28),Z1235,Z1235⟩,(R (R (R u43 Z2213 43) u59 59) u171 171),(R Z4002 u100 100)⟩,⟨⟨(R u80 Z577 80),(R Z5482 u109 109),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z7045,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,(R u116 Z2602 116),(R Z4581 u60 60)⟩,⟨⟨(R u1 Z817 1),(R Z5669 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1764 u100 100),(R Z7526 u28 28),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u116 Z2905 116),(R (R Z4841 u100 100) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4846 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R (R Z5684 u100 100) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,Z7547,Z1788,Z1788⟩,Z2920⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5049 u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1060 93),(R (R Z5826 u60 60) u109 109),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2016 71),Z7808,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3385⟩,⟨⟨(R u65 Z418 65),(R (R Z5359 u100 100) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),(R Z6842 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u43 Z2247 43),Z4055⟩,⟨⟨Z582,(R Z5488 u112 112),Z582,Z582⟩,⟨Z1553,(R Z7130 u28 28),Z1553,Z1553⟩,(R (R (R Z2635 u52 52) u59 59) u179 179),(R Z4639 u109 109)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4878 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z895,(R Z5709 u109 109),Z895,Z895⟩,⟨(R (R Z1839 u52 52) u164 164),(R Z7633 u28 28),(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,(R u121 Z2962 121)⟩,⟨⟨Z291,(R Z5220 u60 60),Z291,Z291⟩,⟨Z1121,(R (R Z5850 u60 60) u112 112),Z1121,Z1121⟩,Z2053,Z3489⟩,⟨⟨Z460,(R (R Z5390 u109 109) u112 112),Z460,Z460⟩,⟨(R Z1339 u94 94),Z6887,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z4272⟩,⟨⟨(R Z647 u109 109),(R (R Z5594 u100 100) u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1637,Z7210,Z1637,Z1637⟩,(R u116 Z2694 116),Z4683⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4931,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),(R Z5745 u60 60),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1937,Z7713,Z1937,Z1937⟩,Z3120⟩,⟨⟨(R u71 Z324 71),(R Z5287 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),(R Z6538 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u57 (R u43 Z2095 43) 57),Z3550⟩,⟨⟨Z485,Z5409,Z485,Z485⟩,⟨Z1392,Z6920,Z1392,Z1392⟩,Z2459,(R Z4470 u100 100)⟩,⟨⟨(R u7 Z722 7),(R Z5627 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),Z7258,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 Z2809 126),Z4779⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5015,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1007 84),Z5776,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1975 u110 110),(R Z7748 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3323⟩,⟨⟨(R u7 Z344 7),(R Z5320 u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1202,Z6750,Z1202,Z1202⟩,(R Z2183 u110 110),Z3690⟩,⟨⟨(R Z544 u107 107),(R Z5460 u117 117),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u84 Z1435 84),(R Z6996 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u121 Z2547 121),(R Z4527 u112 112)⟩,⟨⟨(R u80 Z796 80),(R Z5653 u100 100),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1743,(R Z7357 u28 28),Z1743,Z1743⟩,(R (R Z2872 u117 117) u127 127),Z4807⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4852 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5689 u100 100) u112 112) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1816 u100 100) u107 107),Z7581,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,Z2924⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5193,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,(R (R Z5832 u109 109) u117 117),Z1079,Z1079⟩,⟨(R u71 Z2022 71),Z7826,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3415⟩,⟨⟨(R u65 Z427 65),(R Z5366 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),(R Z6847 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2255,Z4079⟩,⟨⟨Z587,(R (R Z5492 u60 60) u112 112),Z587,Z587⟩,⟨(R u63 Z1572 63),(R Z7136 u28 28),(R u63 Z1572 63),(R u63 Z1572 63)⟩,(R u116 Z2645 116),(R Z4649 u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4883 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z902 84),(R Z5726 u109 109),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1894,(R Z7647 u28 28),Z1894,Z1894⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z295,(R Z5245 u60 60),Z295,Z295⟩,⟨(R Z1127 u94 94),(R Z5857 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2072,Z3500⟩,⟨⟨Z469,(R Z5394 u109 109),Z469,Z469⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z6891 u28 28),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,(R u63 (R u43 Z2407 43) 63),(R Z4298 u117 117)⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R Z5604 u117 117),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u80 Z1642 80),Z7222,(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u116 (R u84 Z2701 84) 116),(R (R Z4715 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4947,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z948 84),(R (R Z5761 u109 109) u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7731,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z328 71),(R Z5292 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),Z6602,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2131 u107 107) u109 109),Z3635⟩,⟨⟨Z489,(R Z5415 u60 60),Z489,Z489⟩,⟨Z1423,Z6929,Z1423,Z1423⟩,(R (R (R Z2479 u16 16) u64 64) u176 176),(R (R Z4486 u100 100) u112 112)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5632 u112 112),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1701 65),Z7272,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2816 126),Z4788⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5030 u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5781 u60 60),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u7 Z1984 7),(R Z7753 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3351⟩,⟨⟨(R u71 Z364 71),(R Z5325 u60 60),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1212,Z6756,Z1212,Z1212⟩,(R Z2188 u110 110),Z3823⟩,⟨⟨Z550,(R Z5466 u112 112),Z550,Z550⟩,⟨Z1439,Z7016,Z1439,Z1439⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z4559 u109 109)⟩,⟨⟨(R (R u80 Z806 80) u112 112),(R Z5658 u100 100),(R (R u80 Z806 80) u112 112),(R (R u80 Z806 80) u112 112)⟩,⟨Z1756,Z7505,Z1756,Z1756⟩,(R (R Z2877 u117 117) u127 127),(R Z4831 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4861 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z873,(R (R Z5694 u100 100) u117 117),Z873,Z873⟩,⟨Z1822,(R Z7591 u28 28),Z1822,Z1822⟩,(R u57 Z2947 57)⟩,⟨⟨Z263,Z5205,Z263,Z263⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5839 u112 112) u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2035,Z7834,Z2035,Z2035⟩,Z3425⟩,⟨⟨Z440,(R Z5371 u60 60),Z440,Z440⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6864,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2290 u100 100) u107 107) u112 112),(R Z4115 u60 60)⟩,⟨⟨Z596,(R Z5497 u60 60),Z596,Z596⟩,⟨(R u93 Z1582 93),Z7153,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2651,(R Z4655 u112 112)⟩⟩,⟨⟨⟨Z35,Z4889,Z35,Z35⟩,⟨(R u84 Z906 84),(R Z5732 u112 112),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1920 u117 117),Z7682,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z309 7),(R (R Z5256 u60 60) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1135 7),(R Z5866 u60 60),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2080 u112 112),Z3506⟩,⟨⟨Z476,(R (R Z5399 u112 112) u117 117),Z476,Z476⟩,⟨Z1375,Z6895,Z1375,Z1375⟩,(R u63 (R u43 Z2413 43) 63),(R Z4342 u112 112)⟩,⟨⟨(R u80 Z680 80),(R Z5610 u112 112),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1654 u94 94),Z7244,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u116 (R u84 Z2710 84) 116),(R Z4744 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4961,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z969,(R Z5765 u109 109),Z969,Z969⟩,⟨Z1957,(R Z7737 u28 28),Z1957,Z1957⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z332 71),(R (R Z5296 u60 60) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),Z6713,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3642⟩,⟨⟨Z493,(R Z5448 u100 100),Z493,Z493⟩,⟨Z1427,Z6964,Z1427,Z1427⟩,(R u57 Z2512 57),(R (R Z4498 u100 100) u117 117)⟩,⟨⟨(R u71 Z745 71),Z5638,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,Z7283,Z1712,Z1712⟩,Z2826,Z4794⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5037 u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5817 u109 109) u112 112),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u7 Z1992 7),(R Z7759 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3359⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5348 u117 117),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1224,Z6761,Z1224,Z1224⟩,(R u43 Z2207 43),Z3868⟩,⟨⟨(R u80 Z573 80),Z5470,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u93 Z1485 93),Z7024,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u116 Z2589 116),Z4566⟩,⟨⟨(R (R u80 Z810 80) u112 112),(R Z5666 u100 100),(R (R u80 Z810 80) u112 112),(R (R u80 Z810 80) u112 112)⟩,⟨(R Z1760 u100 100),(R Z7522 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z4836 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4865,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z887 u20 20),(R (R Z5700 u60 60) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1829,(R Z7596 u28 28),Z1829,Z1829⟩,(R u121 Z2955 121)⟩,⟨⟨Z270,(R Z5215 u112 112),Z270,Z270⟩,⟨Z1106,(R Z5844 u112 112),Z1106,Z1106⟩,⟨Z2044,Z7850,Z2044,Z2044⟩,Z3443⟩,⟨⟨Z453,Z5377,Z453,Z453⟩,⟨Z1322,Z6875,Z1322,Z1322⟩,Z2310,(R Z4266 u100 100)⟩,⟨⟨(R Z625 u29 29),(R (R Z5504 u60 60) u117 117),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1606,Z7171,Z1606,Z1606⟩,Z2657,(R (R Z4666 u60 60) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4896 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,Z5738,Z917,Z917⟩,⟨Z1924,(R Z7693 u28 28),Z1924,Z1924⟩,(R u116 Z3105 116)⟩,⟨⟨(R u71 Z319 71),(R Z5269 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),Z6030,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u57 (R u43 Z2086 43) 57),Z3524⟩,⟨⟨Z481,(R Z5404 u117 117),Z481,Z481⟩,⟨Z1388,Z6900,Z1388,Z1388⟩,(R (R (R (R Z2450 u107 107) u109 109) u112 112) u127 127),Z4359⟩,⟨⟨Z705,Z5614,Z705,Z705⟩,⟨(R u1 Z1668 1),(R Z7252 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4773⟩⟩,⟨⟨⟨Z88,(R Z4984 u112 112),Z88,Z88⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5770 u112 112) u117 117),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1969,(R Z7743 u28 28),Z1969,Z1969⟩,Z3318⟩,⟨⟨(R u7 Z337 7),(R Z5310 u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,Z6740,Z1182,Z1182⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3661⟩,⟨⟨Z522,Z5454,Z522,Z522⟩,⟨(R u84 Z1431 84),Z6985,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u57 Z2525 57),(R (R Z4506 u60 60) u100 100)⟩,⟨⟨(R u71 Z751 71),(R Z5645 u60 60),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1726,(R Z7322 u28 28),Z1726,Z1726⟩,(R u63 Z2833 63),(R Z4801 u100 100)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5042,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1046,(R (R (R Z5821 u60 60) u109 109) u112 112),Z1046,Z1046⟩,⟨(R u71 Z2007 71),(R Z7765 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3378⟩,⟨⟨(R u1 Z392 1),(R (R Z5355 u100 100) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),Z6811,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2242,(R Z4019 u109 109)⟩,⟨⟨(R u80 Z578 80),(R Z5483 u109 109),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z7085 u28 28),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,Z2611,(R (R Z4623 u109 109) u112 112)⟩,⟨⟨(R u1 Z823 1),(R (R Z5670 u60 60) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,(R Z7527 u28 28),Z1765,Z1765⟩,(R u116 Z2909 116),(R (R Z4842 u100 100) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24000 ok24000)
