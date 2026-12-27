import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s36634 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408255) (lf 1044942876695887908) (lf 155653)) (node (lf 94569074278532) (lf 126459138850916) (lf 94569074278532) (lf 94569074278532)) (node (lf 112163810721930) (lf 1130525562193559572) (lf 112163810721930) (lf 112163810721930)) (node (lf 7449976913) (lf 666609712812425228) (lf 7449976913) (lf 7449976913))) (node (node (lf 80999653353768227677749252) (lf 9060433978) (lf 972891881070067792) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 126450683035700) (lf 3154468903) (lf 3154468903)) (node (lf 123159329751244) (lf 1130522264866586662) (lf 123159329751244) (lf 123159329751244)) (node (lf 2105581) (lf 7305586274501646270484) (lf 2105581) (lf 2105581))) (node (node (lf 12013707411) (lf 918820090991247388) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 1035933474257174592) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376087631) (lf 738667307118723080) (lf 6376087631) (lf 6376087631)) (node (lf 3195173) (lf 7010456384819777716246) (lf 3195173) (lf 3195173))) (node (node (lf 86322065875085) (lf 737332) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624713411) (lf 16845283336) (lf 13624713411) (lf 13624713411)) (node (lf 128108608643271) (lf 130849265942536) (lf 128108608643271) (lf 128108608643271)) (node (lf 3178833) (lf 882806692369694746) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1335431) (lf 85769020735499) (lf 127555698212902) (lf 1335431)) (node (lf 1035923583015338118) (lf 864785690750566444) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082885) (lf 1130534358420930582) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023635) (lf 6493929530858903093260) (lf 2023635) (lf 2023635))) (node (node (lf 253969) (lf 7114129419) (lf 1044949475913236548) (lf 253969)) (node (lf 1450033) (lf 918834384642572342) (lf 1450033) (lf 1450033)) (node (lf 118761350267028) (lf 1130512369932877872) (lf 118761350267028) (lf 118761350267028)) (node (lf 3187075) (lf 1044919785877618708) (lf 3187075) (lf 3187075))) (node (node (lf 5838725143) (lf 8486367050803601473564) (lf 5838725143) (lf 5838725143)) (node (lf 1414164371814563866) (lf 112155958018120) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12986944728738600517664) (lf 855765297221763080) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178801) (lf 1071939182068498454) (lf 3178801) (lf 3178801))) (node (node (lf 6375596059) (lf 12885426234) (lf 6375596059) (lf 6375596059)) (node (lf 15369543875) (lf 137998775795720) (lf 15369543875) (lf 15369543875)) (node (lf 136904835916005) (lf 101166478606344) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375457) (lf 101166478606368) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483200005) (lf 1106006) (lf 127555698294832) (lf 2483200005)) (node (lf 1417261) (lf 9150503889449974857772) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 137999849668640) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 1044925282898968588) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433735) (lf 123151745499143) (lf 1044957173300052048) (lf 1433735)) (node (lf 3959873587) (lf 1035927976699183158) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882121) (lf 1130517868430622782) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227913) (lf 828753600833699860) (lf 3227913) (lf 3227913))) (node (node (lf 5972959253) (lf 85769021210652) (lf 5972959253) (lf 5972959253)) (node (lf 105565935550638) (lf 126450951569480) (lf 105565935550638) (lf 105565935550638)) (node (lf 15504023779) (lf 882787994900283400) (lf 15504023779) (lf 15504023779)) (node (lf 3473723) (lf 855785094336987158) (lf 3473723) (lf 3473723))) (node (node (lf 53330676293661) (lf 126456722931776) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217821735768159698950) (lf 15570214920) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 893035) (lf 118759604551688) (lf 893035) (lf 893035)) (node (lf 3506539) (lf 972881979022753824) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1630343) (lf 94564040146951) (lf 999903583229689918) (lf 1630343)) (node (lf 130304007577765) (lf 6040272948) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714443) (lf 138001058660388) (lf 16040714443) (lf 16040714443)) (node (lf 136905775456473) (lf 127555697999884) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5436219409) (lf 10469572636) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957927) (lf 1026932871938015290) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765570287955625000986) (lf 1130525565817438282) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3326231) (lf 7453376399873705295892) (lf 3326231) (lf 3326231))) (node (node (lf 87421711769747) (lf 105564659515436) (lf 87421711769747) (lf 87421711769747)) (node (lf 141300197695665) (lf 1117004865827848268) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307497435301) (lf 936833390257324040) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342661) (lf 8191246163922941165590) (lf 3342661) (lf 3342661))) (node (node (lf 11476983971) (lf 136353133035596) (lf 11476983971) (lf 11476983971)) (node (lf 12101460473106039095364) (lf 1130517865075179532) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 909419) (lf 999907975236206600) (lf 909419) (lf 909419)) (node (lf 3424633) (lf 1071975465952673824) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 286731) (lf 3539327) (lf 8191327236412815376420) (lf 286731)) (node (lf 1026915284114751620) (lf 136354877866086) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132727140427) (lf 1130493676490096662) (lf 51132727140427) (lf 51132727140427)) (node (lf 202317522370608) (lf 828743704692031500) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 95118293082253) (lf 7114014727) (lf 127557845844056) (lf 95118293082253)) (node (lf 7449468967) (lf 1117018059967332404) (lf 7449468967) (lf 7449468967)) (node (lf 123159329751184) (lf 1130500274902138922) (lf 123159329751184) (lf 123159329751184)) (node (lf 7986864223) (lf 8191029990041315360788) (lf 7986864223) (lf 7986864223))) (node (node (lf 14161207443) (lf 7527091322972686172188) (lf 14161207443) (lf 14161207443)) (node (lf 12886417590) (lf 8412634137495366893632) (lf 12886417590) (lf 12886417590)) (node (lf 123160269275294) (lf 891789696731021320) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211559) (lf 8191048005539336503318) (lf 3211559) (lf 3211559))) (node (node (lf 86321998758028) (lf 868404) (lf 86321998758028) (lf 86321998758028)) (node (lf 14161600707) (lf 137999716098084) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 972867685371379720) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408215) (lf 8191210137324945391642) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1335443) (lf 11543830572) (lf 8191327237512327004198) (lf 1335443)) (node (lf 32438747504683) (lf 1116987273641410604) (lf 32438747504683) (lf 32438747504683)) (node (lf 112713566560397) (lf 1130496975293464602) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056371) (lf 7010456379322219577356) (lf 2056371) (lf 2056371))) (node (node (lf 647199) (lf 112159514902604) (lf 1044946177512521798) (lf 647199)) (node (lf 11215908654132681342992) (lf 100062672257078) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232775720983) (lf 138004279984176) (lf 52232775720983) (lf 52232775720983)) (node (lf 3252619) (lf 101165002129428) (lf 3252619) (lf 3252619))) (node (node (lf 819742003734659206) (lf 85767678918684) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12684992669) (lf 1117004865827602504) (lf 12684992669) (lf 12684992669)) (node (lf 141302345490649) (lf 936830091722391560) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375413) (lf 7969732112650693017622) (lf 3375413) (lf 3375413))) (node (node (lf 10671579287) (lf 737338) (lf 10671579287) (lf 10671579287)) (node (lf 15369543813) (lf 137999849668616) (lf 15369543813) (lf 15369543813)) (node (lf 16644907236) (lf 127554757672968) (lf 16644907236) (lf 16644907236)) (node (lf 3514795) (lf 891809487940616224) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 15435874315) (lf 7969876242132420296752) (lf 13221601413)) (node (lf 59926403964965) (lf 1116987273641639980) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302214727) (lf 138001460477984) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 7453250294686092181516) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695919) (lf 7114276875) (lf 1695919) (lf 1695919)) (node (lf 1387172460461703204) (lf 1035927976967716918) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510288969) (lf 1130534361105285182) (lf 6510288969) (lf 6510288969)) (node (lf 3260685) (lf 7453250299084138692628) (lf 3260685) (lf 3260685))) (node (node (lf 1261056276323024904) (lf 1035913683048022044) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 105015575691422) (lf 1035940071327055948) (lf 105015575691422) (lf 105015575691422)) (node (lf 15504007331) (lf 972859988789870600) (lf 15504007331) (lf 15504007331)) (node (lf 3277119) (lf 972878684648833046) (lf 3277119) (lf 3277119))) (node (node (lf 1335331) (lf 704584) (lf 1335331) (lf 1335331)) (node (lf 126457663250566) (lf 1130484879725854732) (lf 126457663250566) (lf 126457663250566)) (node (lf 893029) (lf 909831583300042760) (lf 893029) (lf 893029)) (node (lf 3408241) (lf 972885277557686304) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9740205138888510980100) (lf 9328607284) (lf 936856486981271620) (lf 9740205138888510980100)) (node (lf 130303739076749) (lf 1026926274868150324) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297862) (lf 1130517866685792292) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 141303956054201) (lf 7674737324360576057356) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 114361021636748) (lf 123155772080156) (lf 114361021636748) (lf 114361021636748)) (node (lf 135802505339063) (lf 6040502330) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510321755) (lf 1130525566220091472) (lf 6510321755) (lf 6510321755)) (node (lf 3195163) (lf 1044943975133790228) (lf 3195163) (lf 3195163))) (node (node (lf 85772310036618) (lf 11543461932) (lf 85772310036618) (lf 85772310036618)) (node (lf 1153027620231151792) (lf 123152416637014) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1062975421309026468) (lf 90162369658888) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3293511) (lf 8191291199919214952470) (lf 3293511) (lf 3293511))) (node (node (lf 15235113123) (lf 15435874390) (lf 15235113123) (lf 15235113123)) (node (lf 58829174317131) (lf 1130488178797658132) (lf 58829174317131) (lf 58829174317131)) (node (lf 909391) (lf 999910174259494920) (lf 909391) (lf 909391)) (node (lf 3539321) (lf 828755800930730020) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 774704907143184412) (lf 828759099599880230) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 94562832252972) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 51132458688525) (lf 138001058545686) (lf 51132458688525) (lf 51132458688525)) (node (lf 974947) (lf 7674512144379207122956) (lf 974947) (lf 974947))) (node (node (lf 112710479093893) (lf 918839886160166976) (lf 8191327250706466537534) (lf 112710479093893)) (node (lf 12819243183) (lf 1026920777309962294) (lf 12819243183) (lf 12819243183)) (node (lf 1728707) (lf 1130512369530224682) (lf 1728707) (lf 1728707)) (node (lf 210014640652382) (lf 6272586620770541846548) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 3556941843) (lf 819740901202378780) (lf 3556941843) (lf 3556941843)) (node (lf 136352328261814) (lf 105559156768832) (lf 136352328261814) (lf 136352328261814)) (node (lf 14966964382) (lf 675621309442588680) (lf 14966964382) (lf 14966964382)) (node (lf 3326247) (lf 101165136347158) (lf 3326247) (lf 3326247))) (node (node (lf 103364630315148) (lf 12214403126) (lf 103364630315148) (lf 103364630315148)) (node (lf 8338874188302428700867) (lf 138001460928574) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127008828350631) (lf 101166210138120) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359067) (lf 1044949473094664218) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1089541) (lf 12214255623) (lf 1044931881982099498) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 94563771940908) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323533) (lf 1130511268944838682) (lf 130306155323533) (lf 130306155323533)) (node (lf 1126035161941164210) (lf 101164465258508) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1187975) (lf 1117004867103031372) (lf 8191327255104513048646) (lf 1187975)) (node (lf 105564995961004) (lf 8412634131997808754742) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232641372183) (lf 138002266783818) (lf 52232641372183) (lf 52232641372183)) (node (lf 3350935) (lf 936830091722489876) (lf 3350935) (lf 3350935))) (node (node (lf 819742003734659206) (lf 918820091662532636) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362592315) (lf 136347495612488) (lf 4362592315) (lf 4362592315)) (node (lf 123709958062288) (lf 1071938082556772360) (lf 123709958062288) (lf 123709958062288)) (node (lf 3506485) (lf 7305658333195195957270) (lf 3506485) (lf 3506485))) (node (node (lf 14966579351) (lf 868410) (lf 14966579351) (lf 14966579351)) (node (lf 56629748359235) (lf 138001460477960) (lf 56629748359235) (lf 56629748359235)) (node (lf 61030076801067) (lf 972874282441244680) (lf 61030076801067) (lf 61030076801067)) (node (lf 3457381) (lf 107764488110112) (lf 3457381) (lf 3457381)))) (node (node (node (lf 882795696851353733) (lf 94561490010123) (lf 1044943977012838448) (lf 882795696851353733)) (node (lf 97318390292645) (lf 1008900881645305900) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 114357061681184) (lf 7449731143) (lf 7449731143)) (node (lf 16712130743) (lf 7453277316283856453644) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214731789) (lf 125351439925259) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 105559156588602) (lf 1499191) (lf 1499191)) (node (lf 16644833497) (lf 1130534361507938372) (lf 16644833497) (lf 16644833497)) (node (lf 3211535) (lf 936849887495585812) (lf 3211535) (lf 3211535))) (node (node (lf 50031738724379) (lf 8486511165991677591580) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926223028256) (lf 1026932871938129996) (lf 175926223028256) (lf 175926223028256)) (node (lf 13134604257418382426148) (lf 84664543035400) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3440961) (lf 8191210135125922136086) (lf 3440961) (lf 3440961))) (node (node (lf 3422871587) (lf 868424) (lf 3422871587) (lf 3422871587)) (node (lf 40136939708425) (lf 1130493675819008012) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693613) (lf 891820483057057800) (lf 7315693613) (lf 7315693613)) (node (lf 3539313) (lf 972886377069330464) (lf 3539313) (lf 3539313)))) (node (node (node (lf 352267) (lf 9060401204) (lf 909835988728627270) (lf 352267)) (node (lf 8707709976289488486540) (lf 112156226453556) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465225) (lf 1130500274633703462) (lf 5436465225) (lf 5436465225)) (node (lf 1153058410315055288) (lf 5682272796012252938260) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 5570207763) (lf 136349911810076) (lf 5570207763) (lf 5570207763)) (node (lf 105015642841255) (lf 123151745499194) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510321693) (lf 1130534362850115672) (lf 6510321693) (lf 6510321693)) (node (lf 3490077) (lf 7969930269934786052116) (lf 3490077) (lf 3490077))) (node (node (lf 18143888236557) (lf 11543593004) (lf 18143888236557) (lf 18143888236557)) (node (lf 4765294659) (lf 123152416637018) (lf 4765294659) (lf 4765294659)) (node (lf 56631493189671) (lf 104457765650440) (lf 56631493189671) (lf 56631493189671)) (node (lf 3162443) (lf 8781623039076013375510) (lf 3162443) (lf 3162443))) (node (node (lf 55528357404707) (lf 15301640282) (lf 55528357404707) (lf 55528357404707)) (node (lf 58829979607107) (lf 1130500273425743892) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449960527) (lf 127557308121096) (lf 7449960527) (lf 7449960527)) (node (lf 3391869) (lf 828759099465662500) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1335429) (lf 85770967367708) (lf 909828290939273254) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 7527091331768779194412) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939109294114947140) (lf 1130514567211335702) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 679987) (lf 8781316788803793485836) (lf 679987) (lf 679987))) (node (node (lf 7526974222789667537028) (lf 9060401224) (lf 1044943978355015748) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 864791188845625398) (lf 16040452267) (lf 16040452267)) (node (lf 14161584277) (lf 138004279935018) (lf 14161584277) (lf 14161584277)) (node (lf 17249018049) (lf 7305604288900155785236) (lf 17249018049) (lf 17249018049))) (node (node (lf 85771907383428) (lf 1116978477548388380) (lf 85771907383428) (lf 85771907383428)) (node (lf 34638576050203) (lf 8412724209487914467392) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018337) (lf 747678904554258440) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309867) (lf 936831191234117654) (lf 3309867) (lf 3309867))) (node (node (lf 4228128799) (lf 123157516910646) (lf 4228128799) (lf 4228128799)) (node (lf 11953832472922519257092) (lf 138004682154094) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076870068535266394278) (lf 972868784883023880) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490139) (lf 127554354970656) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630585349) (lf 12885426187) (lf 855785096081817648) (lf 4630585349)) (node (lf 783720904639398026) (lf 918828888023990316) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1062963875027697804) (lf 1130525562596212762) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023543) (lf 936825693675978764) (lf 2023543) (lf 2023543))) (node (node (lf 1302667) (lf 125353386082390) (lf 1044949476315889738) (lf 1302667)) (node (lf 105564995944592) (lf 100062672371766) (lf 105564995944592) (lf 105564995944592)) (node (lf 1777753) (lf 138004682702958) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 6493992585651732906004) (lf 3514795) (lf 3514795))) (node (node (lf 2214780937) (lf 9150503880653881835548) (lf 2214780937) (lf 2214780937)) (node (lf 96111964126363120197550110) (lf 1026943867054456904) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1859683) (lf 747680004065902600) (lf 1859683) (lf 1859683)) (node (lf 3424567) (lf 7231916392896497319958) (lf 3424567) (lf 3424567))) (node (node (lf 53328528793629) (lf 12885606464) (lf 53328528793629) (lf 53328528793629)) (node (lf 56630687883331) (lf 138002668584968) (lf 56630687883331) (lf 56630687883331)) (node (lf 13355938164705535475754) (lf 107764488110088) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3359083) (lf 118759604551712) (lf 3359083) (lf 3359083)))) (node (node (node (lf 319495) (lf 864785695783780396) (lf 891817192172601406) (lf 319495)) (node (lf 130303739125925) (lf 918834384642424884) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966989007) (lf 138004682096672) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161204) (lf 891813890684928012) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 3288473609) (lf 10469408796) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578662) (lf 112155286896698) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909905947) (lf 1130525565549002822) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326223) (lf 8191210134026410508308) (lf 3326223) (lf 3326223))) (node (node (lf 85231410240267290920763402) (lf 1035913683316555804) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691389105) (lf 9150593979034708475980) (lf 106115691389105) (lf 106115691389105)) (node (lf 130307497681093) (lf 101165404733448) (lf 130307497681093) (lf 130307497681093)) (node (lf 3547567) (lf 8191237156723686408214) (lf 3547567) (lf 3547567))) (node (node (lf 11208532131) (lf 123158993305676) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852101) (lf 1130507969470382092) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906480301) (lf 127556502716424) (lf 15906480301) (lf 15906480301)) (node (lf 3506547) (lf 999913472794427424) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1400971) (lf 100059450884107) (lf 127556637884486) (lf 1400971)) (node (lf 3288719403) (lf 6040502324) (lf 3288719403) (lf 3288719403)) (node (lf 6510223433) (lf 1130511269750145062) (lf 6510223433) (lf 6510223433)) (node (lf 208914994790492) (lf 6493929535256949604372) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 3422773267) (lf 774704904928591900) (lf 3422773267) (lf 3422773267)) (node (lf 135802505322647) (lf 126450951569466) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690034775) (lf 666609712007053320) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244321) (lf 1044953870738587668) (lf 3244321) (lf 3244321))) (node (node (lf 18143888187405) (lf 12885426228) (lf 18143888187405) (lf 18143888187405)) (node (lf 6644359235) (lf 136347495776346) (lf 6644359235) (lf 6644359235)) (node (lf 65427854647335) (lf 114354578259976) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342667) (lf 936833390257373210) (lf 3342667) (lf 3342667))) (node (node (lf 10773132750418740527108) (lf 125359358771296) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99740291233317385788735498) (lf 1130512368053829652) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407076245678) (lf 127558247759880) (lf 131407076245678) (lf 131407076245678)) (node (lf 3506557) (lf 882806693040783396) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 286725) (lf 3441023) (lf 1044943976207532068) (lf 286725)) (node (lf 125355869642914) (lf 15301689444) (lf 125355869642914) (lf 125355869642914)) (node (lf 113263322349706) (lf 1130534358286712852) (lf 113263322349706) (lf 113263322349706)) (node (lf 7449976881) (lf 6124985642184786214924) (lf 7449976881) (lf 7449976881))) (node (node (lf 81000833945388945089052676) (lf 6040272907) (lf 999913478834339920) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 136347495645236) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322190992) (lf 1130525563401519142) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105533) (lf 7453160227091591118868) (lf 2105533) (lf 2105533))) (node (node (lf 14161191059) (lf 85767947190300) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 105560230395968) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376087583) (lf 765688905285599240) (lf 6376087583) (lf 6376087583)) (node (lf 3227941) (lf 7231817313704694988822) (lf 3227941) (lf 3227941))) (node (node (lf 103914386186389) (lf 15033172020) (lf 103914386186389) (lf 103914386186389)) (node (lf 14161584323) (lf 137998105485324) (lf 14161584323) (lf 14161584323)) (node (lf 128108608643239) (lf 765702099425329160) (lf 128108608643239) (lf 128108608643239)) (node (lf 3211601) (lf 891813891624452122) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1597575) (lf 85771235967004) (lf 1071957877524906022) (lf 1597575)) (node (lf 1035927981531652230) (lf 94562832302124) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 130306155323595) (lf 137999044313114) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023603) (lf 7231799293808627335180) (lf 2023603) (lf 2023603))) (node (node (lf 385041) (lf 112159246434380) (lf 8191327254005001420868) (lf 385041)) (node (lf 4362477613) (lf 100061330079798) (lf 4362477613) (lf 4362477613)) (node (lf 14094467220) (lf 1130514568956166192) (lf 14094467220) (lf 14094467220)) (node (lf 3195139) (lf 738671705165398036) (lf 3195139) (lf 3195139))) (node (node (lf 5838921751) (lf 864776897476165660) (lf 5838921751) (lf 5838921751)) (node (lf 1414162721943142426) (lf 112156226453576) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12986944728738332016672) (lf 882786895388639240) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3211569) (lf 6272631657866327261206) (lf 3211569) (lf 3211569))) (node (node (lf 4228112407) (lf 589882) (lf 4228112407) (lf 4228112407)) (node (lf 15369609413) (lf 137999044263944) (lf 15369609413) (lf 15369609413)) (node (lf 136355080093924) (lf 891806189405683720) (lf 136355080093924) (lf 136355080093924)) (node (lf 3408225) (lf 891806189405683744) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630814725) (lf 15033491552) (lf 1071957878195994672) (lf 4630814725)) (node (lf 26941055131685) (lf 1008900880974135340) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 138000118136864) (lf 5436465223) (lf 5436465223)) (node (lf 974951) (lf 828753600296828940) (lf 974951) (lf 974951))) (node (node (lf 1695879) (lf 123151745499147) (lf 1071984268622544976) (lf 1695879)) (node (lf 12282388643) (lf 100062672404534) (lf 12282388643) (lf 12282388643)) (node (lf 5973401673) (lf 999903578733396030) (lf 5973401673) (lf 5973401673)) (node (lf 3178765) (lf 7674593213570546450452) (lf 3178765) (lf 3178765))) (node (node (lf 5972860937) (lf 1116978477548617756) (lf 5972860937) (lf 5972860937)) (node (lf 105565935550622) (lf 136347495776328) (lf 105565935550622) (lf 105565935550622)) (node (lf 15369789635) (lf 891795194289242120) (lf 15369789635) (lf 15369789635)) (node (lf 3506491) (lf 882806692101259286) (lf 3506491) (lf 3506491))) (node (node (lf 4362346513) (lf 12885770304) (lf 4362346513) (lf 4362346513)) (node (lf 113263053914246) (lf 16846225416) (lf 113263053914246) (lf 113263053914246)) (node (lf 7315742821) (lf 122058139484168) (lf 7315742821) (lf 7315742821)) (node (lf 3539307) (lf 127556100014112) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1140924421) (lf 94564040146955) (lf 1071961177267748926) (lf 1140924421)) (node (lf 103915728511117) (lf 136347495383092) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972615) (lf 1130507971080994852) (lf 14966972615) (lf 14966972615)) (node (lf 136905775325369) (lf 1071957875780075532) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11879456909) (lf 112160655638556) (lf 11879456909) (lf 11879456909)) (node (lf 101717107957911) (lf 1035940071326974010) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765570287955624935450) (lf 138004280197194) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3408153) (lf 7674737328758622568468) (lf 3408153) (lf 3408153))) (node (node (lf 711654513434574986) (lf 11543314476) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 869299194305118384) (lf 125351037190230) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1062977070778040516) (lf 972862187813158920) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3162439) (lf 1044943975268007958) (lf 3162439) (lf 3162439))) (node (node (lf 12013854883) (lf 737366) (lf 12013854883) (lf 12013854883)) (node (lf 12101460473106039078920) (lf 1130525561656688652) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7449960527) (lf 127556636950536) (lf 7449960527) (lf 7449960527)) (node (lf 3449251) (lf 127558247759904) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286739) (lf 1105931) (lf 1044953871812329508) (lf 286739)) (node (lf 125355869642884) (lf 16643981418) (lf 125355869642884) (lf 125355869642884)) (node (lf 59928820162635) (lf 1130494776001740822) (lf 59928820162635) (lf 59928820162635)) (node (lf 202317387923504) (lf 7010429357724455305228) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 112710479126669) (lf 7114014731) (lf 1071975470918910040) (lf 112710479126669)) (node (lf 7449600047) (lf 864791188308705334) (lf 7449600047) (lf 7449600047)) (node (lf 123159329734800) (lf 138001058709546) (lf 123159329734800) (lf 123159329734800)) (node (lf 7986864191) (lf 1044917586854330388) (lf 7986864191) (lf 7986864191))) (node (node (lf 12013756563) (lf 819740900128636956) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 8486421113790339317824) (lf 136352328261814) (lf 136352328261814)) (node (lf 15034212510) (lf 936825693675814920) (lf 15034212510) (lf 15034212510)) (node (lf 3227943) (lf 738672804677025814) (lf 3227943) (lf 3227943))) (node (node (lf 103364630364308) (lf 16643981364) (lf 103364630364308) (lf 103364630364308)) (node (lf 15235342531) (lf 137999850315814) (lf 15235342531) (lf 15235342531)) (node (lf 135805324288199) (lf 127554354970632) (lf 135805324288199) (lf 135805324288199)) (node (lf 3424599) (lf 1044942876024799258) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597587) (lf 11543085067) (lf 1044953871946547238) (lf 1597587)) (node (lf 58827831877675) (lf 864785692495446060) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871693) (lf 1130500273828397082) (lf 130305886871693) (lf 130305886871693)) (node (lf 1859795) (lf 7453178237092054122508) (lf 1859795) (lf 1859795))) (node (node (lf 647215) (lf 1008918476045942860) (lf 7969930297422576746566) (lf 647215)) (node (lf 106114751783085) (lf 918834385313693750) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106488855) (lf 1130534360165761072) (lf 48934106488855) (lf 48934106488855)) (node (lf 3285391) (lf 855765297221861396) (lf 3285391) (lf 3285391))) (node (node (lf 86871553228934) (lf 85767947354140) (lf 86871553228934) (lf 86871553228934)) (node (lf 105565801250972) (lf 123151745466440) (lf 105565801250972) (lf 105565801250972)) (node (lf 141302345490641) (lf 972858889278226440) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391797) (lf 1044925283570057238) (lf 3391797) (lf 3391797))) (node (node (lf 12819095707) (lf 15033172026) (lf 12819095707) (lf 12819095707)) (node (lf 1026932878448541828) (lf 138000118136840) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 61030211084363) (lf 101166881308680) (lf 61030211084363) (lf 61030211084363)) (node (lf 3375461) (lf 972874282441244704) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11074183301) (lf 16643981319) (lf 7674737344151785357360) (lf 11074183301)) (node (lf 26941055082509) (lf 1008900880974168108) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 138001863180320) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 1044928581433901068) (lf 7986798647) (lf 7986798647))) (node (node (lf 7600842271574581133446) (lf 9329000538) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1387172460461703188) (lf 105557948629050) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 8120967257) (lf 1130512371275055172) (lf 8120967257) (lf 8120967257)) (node (lf 3293453) (lf 7674611227969055965204) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 85769021243420) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 112157300277324) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 999881586956746760) (lf 1876069) (lf 1876069)) (node (lf 3309887) (lf 127555698081814) (lf 3309887) (lf 3309887))) (node (node (lf 2617548835) (lf 737352) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177349128326) (lf 1130485979237498892) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 893005) (lf 936853181466918920) (lf 893005) (lf 893005)) (node (lf 3441009) (lf 999906875724562464) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1138699) (lf 105557411659787) (lf 972885284000301124) (lf 1138699)) (node (lf 6936768500368374268044) (lf 112155286896692) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712209) (lf 1130525563267301412) (lf 1712209) (lf 1712209)) (node (lf 136904835801273) (lf 7969885229540465754124) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1204243) (lf 125354795368476) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 123151745466426) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869901) (lf 138004280246352) (lf 6241869901) (lf 6241869901)) (node (lf 3277083) (lf 7674755343157132083220) (lf 3277083) (lf 3277083))) (node (node (lf 86871821664394) (lf 123156845821996) (lf 86871821664394) (lf 86871821664394)) (node (lf 1153027620231119024) (lf 1117015860944044118) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1062977070777794724) (lf 91262015504392) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3342663) (lf 1044949472826228758) (lf 3342663) (lf 3342663))) (node (node (lf 8338730055520019054755) (lf 868438) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 50032947060803) (lf 137998641659924) (lf 50032947060803) (lf 50032947060803)) (node (lf 909359) (lf 127556905418760) (lf 909359) (lf 909359)) (node (lf 3187075) (lf 7010528450110397169700) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 85765799510027) (lf 855785095410728998) (lf 1106053)) (node (lf 10847144907794593103878) (lf 918828887084269612) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 51132727140421) (lf 1130507970141470742) (lf 51132727140421) (lf 51132727140421)) (node (lf 974931) (lf 7969660049559096819724) (lf 974931) (lf 974931))) (node (node (lf 112711552835717) (lf 105562176667712) (lf 1044957172092092478) (lf 112711552835717)) (node (lf 16040468655) (lf 1035927976698921014) (lf 16040468655) (lf 16040468655)) (node (lf 1728659) (lf 1130514568553513002) (lf 1728659) (lf 1728659)) (node (lf 210014640652350) (lf 6493947549655459119124) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 3557007381) (lf 918820090991296540) (lf 3557007381) (lf 3557007381)) (node (lf 16644571321) (lf 1035933474257289280) (lf 16644571321) (lf 16644571321)) (node (lf 1843297) (lf 693635708220506120) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 855766396733489174) (lf 3195179) (lf 3195179))) (node (node (lf 1302559) (lf 112162400469046) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 138001997799494) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 882796790993436680) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391835) (lf 1044953871141240858) (lf 3391835) (lf 3391835)))) (node (node (node (lf 872488965) (lf 12214255627) (lf 891813892698193962) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 1008900880974020652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886822541) (lf 1130512368456482842) (lf 130305886822541) (lf 130305886822541)) (node (lf 991349) (lf 855760899175350284) (lf 991349) (lf 991349))) (node (node (lf 1302673) (lf 9060434006) (lf 1044953874094030918) (lf 1302673)) (node (lf 97318457409680) (lf 918834386655871030) (lf 97318457409680) (lf 97318457409680)) (node (lf 65426780905495) (lf 138002669437008) (lf 65426780905495) (lf 65426780905495)) (node (lf 3416479) (lf 972858889278324756) (lf 3416479) (lf 3416479))) (node (node (lf 2214780949) (lf 8412634117704157593628) (lf 2214780949) (lf 2214780949)) (node (lf 4362592311) (lf 126450683035720) (lf 4362592311) (lf 4362592311)) (node (lf 140752589668568) (lf 693636807732150280) (lf 140752589668568) (lf 140752589668568)) (node (lf 3522869) (lf 7969741119849947774998) (lf 3522869) (lf 3522869))) (node (node (lf 14966841503) (lf 16643981370) (lf 14966841503) (lf 14966841503)) (node (lf 47834058006599) (lf 138001863180296) (lf 47834058006599) (lf 47834058006599)) (node (lf 61030076604459) (lf 999895880608120840) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359079) (lf 108863999754272) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1105927) (lf 94567328546860) (lf 7969930285327948841008) (lf 1105927)) (node (lf 97318390292621) (lf 9150593961442522431532) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 138002668584992) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 1044931879968833548) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473613) (lf 1117018060974129252) (lf 3288473613) (lf 3288473613)) (node (lf 30239992635415) (lf 1008911876090232890) (lf 30239992635415) (lf 30239992635415)) (node (lf 52233044189259) (lf 1130514570432561222) (lf 52233044189259) (lf 52233044189259)) (node (lf 3244303) (lf 972878684514615316) (lf 3244303) (lf 3244303))) (node (node (lf 50029859659795) (lf 1008892085552283676) (lf 50029859659795) (lf 50029859659795)) (node (lf 175926222913568) (lf 1035940071327088716) (lf 175926222913568) (lf 175926222913568)) (node (lf 13134604253569890156580) (lf 747682203089190920) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3473729) (lf 7305793441184017317910) (lf 3473729) (lf 3473729))) (node (node (lf 6644097059) (lf 16643981384) (lf 6644097059) (lf 6644097059)) (node (lf 48933703852103) (lf 1130494775330652172) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315497005) (lf 936856480001851400) (lf 7315497005) (lf 7315497005)) (node (lf 3359091) (lf 999907975236206624) (lf 3359091) (lf 3359091)))) (node (node (node (lf 614411) (lf 5771788299) (lf 936857586492899398) (lf 614411)) (node (lf 8707709974640019669132) (lf 1008918473160097844) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 101166210785318) (lf 53331750395977) (lf 53331750395977)) (node (lf 1121531562716496056) (lf 675621310113693716) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1812127763) (lf 774704902646890524) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841239) (lf 125351037190202) (lf 105015642841239) (lf 105015642841239)) (node (lf 6241755165) (lf 1071978764957499486) (lf 6241755165) (lf 6241755165)) (node (lf 3522845) (lf 8191291198819703324692) (lf 3522845) (lf 3522845))) (node (node (lf 51129505521691) (lf 136350985551916) (lf 51129505521691) (lf 51129505521691)) (node (lf 5033730115) (lf 125351439925338) (lf 5033730115) (lf 5033730115)) (node (lf 65428391780423) (lf 107756703186952) (lf 65428391780423) (lf 65428391780423)) (node (lf 3195211) (lf 1044957169407737878) (lf 3195211) (lf 3195211))) (node (node (lf 55528894275619) (lf 15435874394) (lf 55528894275619) (lf 55528894275619)) (node (lf 99739700883462732043010058) (lf 138001058529300) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449960495) (lf 999917870841004040) (lf 7449960495) (lf 7449960495)) (node (lf 3416479) (lf 7010555471708161441828) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597573) (lf 85767946993675) (lf 936849888703545382) (lf 1597573)) (node (lf 127005875298467) (lf 8412535047308448284716) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344237589254090412032012) (lf 1130517865746268182) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13651122103079349665842) (lf 675616912067182604) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 7527046280383705464964) (lf 9328836680) (lf 7969903274725300846660) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 864791190053584950) (lf 12819226791) (lf 12819226791)) (node (lf 14564237461) (lf 1130534359763107882) (lf 14564237461) (lf 14564237461)) (node (lf 17248821441) (lf 7674539170375017906196) (lf 17248821441) (lf 17248821441))) (node (node (lf 1237015) (lf 864776895194464284) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 8486511185782886891584) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332689952801) (lf 765693303332175880) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375405) (lf 972859988789952534) (lf 3375405) (lf 3375405))) (node (node (lf 6375612447) (lf 125356540198966) (lf 6375612447) (lf 6375612447)) (node (lf 11953940559313576148996) (lf 137998104625160) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076843046387410583718) (lf 999890383049900040) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539291) (lf 101166210138144) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1409392645) (lf 1105992) (lf 891813893100847152) (lf 1409392645)) (node (lf 95669055742090) (lf 8412634126500250615852) (lf 95669055742090) (lf 95669055742090)) (node (lf 1062962225558880396) (lf 138004279803930) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 991351) (lf 972854491231813644) (lf 991351) (lf 991351))) (node (node (lf 1433739) (lf 126450683002891) (lf 1044953874362466378) (lf 1433739)) (node (lf 1466419) (lf 1116992771199778870) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 1130511271360757822) (lf 53332287348809) (lf 53332287348809)) (node (lf 3383707) (lf 7674584206371291693076) (lf 3383707) (lf 3383707))) (node (node (lf 5972959255) (lf 85767947468828) (lf 5972959255) (lf 5972959255)) (node (lf 106115691372719) (lf 123152416637000) (lf 106115691372719) (lf 106115691372719)) (node (lf 6913040483) (lf 792716001010696200) (lf 6913040483) (lf 6913040483)) (node (lf 3359035) (lf 7305703369191469744150) (lf 3359035) (lf 3359035))) (node (node (lf 4362346525) (lf 12885639232) (lf 4362346525) (lf 4362346525)) (node (lf 98530627489893313900199942) (lf 118755108257800) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13355938164705535279146) (lf 108863999754248) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3391851) (lf 122058139484192) (lf 3391851) (lf 3391851)))) (node (node (node (lf 581639) (lf 918828891043889196) (lf 909831590682116158) (lf 581639)) (node (lf 130303739125901) (lf 100061598367796) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040730831) (lf 1130494776941264932) (lf 16040730831) (lf 16040730831)) (node (lf 1693419988264583256) (lf 909828289194442764) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 5435957257) (lf 100066027552796) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503578646) (lf 6040387642) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909840411) (lf 138004280164422) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 1044939577087213588) (lf 3227927) (lf 3227927))) (node (node (lf 85232590831888008332066826) (lf 11543150636) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 141300197744825) (lf 1026932872340865100) (lf 141300197744825) (lf 141300197744825)) (node (lf 130307766132933) (lf 855768595756695560) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178821) (lf 1044942875756363798) (lf 3178821) (lf 3178821))) (node (node (lf 11476967587) (lf 125358016593996) (lf 11476967587) (lf 11476967587)) (node (lf 44535120437257) (lf 1130511268005314572) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307430383788) (lf 909835981346619400) (lf 130307430383788) (lf 130307430383788)) (node (lf 3252619) (lf 127557308121120) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1663115) (lf 9328721978) (lf 1071965575314260038) (lf 1663115)) (node (lf 3288719399) (lf 123151745466420) (lf 3288719399) (lf 3288719399)) (node (lf 101553310987325458780586000) (lf 1130512369261789222) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105595) (lf 828744804740546580) (lf 2105595) (lf 2105595))) (node (node (lf 5570256915) (lf 9150359765465805717532) (lf 5570256915) (lf 5570256915)) (node (lf 7010591510958326464662) (lf 136347495776314) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338139) (lf 675616911396012040) (lf 6510338139) (lf 6510338139)) (node (lf 3277089) (lf 1044957169273520148) (lf 3277089) (lf 3277089))) (node (node (lf 51129505521677) (lf 589876) (lf 51129505521677) (lf 51129505521677)) (node (lf 5570650179) (lf 1035951066711900256) (lf 5570650179) (lf 5570650179)) (node (lf 13208400242012121219142) (lf 118753161641992) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3440973) (lf 972862187813208090) (lf 3440973) (lf 3440973))) (node (node (lf 10773348923200854310916) (lf 126458870415456) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 927853687049044106) (lf 1130514567077117972) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040706222) (lf 130857453862920) (lf 16040706222) (lf 16040706222)) (node (lf 3539325) (lf 891813892295540772) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 548869) (lf 3473791) (lf 7969930278730879074340) (lf 548869)) (node (lf 1026915284114751620) (lf 136354743648356) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 1130488178931875862) (lf 1679437) (lf 1679437)) (node (lf 7449747505) (lf 6272559594774731063308) (lf 7449747505) (lf 7449747505))) (node (node (lf 81000834017446539126980612) (lf 9328869434) (lf 127557308973136) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 1026943867054456884) (lf 7449468971) (lf 7449468971)) (node (lf 114912791199888) (lf 138004279902246) (lf 114912791199888) (lf 114912791199888)) (node (lf 1941693) (lf 7674521155976508391444) (lf 1941693) (lf 1941693))) (node (node (lf 10403111059) (lf 1008892084880834588) (lf 10403111059) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 918839882871832640) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376054863) (lf 792710503452475400) (lf 6376054863) (lf 6376054863)) (node (lf 3309861) (lf 7305604289999667413014) (lf 3309861) (lf 3309861))) (node (node (lf 103914386186381) (lf 15301640244) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235326147) (lf 137998776573974) (lf 15235326147) (lf 15235326147)) (node (lf 135805726957799) (lf 792723697592205320) (lf 135805726957799) (lf 135805726957799)) (node (lf 3342673) (lf 936849887898239002) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1204363) (lf 1116978477548142599) (lf 7969876236634862157862) (lf 1204363)) (node (lf 1400875) (lf 918828887084318764) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 1130493676758532122) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056419) (lf 7969669056758351577100) (lf 2056419) (lf 2056419))) (node (node (lf 253959) (lf 112156226453511) (lf 1044953873959813188) (lf 253959)) (node (lf 3288702993) (lf 100061598515254) (lf 3288702993) (lf 3288702993)) (node (lf 14497120404) (lf 1130517867491098672) (lf 14497120404) (lf 14497120404)) (node (lf 3219847) (lf 747678904554356756) (lf 3219847) (lf 3219847))) (node (node (lf 84023517546408279781031942) (lf 9150449837458353291292) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953559213) (lf 1035940071326974024) (lf 12953559213) (lf 12953559213)) (node (lf 12986944727638820388896) (lf 891794094777597960) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3260721) (lf 6493992586751244533782) (lf 3260721) (lf 3260721))) (node (node (lf 6375596055) (lf 13690830906) (lf 6375596055) (lf 6375596055)) (node (lf 13758931077) (lf 16844587016) (lf 13758931077) (lf 13758931077)) (node (lf 15638249700) (lf 909820588183601160) (lf 15638249700) (lf 15638249700)) (node (lf 3440993) (lf 101166881308704) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000375941) (lf 15033171979) (lf 1044939578966261808) (lf 10000375941)) (node (lf 26941055131661) (lf 1026915279752052780) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 138000520839200) (lf 6376005711) (lf 6376005711)) (node (lf 974935) (lf 828755799320117260) (lf 974935) (lf 974935))) (node (node (lf 1433759) (lf 123154631229530) (lf 1044957173836922968) (lf 1433759)) (node (lf 12282388627) (lf 9150593966940080570422) (lf 12282388627) (lf 12282388627)) (node (lf 8120901719) (lf 1130525565012131902) (lf 8120901719) (lf 8120901719)) (node (lf 3195149) (lf 7969741118750436147220) (lf 3195149) (lf 3195149))) (node (node (lf 5972959241) (lf 1008892084881145884) (lf 5972959241) (lf 5972959241)) (node (lf 105565935485086) (lf 112156226535500) (lf 105565935485086) (lf 105565935485086)) (node (lf 15369789603) (lf 909809593067159560) (lf 15369789603) (lf 15369789603)) (node (lf 3522875) (lf 891813891356016662) (lf 3522875) (lf 3522875))) (node (node (lf 6510092321) (lf 136352327729216) (lf 6510092321) (lf 6510092321)) (node (lf 1035941177349128326) (lf 138004682096648) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742797) (lf 15570763784) (lf 7315742797) (lf 7315742797)) (node (lf 3285391) (lf 891820483057057824) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4899020805) (lf 94567328989228) (lf 891820490707484740) (lf 4899020805)) (node (lf 130304007577741) (lf 918839882200645684) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714439) (lf 1130512369127571492) (lf 16040714439) (lf 16040714439)) (node (lf 141303956185305) (lf 7453340366678639755276) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 14026940557) (lf 10469687324) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091751) (lf 112157300195386) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765561280206010400794) (lf 1130534361910591562) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3490073) (lf 7969885233938512265236) (lf 3490073) (lf 3490073))) (node (node (lf 711654513434574986) (lf 112161729380396) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 9445602264933595545776) (lf 126450683035734) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1062977070778040484) (lf 999883785980035080) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3211591) (lf 7969903249436533407766) (lf 3211591) (lf 3211591))) (node (node (lf 15235080355) (lf 15033172054) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 1130534357749841932) (lf 1663051) (lf 1663051)) (node (lf 7449960495) (lf 936859778536783880) (lf 7449960495) (lf 7449960495)) (node (lf 3473785) (lf 130857453862944) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548883) (lf 9060401163) (lf 1044957170347261988) (lf 548883)) (node (lf 1368103) (lf 819749693805723692) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 1130496975025029142) (lf 44535388921869) (lf 44535388921869)) (node (lf 974965) (lf 7305577262904345001996) (lf 974965) (lf 974965))) (node (node (lf 112711552868493) (lf 9329000506) (lf 1071978769453793374) (lf 112711552868493)) (node (lf 11879702699) (lf 100060390441014) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 1130507971483648042) (lf 1728595) (lf 1728595)) (node (lf 7986733119) (lf 6051225691885624573972) (lf 7986733119) (lf 7986733119))) (node (node (lf 14161240211) (lf 8264961085922410414108) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261814) (lf 918839884214009920) (lf 136352328261814) (lf 136352328261814)) (node (lf 123160269275294) (lf 999876089398525960) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260711) (lf 747680004065984534) (lf 3260711) (lf 3260711))) (node (node (lf 103364630364300) (lf 12214288438) (lf 103364630364300) (lf 103364630364300)) (node (lf 14161633475) (lf 138000118751274) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288167) (lf 765703198936973320) (lf 135805324288167) (lf 135805324288167)) (node (lf 3490135) (lf 7969885237237047148570) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597603) (lf 425991) (lf 828759099868315690) (lf 1597603)) (node (lf 32438747488291) (lf 864785693569187884) (lf 32438747488291) (lf 32438747488291)) (node (lf 130306155323589) (lf 138001058578458) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859763) (lf 7674539165976971395084) (lf 1859763) (lf 1859763))) (node (node (lf 81605370723245044590002182) (lf 112157300195339) (lf 8191291226307494019142) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 918834385582129206) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641470535) (lf 138001461477438) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293443) (lf 882786895388737556) (lf 3293443) (lf 3293443))) (node (node (lf 100065692762246) (lf 1035913683047874588) (lf 100065692762246) (lf 100065692762246)) (node (lf 1564735) (lf 126450683002952) (lf 1564735) (lf 1564735)) (node (lf 141302345441489) (lf 999880487445102600) (lf 141302345441489) (lf 141302345441489)) (node (lf 3424565) (lf 828753600967917590) (lf 3424565) (lf 3424565))) (node (node (lf 14966579355) (lf 15301640250) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 138000520839176) (lf 1630279) (lf 1630279)) (node (lf 59930564976683) (lf 882802288551657480) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391845) (lf 127555160375328) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221666949) (lf 16644104312) (lf 7969885249331675054128) (lf 13221666949)) (node (lf 11068532859376786292748) (lf 94565114265644) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449731147) (lf 138001997414432) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 828759097855049740) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 136347495645195) (lf 1187857) (lf 1187857)) (node (lf 11363716796102272647188) (lf 918839882200645690) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 8120901705) (lf 1130517868833275972) (lf 8120901705) (lf 8120901705)) (node (lf 3326221) (lf 7674638249566820237332) (lf 3326221) (lf 3326221))) (node (node (lf 32437539397651) (lf 1116978477548650524) (lf 32437539397651) (lf 32437539397651)) (node (lf 35738356162593) (lf 1117004865827684428) (lf 35738356162593) (lf 35738356162593)) (node (lf 55531981545509) (lf 127553415331848) (lf 55531981545509) (lf 55531981545509)) (node (lf 3350935) (lf 1071957876451164182) (lf 3350935) (lf 3350935))) (node (node (lf 2885984291) (lf 15033172040) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453701) (lf 1130488178260787212) (lf 44535120453701) (lf 44535120453701)) (node (lf 892973) (lf 972881979022753800) (lf 892973) (lf 892973)) (node (lf 3457393) (lf 127556502716448) (lf 3457393) (lf 3457393)))) (node (node (node (lf 106507) (lf 105562444922932) (lf 999906881764573252) (lf 106507)) (node (lf 8707709976289488486564) (lf 5771952180) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523156041) (lf 1130534359360454692) (lf 44535523156041) (lf 44535523156041)) (node (lf 1153058410315186392) (lf 7969930265536739541004) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1543675923) (lf 126454307012636) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 125351037157434) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869853) (lf 1130534362313244752) (lf 6241869853) (lf 6241869853)) (node (lf 3293467) (lf 8191264177221939052564) (lf 3293467) (lf 3293467))) (node (node (lf 1286173) (lf 125355869110316) (lf 1286173) (lf 1286173)) (node (lf 1153027620096901296) (lf 1026943867054456922) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1892455) (lf 96760244731912) (lf 1892455) (lf 1892455)) (node (lf 3457353) (lf 8191327228716233981974) (lf 3457353) (lf 3457353))) (node (node (lf 1351717) (lf 16643981398) (lf 1351717) (lf 1351717)) (node (lf 58829979623499) (lf 1130494775867523092) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960551) (lf 972891874627551240) (lf 7449960551) (lf 7449960551)) (node (lf 3219847) (lf 7969759141945038684196) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 85771235573788) (lf 882806693175001126) (lf 1138821)) (node (lf 10847144912192639614982) (lf 94564040212524) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59928820162629) (lf 1130511268676403222) (lf 59928820162629) (lf 59928820162629)) (node (lf 974899) (lf 8191020978444014092300) (lf 974899) (lf 974899))) (node (node (lf 112711552966797) (lf 105559156588555) (lf 7674737355146901635140) (lf 112711552966797)) (node (lf 11745452199) (lf 100062672142390) (lf 11745452199) (lf 11745452199)) (node (lf 14564352197) (lf 1130517867088445482) (lf 14564352197) (lf 14564352197)) (node (lf 210014640521278) (lf 828747003763834900) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10537312403) (lf 85767947239452) (lf 10537312403) (lf 10537312403)) (node (lf 34638576115755) (lf 1026926274868363328) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332690051153) (lf 81366008102920) (lf 53332690051153) (lf 53332690051153)) (node (lf 3244331) (lf 882787994900365334) (lf 3244331) (lf 3244331))) (node (node (lf 2214846491) (lf 12214517814) (lf 2214846491) (lf 2214846491)) (node (lf 55530236715075) (lf 138002668888144) (lf 55530236715075) (lf 55530236715075)) (node (lf 135805189808295) (lf 891803990382395400) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440987) (lf 101166075904032) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409359877) (lf 475147) (lf 1071957877793341482) (lf 1409359877)) (node (lf 90068884532267570048622602) (lf 1026915279751938092) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1062963875027697860) (lf 1130514567479771162) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 958565) (lf 891789696731185164) (lf 958565) (lf 958565))) (node (node (lf 1433745) (lf 123154362794070) (lf 1044957172628963398) (lf 1433745)) (node (lf 864788446912544912) (lf 9150503894947532996662) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 103367511432038939215151174) (lf 138003206307928) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3449251) (lf 999880487445200916) (lf 3449251) (lf 3449251))) (node (node (lf 1543675913) (lf 8486421093999130017820) (lf 1543675913) (lf 1543675913)) (node (lf 4228341815) (lf 7114276936) (lf 4228341815) (lf 4228341815)) (node (lf 140752589668560) (lf 82465519747080) (lf 140752589668560) (lf 140752589668560)) (node (lf 3359031) (lf 6494019608349008805910) (lf 3359031) (lf 3359031))) (node (node (lf 999903581552459926) (lf 12885491776) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 56630151028807) (lf 138001997414408) (lf 56630151028807) (lf 56630151028807)) (node (lf 58830516477995) (lf 127555160375304) (lf 58830516477995) (lf 58830516477995)) (node (lf 3424615) (lf 111063023042592) (lf 3424615) (lf 3424615)))) (node (node (node (lf 73735) (lf 94561892663307) (lf 8191327243009885143088) (lf 73735)) (node (lf 130304007577771) (lf 1026915280154820652) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448523) (lf 138003205521440) (lf 14027448523) (lf 14027448523)) (node (lf 2039929) (lf 855785093665898508) (lf 2039929) (lf 2039929))) (node (node (lf 5435957261) (lf 136347495776267) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 105560230330426) (lf 34638307581975) (lf 34638307581975)) (node (lf 51133398212635) (lf 1130517868967493702) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260687) (lf 127555698065428) (lf 3260687) (lf 3260687))) (node (node (lf 50031738740763) (lf 9150593952646429409308) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691421881) (lf 112157300310092) (lf 106115691421881) (lf 106115691421881)) (node (lf 107598678076771388835266596) (lf 765696601867108360) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506497) (lf 7674728322658879438870) (lf 3506497) (lf 3506497))) (node (node (lf 3422904355) (lf 13690912844) (lf 3422904355) (lf 3422904355)) (node (lf 44535120453641) (lf 1130496974353940492) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676941) (lf 972885277557686280) (lf 15906676941) (lf 15906676941)) (node (lf 3391859) (lf 127556636950560) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1155211) (lf 6040223755) (lf 972886383511928902) (lf 1155211)) (node (lf 8707709976289488437388) (lf 1026932871938015284) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436448841) (lf 138001058676774) (lf 5436448841) (lf 5436448841)) (node (lf 1153058409375531192) (lf 6051207677487115059220) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 3422740499) (lf 7527046286976412385308) (lf 3422740499) (lf 3422740499)) (node (lf 100617327796375) (lf 126450683035706) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839366271999406604316) (lf 1130534363252768862) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3178785) (lf 1044949472692011028) (lf 3178785) (lf 3178785))) (node (node (lf 15944730714125) (lf 12214255668) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 1117018059967332442) (lf 5033746499) (lf 5033746499)) (node (lf 65428391780391) (lf 108856349032456) (lf 65428391780391) (lf 65428391780391)) (node (lf 3244363) (lf 101165404782618) (lf 3244363) (lf 3244363))) (node (node (lf 55528894341157) (lf 868442) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291179273090748661770) (lf 1130507970007253012) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040902862) (lf 127557845057544) (lf 16040902862) (lf 16040902862)) (node (lf 3441021) (lf 7969786163542802956324) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1138823) (lf 85771235835932) (lf 972878685722574886) (lf 1138823)) (node (lf 127005875364007) (lf 819749697295401004) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344827939109294114947084) (lf 1130522263792844822) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056439) (lf 6051207673089068548108) (lf 2056439) (lf 2056439))) (node (node (lf 7527046286980976582794) (lf 6040387595) (lf 1044946177378304068) (lf 7527046286980976582794)) (node (lf 16040452263) (lf 8486367065097252634678) (lf 16040452263) (lf 16040452263)) (node (lf 14497235140) (lf 1130507971886301232) (lf 14497235140) (lf 14497235140)) (node (lf 141303889002688) (lf 7969687075554907602964) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 3691175955) (lf 864776896133988380) (lf 3691175955) (lf 3691175955)) (node (lf 1414164371814629418) (lf 1008911876761583680) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332287299617) (lf 792714901499052040) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457325) (lf 999881586956828694) (lf 3457325) (lf 3457325))) (node (node (lf 2080595991) (lf 126456051843126) (lf 2080595991) (lf 2080595991)) (node (lf 13758931139) (lf 81371712356360) (lf 13758931139) (lf 13758931139)) (node (lf 9076870068535266164902) (lf 127554489204744) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178845) (lf 891803990382395424) (lf 3178845) (lf 3178845)))) (node (node (node (lf 2483134469) (lf 13690830855) (lf 936849889374634032) (lf 2483134469)) (node (lf 94569476931722) (lf 8486421102795223040044) (lf 94569476931722) (lf 94569476931722)) (node (lf 1062963875027648652) (lf 1130534358689366042) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8121147495) (lf 828752500785184780) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695883) (lf 7114244107) (lf 8191327260602071187536) (lf 1695883)) (node (lf 3691421747) (lf 1008906378532306998) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769431) (lf 1130512370872401982) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178761) (lf 7969732111551181389844) (lf 3178761) (lf 3178761))) (node (node (lf 5972877321) (lf 1008892084881113116) (lf 5972877321) (lf 5972877321)) (node (lf 106115691372703) (lf 1117015860944044104) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181475939) (lf 101165136265224) (lf 7181475939) (lf 7181475939)) (node (lf 3391803) (lf 7969786155846221561878) (lf 3391803) (lf 3391803))) (node (node (lf 6509830173) (lf 123158187999296) (lf 6509830173) (lf 6509830173)) (node (lf 98531217785703672605851654) (lf 138003205521416) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13355929156955920744490) (lf 111063023042568) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3441003) (lf 15570763808) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1237127) (lf 94567060389932) (lf 936853188446388286) (lf 1237127)) (node (lf 103915728511141) (lf 1116992771199516724) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893198023) (lf 1130496975964553252) (lf 13893198023) (lf 13893198023)) (node (lf 206716307144792) (lf 936849886958714892) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 3288604689) (lf 10469457948) (lf 3288604689) (lf 3288604689)) (node (lf 11437512780695877238806) (lf 136347495497786) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 50033349713947) (lf 1130534361642156102) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277079) (lf 7305793440084505690132) (lf 3277079) (lf 3277079))) (node (node (lf 85232590957989897477251082) (lf 100067101294636) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 141300197744817) (lf 9150611993433217990732) (lf 141300197744817) (lf 141300197744817)) (node (lf 130307766132901) (lf 891797393312530440) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195205) (lf 7674737329858134196246) (lf 3195205) (lf 3195205))) (node (node (lf 12013838499) (lf 126457528238156) (lf 12013838499) (lf 12013838499)) (node (lf 48933166948361) (lf 1130512367516958732) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 936857579513495560) (lf 1957999) (lf 1957999)) (node (lf 3375481) (lf 999917870841004064) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1155085) (lf 112159514787898) (lf 936859785516154954) (lf 1155085)) (node (lf 4228259887) (lf 136347495612468) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573325) (lf 1130514568285077542) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056429) (lf 7010438369321756573716) (lf 2056429) (lf 2056429))) (node (node (lf 10134659219) (lf 85765799706652) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 918839882200711232) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338135) (lf 693631310173929480) (lf 6510338135) (lf 6510338135)) (node (lf 3293473) (lf 1071984264596013076) (lf 3293473) (lf 3293473))) (node (node (lf 10478164982626875818004) (lf 13690830900) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 6644392003) (lf 1117018059967381604) (lf 6644392003) (lf 6644392003)) (node (lf 13208400242012121219110) (lf 122052099178504) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457357) (lf 828753601236353050) (lf 3457357) (lf 3457357))) (node (node (lf 125905692565667) (lf 15033253984) (lf 125905692565667) (lf 125905692565667)) (node (lf 927853687049044106) (lf 936830094205911060) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131407076245678) (lf 5534689831825006821388) (lf 131407076245678) (lf 131407076245678)) (node (lf 3359103) (lf 936849888569327652) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 548871) (lf 3506559) (lf 1044949473765752868) (lf 548871)) (node (lf 125355399856260) (lf 15435907174) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388921925) (lf 137998775877654) (lf 44535388921925) (lf 44535388921925)) (node (lf 202317522370640) (lf 6493920523659648335884) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 81000834017453136398098442) (lf 126452897726522) (lf 999917876880851032) (lf 81000834017453136398098442)) (node (lf 4228243495) (lf 125351439925300) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322190992) (lf 1130534359494672422) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 140754267504828) (lf 7969669061156398088212) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 12013723795) (lf 1026906483658752028) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184567) (lf 918839883140268096) (lf 136902151184567) (lf 136902151184567)) (node (lf 15034212558) (lf 101164465094664) (lf 15034212558) (lf 15034212558)) (node (lf 3162407) (lf 7969687076654419230742) (lf 3162407) (lf 3162407))) (node (node (lf 103914386137229) (lf 15435874356) (lf 103914386137229) (lf 103914386137229)) (node (lf 13624729795) (lf 16845283360) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 101166075904008) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359063) (lf 972878684917268506) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1335435) (lf 11543085063) (lf 7969930279830390702118) (lf 1335435)) (node (lf 25841543503907) (lf 94565114003500) (lf 25841543503907) (lf 25841543503907)) (node (lf 130305886871749) (lf 1130494776270176282) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056403) (lf 828747003226963980) (lf 2056403) (lf 2056403))) (node (node (lf 385055) (lf 112156226453515) (lf 1044957172494745668) (lf 385055)) (node (lf 4362477585) (lf 1008906378532159542) (lf 4362477585) (lf 4362477585)) (node (lf 52232775721031) (lf 1130525564072607792) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227907) (lf 792714901499150356) (lf 3227907) (lf 3227907))) (node (node (lf 100615985488019) (lf 918820090991411228) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953559197) (lf 112157300195400) (lf 12953559197) (lf 12953559197)) (node (lf 123710025179345) (lf 909808493555515400) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309873) (lf 828752501456273430) (lf 3309873) (lf 3309873))) (node (node (lf 6375858207) (lf 704570) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311429) (lf 137999715434504) (lf 125907840311429) (lf 125907840311429)) (node (lf 16644907238) (lf 999892582073188360) (lf 16644907238) (lf 16644907238)) (node (lf 3490145) (lf 882802288551657504) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074117765) (lf 15301640203) (lf 7305793455477668479024) (lf 11074117765)) (node (lf 24741897609229) (lf 94565114232876) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 16845832224) (lf 7449747535) (lf 7449747535)) (node (lf 974903) (lf 7010528436916257636364) (lf 974903) (lf 974903))) (node (node (lf 1695903) (lf 125351037190155) (lf 1071984269159415896) (lf 1695903)) (node (lf 100067571941522) (lf 1026920777712959542) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526963769417) (lf 138004280098878) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244301) (lf 6494019607249497178132) (lf 3244301) (lf 3244301))) (node (node (lf 1261056276323024916) (lf 1026906483659063324) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 864796144030826654) (lf 1008918473160179788) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007363) (lf 936831191234035720) (lf 15504007363) (lf 15504007363)) (node (lf 3244351) (lf 936849887629803542) (lf 3244351) (lf 3244351))) (node (node (lf 87046201075363972919820304) (lf 13690830920) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 126457193447558) (lf 666609718516678668) (lf 126457193447558) (lf 126457193447558)) (node (lf 7315742765) (lf 130854232637448) (lf 7315742765) (lf 7315742765)) (node (lf 3375473) (lf 936856480001851424) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4899086345) (lf 3892740107) (lf 909834889216999492) (lf 4899086345)) (node (lf 103915460010125) (lf 105559156588596) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845519) (lf 1130514568150859812) (lf 16040845519) (lf 16040845519)) (node (lf 141303956185273) (lf 7969876222341210996748) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14027202705) (lf 10469720092) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091735) (lf 1117004865827602490) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287405265141786) (lf 999913474338046032) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3522841) (lf 8191246162823429537812) (lf 3522841) (lf 3522841))) (node (node (lf 86871888846986) (lf 11543429164) (lf 86871888846986) (lf 86871888846986)) (node (lf 1153027620231151800) (lf 7114276950) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1044961022799544484) (lf 127553683800072) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3227975) (lf 7969930271034297679894) (lf 3227975) (lf 3227975))) (node (node (lf 12013887651) (lf 15301640278) (lf 12013887651) (lf 12013887651)) (node (lf 50033081294923) (lf 1130485979774369812) (lf 50033081294923) (lf 50033081294923)) (node (lf 909415) (lf 972888576092618760) (lf 909415) (lf 909415)) (node (lf 3506553) (lf 828753601907441700) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548899) (lf 774704906874748956) (lf 828755801064947750) (lf 548899)) (node (lf 56628540137507) (lf 94561892728876) (lf 56628540137507) (lf 56628540137507)) (node (lf 42336231399437) (lf 1130500273559961622) (lf 42336231399437) (lf 42336231399437)) (node (lf 958547) (lf 7453151215494289850380) (lf 958547) (lf 958547))) (node (node (lf 95118293049477) (lf 136347495383051) (lf 130857454469230) (lf 95118293049477)) (node (lf 11879702695) (lf 100061598400566) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 1130511270018580522) (lf 6107619411) (lf 6107619411)) (node (lf 7449862207) (lf 6125012668180596998164) (lf 7449862207) (lf 7449862207))) (node (node (lf 1220629) (lf 8412535038512355262492) (lf 1220629) (lf 1220629)) (node (lf 16644513974) (lf 9150503900445091135552) (lf 16644513974) (lf 16644513974)) (node (lf 123160269275294) (lf 127552744161288) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309863) (lf 792716001010778134) (lf 3309863) (lf 3309863))) (node (node (lf 846763051944411276) (lf 105565330604086) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235375299) (lf 138000521404464) (lf 15235375299) (lf 15235375299)) (node (lf 128108608413863) (lf 792724797103849480) (lf 128108608413863) (lf 128108608413863)) (node (lf 3539287) (lf 1044943975536443418) (lf 3539287) (lf 3539287)))) (node (node (node (lf 7158066364012550996100) (lf 425995) (lf 7010555475006696325162) (lf 7158066364012550996100)) (node (lf 58827831894059) (lf 9150449846254446313516) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724033677) (lf 1130507970409906202) (lf 114912724033677) (lf 114912724033677)) (node (lf 1728691) (lf 7969687071156861091852) (lf 1728691) (lf 1728691))) (node (node (lf 1187979) (lf 1117004865827602439) (lf 1044949476047454278) (lf 1187979)) (node (lf 864788446912544912) (lf 8265060179407863906358) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 47834326425623) (lf 138001998348358) (lf 47834326425623) (lf 47834326425623)) (node (lf 3318163) (lf 891794094777696276) (lf 3318163) (lf 3318163))) (node (node (lf 100066162565254) (lf 85769021095964) (lf 100066162565254) (lf 100066162565254)) (node (lf 35738356244535) (lf 7114244168) (lf 35738356244535) (lf 35738356244535)) (node (lf 1153045214564909264) (lf 127553281097736) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3473717) (lf 7231871356900223533078) (lf 3473717) (lf 3473717))) (node (node (lf 12819095703) (lf 15435874362) (lf 12819095703) (lf 12819095703)) (node (lf 47833655337027) (lf 16845832200) (lf 47833655337027) (lf 47833655337027)) (node (lf 61030076801099) (lf 891809487940616200) (lf 61030076801099) (lf 61030076801099)) (node (lf 3424613) (lf 104465953177632) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221798021) (lf 16644137080) (lf 8191246178216592326704) (lf 13221798021)) (node (lf 11068532857727317475340) (lf 1116987273641672748) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6375989319) (lf 138002265882656) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 7010555458514021908492) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140957193) (lf 123152416636939) (lf 1140957193) (lf 1140957193)) (node (lf 1387172460461588500) (lf 105558888153146) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16711950553) (lf 1130525565414785092) (lf 16711950553) (lf 16711950553)) (node (lf 3162383) (lf 1044931880505704468) (lf 3162383) (lf 3162383))) (node (node (lf 50029725442067) (lf 8412724189696705167388) (lf 50029725442067) (lf 50029725442067)) (node (lf 175926223028272) (lf 1008918473160212556) (lf 175926223028272) (lf 175926223028272)) (node (lf 13134604257418382426180) (lf 1071939182068416520) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3408193) (lf 7969849206241004863510) (lf 3408193) (lf 3408193))) (node (node (lf 2886000675) (lf 15301640264) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964805) (lf 137998104789004) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693645) (lf 127556100014088) (lf 7315693645) (lf 7315693645)) (node (lf 3482023) (lf 936857579513495584) (lf 3482023) (lf 3482023)))) (node (node (node (lf 221195) (lf 4832264203) (lf 127556503666756) (lf 221195)) (node (lf 8707655931444491223180) (lf 136347495497780) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465229) (lf 1130496976098770982) (lf 5436465229) (lf 5436465229)) (node (lf 1153058410315186360) (lf 8191327223218675843084) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1812111379) (lf 10469851164) (lf 1812111379) (lf 1812111379)) (node (lf 135802102669463) (lf 136347495612474) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321741) (lf 1071975466422616152) (lf 6510321741) (lf 6510321741)) (node (lf 3326235) (lf 1044946174157078548) (lf 3326235) (lf 3326235))) (node (node (lf 18143888236565) (lf 126455380754476) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 1035951066443415642) (lf 1597507) (lf 1597507)) (node (lf 61029808365607) (lf 12348293128) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490121) (lf 1044953870872805398) (lf 3490121) (lf 3490121))) (node (node (lf 29140078338083) (lf 15033172058) (lf 29140078338083) (lf 29140078338083)) (node (lf 58829979639883) (lf 1130496974890811412) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076833871) (lf 999913472794427400) (lf 61030076833871) (lf 61030076833871)) (node (lf 3375485) (lf 1044928583044513828) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1204357) (lf 864776894657298443) (lf 891813892429758502) (lf 1204357)) (node (lf 10847144912193109417990) (lf 1116987273641361452) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388872717) (lf 1130512368188047382) (lf 44535388872717) (lf 44535388872717)) (node (lf 811059) (lf 1044916486805815308) (lf 811059) (lf 811059))) (node (node (lf 6346382602072256233604) (lf 105560230330379) (lf 7969885260326791331908) (lf 6346382602072256233604)) (node (lf 12819226795) (lf 1116992771199549494) (lf 12819226795) (lf 12819226795)) (node (lf 14564352149) (lf 1130525563669954602) (lf 14564352149) (lf 14564352149)) (node (lf 17249018081) (lf 7010456383720266088468) (lf 17249018081) (lf 17249018081))) (node (node (lf 10537312389) (lf 1026906483658801180) (lf 10537312389) (lf 10537312389)) (node (lf 34638576115739) (lf 105560230543424) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332690018385) (lf 738671705165299720) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260715) (lf 891795194289324054) (lf 3260715) (lf 3260715))) (node (node (lf 2214846487) (lf 12214550582) (lf 2214846487) (lf 2214846487)) (node (lf 55530505183301) (lf 138003608412254) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870068535266394310) (lf 936839987327189000) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473755) (lf 972867685371379744) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483101701) (lf 12886007872) (lf 7969876238833885413418) (lf 2483101701)) (node (lf 90068884532267569981440010) (lf 1116987273641525292) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 936861435992506508) (lf 1130517866014703642) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 958517) (lf 909804095509102604) (lf 958517) (lf 958517))) (node (node (lf 1695889) (lf 123151745466379) (lf 1071984267951456326) (lf 1695889)) (node (lf 105564995960976) (lf 1008906378532274230) (lf 105564995960976) (lf 105564995960976)) (node (lf 103367511432038939215151126) (lf 138003608961118) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3482023) (lf 127553281196052) (lf 3482023) (lf 3482023))) (node (node (lf 5972877333) (lf 918820093004709916) (lf 5972877333) (lf 5972877333)) (node (lf 4228341807) (lf 136347495645256) (lf 4228341807) (lf 4228341807)) (node (lf 140752589619408) (lf 738672804676943880) (lf 140752589619408) (lf 140752589619408)) (node (lf 3408183) (lf 7969759134248457289750) (lf 3408183) (lf 3408183))) (node (node (lf 2214846493) (lf 112163071557696) (lf 2214846493) (lf 2214846493)) (node (lf 56630687899719) (lf 138002265882632) (lf 56630687899719) (lf 56630687899719)) (node (lf 13355938164705535475786) (lf 104465953177608) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3457383) (lf 114361557975072) (lf 3457383) (lf 3457383)))) (node (node (node (lf 188423) (lf 94567328596012) (lf 882809992917844030) (lf 188423)) (node (lf 95119232770189) (lf 1116987273641803820) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 138003608223776) (lf 14027448519) (lf 14027448519)) (node (lf 1693419988264583256) (lf 882806691430170636) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 2214731785) (lf 94568469331996) (lf 2214731785) (lf 2214731785)) (node (lf 65424633159703) (lf 1116998268757737530) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232909905995) (lf 1130522267014070342) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293455) (lf 7453340371076686266388) (lf 3293455) (lf 3293455))) (node (node (lf 50031738707987) (lf 1026906484061798428) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691421873) (lf 1008918473831350348) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108474425541) (lf 792718200033984520) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522881) (lf 7969876227838769135638) (lf 3522881) (lf 3522881))) (node (node (lf 6644129827) (lf 13690945612) (lf 6644129827) (lf 6644129827)) (node (lf 48933166964745) (lf 1130500272888872972) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676909) (lf 999906875724562440) (lf 15906676909) (lf 15906676909)) (node (lf 3473779) (lf 972891874627551264) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1269899) (lf 136347495333899) (lf 999907981276201030) (lf 1269899)) (node (lf 1433647) (lf 1035940071326974004) (lf 1433647) (lf 1433647)) (node (lf 6510223437) (lf 1130507971215212582) (lf 6510223437) (lf 6510223437)) (node (lf 893021) (lf 6124994653782087483412) (lf 893021) (lf 893021))) (node (node (lf 5570224147) (lf 774704903854850076) (lf 5570224147) (lf 5570224147)) (node (lf 105015642742935) (lf 7114276922) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 138004683096174) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 8191327227616722354196) (lf 3211553) (lf 3211553))) (node (node (lf 51129237069845) (lf 475188) (lf 51129237069845) (lf 51129237069845)) (node (lf 5570617411) (lf 126450951569498) (lf 5570617411) (lf 5570617411)) (node (lf 61029808136231) (lf 111055640723464) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260747) (lf 855768595756744730) (lf 3260747) (lf 3260747))) (node (node (lf 55528894275589) (lf 16643981402) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291233317385855918090) (lf 1130511268542185492) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16040902830) (lf 1071975465952673800) (lf 16040902830) (lf 16040902830)) (node (lf 3473789) (lf 1044931881579446308) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1204359) (lf 85769020735495) (lf 999900283486847014) (lf 1204359)) (node (lf 819750800901554310) (lf 9150404810258172526636) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344827939109294114897932) (lf 1130525562327777302) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2023651) (lf 6272568601973985820684) (lf 2023651) (lf 2023651))) (node (node (lf 7527046286980775231620) (lf 123154362794056) (lf 7969930296323065118788) (lf 7527046286980775231620)) (node (lf 16040583343) (lf 864791191127326774) (lf 16040583343) (lf 16040583343)) (node (lf 14497235092) (lf 1130511270421233712) (lf 14497235092) (lf 14497235092)) (node (lf 3162371) (lf 8191048004439824875540) (lf 3162371) (lf 3162371))) (node (node (lf 3691241495) (lf 8412580074508629049372) (lf 3691241495) (lf 3691241495)) (node (lf 1414164371814629402) (lf 1026926275271098432) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12986944728738600517712) (lf 101165002031112) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522861) (lf 127553415413782) (lf 3522861) (lf 3522861))) (node (node (lf 4228112411) (lf 12214681654) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 137998641561608) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 792726996127137800) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3318163) (lf 972868784883023904) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 13690830859) (lf 972878686393663536) (lf 4630618117)) (node (lf 95668988559498) (lf 918828889097732140) (lf 95668988559498) (lf 95668988559498)) (node (lf 1695823) (lf 137999715434528) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 7010501415318493364236) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302663) (lf 136348502523990) (lf 1044953874765119568) (lf 1302663)) (node (lf 3959857203) (lf 1026920777310224438) (lf 3959857203) (lf 3959857203)) (node (lf 6510288983) (lf 1130514569895690302) (lf 6510288983) (lf 6510288983)) (node (lf 3211529) (lf 6494001592850987663380) (lf 3211529) (lf 3211529))) (node (node (lf 2214764553) (lf 1026906483659030556) (lf 2214764553) (lf 2214764553)) (node (lf 864796144030826654) (lf 1117018059967332424) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7181492323) (lf 855766396733407240) (lf 7181492323) (lf 7181492323)) (node (lf 3440955) (lf 8191147084731138834454) (lf 3440955) (lf 3440955))) (node (node (lf 53328528777233) (lf 125357211287616) (lf 53328528777233) (lf 53328528777233)) (node (lf 98531217821735768226848774) (lf 138003608223752) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941613) (lf 114361557975048) (lf 1941613) (lf 1941613)) (node (lf 3457387) (lf 130854232637472) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1368199) (lf 94563771711499) (lf 972881985465417790) (lf 1368199)) (node (lf 97318390243469) (lf 112155286782004) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 1130500274499485732) (lf 14966972619) (lf 14966972619)) (node (lf 141303956299961) (lf 972878683977744396) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 5436088337) (lf 105563585773596) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091763) (lf 112156226453562) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765570287955625001034) (lf 1130517869235929162) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3293463) (lf 7674728321559367811092) (lf 3293463) (lf 3293463))) (node (node (lf 85232590957989897410068490) (lf 11543199788) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115557171377) (lf 1035940071595622476) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108474179749) (lf 909811792090447880) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227973) (lf 7969885235038023893014) (lf 3227973) (lf 3227973))) (node (node (lf 15235063971) (lf 13691076684) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852041) (lf 1130514566540247052) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449960551) (lf 972886377069330440) (lf 7449960551) (lf 7449960551)) (node (lf 3408249) (lf 127557845057568) (lf 3408249) (lf 3408249)))) (node (node (node (lf 42334217805837) (lf 5771837451) (lf 972888582535184458) (lf 42334217805837)) (node (lf 7449485359) (lf 125351037190196) (lf 7449485359) (lf 7449485359)) (node (lf 123709085556881) (lf 1130517866820010022) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056381) (lf 7231799298206673846292) (lf 2056381) (lf 2056381))) (node (node (lf 10403094675) (lf 864776894657495068) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 105558888218688) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376087639) (lf 76967961526280) (lf 6376087639) (lf 6376087639)) (node (lf 3178789) (lf 693636808134836246) (lf 3178789) (lf 3178789))) (node (node (lf 10478164982626875768844) (lf 704564) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 13356277955) (lf 1117019159479009382) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777123) (lf 15569518600) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490125) (lf 855785094605422618) (lf 3490125) (lf 3490125))) (node (node (lf 125905692565637) (lf 136354475212896) (lf 125905692565637) (lf 125905692565637)) (node (lf 113263389532298) (lf 1130517865612050452) (lf 113263389532298) (lf 113263389532298)) (node (lf 131407076245678) (lf 5682263784414951669772) (lf 131407076245678) (lf 131407076245678)) (node (lf 3383707) (lf 127555698196516) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p36634 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30cc8898c34a353020415486c50d4b1fb4391420da326082c14d805f0cfe0b941a08349043e0d2c05c80c7032606cc0d5802d039207640c68403041a1a946228c2b17ae317c6448ca7194605c426d824711ed1a9602b91ad23521a94121824517a146a602b91a8a35b19fc0c68bd518ba30a46218c93192e092c0b884db11ed08360d780b90416083460640078536017c00381d9235a45468a881af2381471e2f089c2a38b1b6c8e1c7db0da547066088baf0272311a8a8c29b0cfe19ec8a851bf8c0a2ee2393c6af0e4d46f63028c36a37746e461c81a5180946e60ce81a1183d46de00283bca36b16cc60c51b380de01c461451af81c203645dc51a7808e0802003c29b0cfe19ec003834506920b941b64007835e001c6048c3f02722e9a003c1af000e31146078139175921862d984db13e9001e8bf829b00ea469c0038861039a06ac0d781b30326031c33f867d04da017c12191ad235d46c62588124a35f01d43028c111966015c3529179196146b6172821e90c30a6c02f821f05ca322a375c7c50dd51a961428071089a16cc52682330e261a9436880ad01ba308c26d8c56841b00a48c0802d018e06cc0d78403181e30246028c19183e090c2d984db1499001e33f867d053601d48d3826d22fe001c172821b041a21843598c8aa35719fc33d80b322a121862f38a068d6708ac2f689ae841b25c42f6896e800f00a48c0802d003219fc33e829b00ea469c136820d065a0d048ab83490696026c04b80c7032606cc0d7840502da100c0038c0f181a301c60f8c09180a306413f807101ba114c26d824310c245a2003c67f0cfa09b402b8007235216cc359899ea3530a140388ca318ce313c670824301ba114c8b446b38b6625c44d889f50582191c16c87370d661cf418f84db18d6090c6534007988632246148c971926037413f806f01e6114c26d8006a34f078411f51a5839a01c4217842519a2339402183730021468e1ac91a185ca0d028cfc2d106964662886d10d0551467613d8059015a45a4369834b0d520d04385919b85a208428ccc2a9221a08428cbc7eb0e0d46563f686e8a32719fc33e827104ea01e414b919183b608fa8c7c405222610a42128cdd19a233b41b883cd0eee33d48c6c45f0a21462e3f587628eef110c02d81a1015a1b3c36986a10d521e043b3847b09f20eea355c7ed0da1001e0ad86e90dd61a9435586d10eee02b400383f2a2ff45fc65c51898dd61f143bb5167815a459c37a518780ee059a8b1d16302e201d45f2518586920a441b6515b8c52187402e805f0602456a8bfd17f018246128bfd17f230b31645e29185035e460a8c2c34905ce460e09c8c20a30306ac8a2517f818a45fc62c8bc5027e04e46018c2101fa04a28bfc2e71842316409c8bc4a2fb1f14386517b880a0fca105c079041545e621283fea1fb01ec87e51778d5e1c3a8bac7f30f7545ce1738128a2e3038c159516f8e1e02b435786d684170a5c11d420384060064105516b80ee45aa052c0a7014a45b60e78210a2d704140b55169855202b439091678fd61b3a8b2c0e105521c8435086cf015a1104221915ca2c705b40b7817118062f948b0c045012d457e227844b22bb33748898ce4a2b702fc0608348a2b325a427f8966a2af02cc8aac0b50691454e02f829b03b2087a3e6c05f0536076411046b78d6e1f328a8c36d0689453e31d869321a7434c32b514d80c20dfc1e3514b803600b4100514989fe29228a3c6930d771ff435d87ef8fde19e28a2c07702d5450e2318510a1ab18ec86a434386fe19ec28583c508c614ba1a0c343018a0d02894c0c706891e9626384790f490796894873a83c7078c0f28630a2470c9c891514189e206f4290513f8c7a195a89ec15102f944ee31d8694a24f449c39d51398fbe1cae3f9872a8d6b1f8435a8751069d44de32483b7096944d60d9912d068944ce3288699060e19c2898c6470d2944be0e283508e6b1ffc39a512d8192143a895c7fd22531ffc394472d8596077e33c81df0e591b9609182da8d731ae437247918ffe1e42893c7ff0fb91ce635a873905b51e1e3ff8786a24b1f8c396512381160632890c64d097e447e09184b6a23b0a5411c511b8baa0e8c21a5119899e1a5c33651178d22181c3fe87ff0f8d1e9632b848b8a3e1f843f187a48903120405b848aa22b040408c511380f611741c38402a22303f408c46758d2e19d2887c1190052081a886c7070fd61c82885c3250d0d44261e98de2a20f01841e151058b02162c3185103817a030c01751018cf21ebc0efc7e30fe907760ee81df0c6143fe03d8bbf21fb117c20150fb88ce032a87cc64f0ce543de22c848921eb02cc28650f3976e136c5df43fb80f60e041fd450b88ae01841bf83c48a0f142c063850687f7108422a83faa1e3115c1e150ef8cf20d3c3f887f30e9d43b62ec862721d70ca434350e9864e1a1a873c4eb07da1714872c4df0cf21e44871c7ff0fdd438614c823aa1bf18cc32c855121bb1f7c3d6c7f30f59436e31390d98bb21a1a86bc4e909c1435632c869321a71f74868c7ff0ff905960868164a19f18cc320865a8bcb1244249802e8bc7178c2f280aca19b1734151860aa1970b04197831c956f13a427c848f09bd10662e584ef08312a9e5538aa3098e2ada553c4bd09822a9a32bc6330cad432623a847916b1) (ReplayFast.packedGroup 6 0x443cf86aca50b45ac9425297983e1a3c6105295851e087a949c659252319e43ef87f30fe14a3e1d18568a2cf459c0e3528da51a301c0a28ba0a51b04f409d8ba498ab307462a813917794a2e335830ea513017407e812ca50f0a4c8865285818e06b460f868f24ff17ec610527b8c7619620b3c07702d6059c33f8029002e03fc100825f032101ae0358c70a41f20043c9c7f30f251f863f187e0a2b31b5c0564beb985e45ac609465b936219fc33d9159065a0cc419a89c3133e0d9c1838a0b131218cc31d82bf0cb62fac93d920f059549ee33f810f022604fc477818b22d62e825f5c307141618cc4c4927b227249fa32dc9b122b20cd44cf867f0cf60cb419889c306ce262415f8307141618ec31989f5184645ac603928717d60b2c07f8733228a1d640d687e918ae196c27d84b925094a1e09a8ba4a50b14cc4fe528398224a068b58c2ca2b326c44fa89eb0c8a13fc34a88010fe61cf48ac527f8c6e04cc165527d8c6e0afc165527b860e282c31d813b0cb549e62018cbea4e708fc6465271869649cc9384a2d944e0cc45165277a4e62b5293ac359185949ce19a8331153d49c61998a94a4df08dc38a87db0e1649b68ec926b8ada17d2934c64509fa1a52933c2bf0591499665f844d1991498603b9260a4c706ac1a45261847a08ec01480c5228945ae0d4916aa4bf01dc07f818102d149761608335063d496e09c923b826a2faa8acc31f057e26228a4c29f221b116c2fd47fd8ffe1ff489d4827904e48ea527cc290b6630d2521d0f31745209e10591590c3a18a414f8349221a290c180916b236646c41a2834b12be25a441385fb087e118422d84670a0645a40708ce919be136c61b450382aa140c61c4a43853e45641a4910d065a0bdc2fb85930b12304492c8cb70c3a19ec33785dd0bf6116c5219149149d290e65b867b19b633ac8a784b10972145c2978a42a4b3119c2fd5159a21a06cc8ac8cb6a4af12c407991c4a4ab116c06551b184f209ec637420d80ae325c648820d034a46c290fc37500214436150910d00d60a7c929925505ca487a92ad10d054201ac923c29f248e0d22929c1af05ce0d22928c29f0bf5493e07f9180a2c302cc05c9160a49b49349278bc902de2f32927c17902e22fa2926cbeb184605d45e752178c6e485a925c133173d45ce02e81af22e549269198c42a21b48ec14f910d248f031c2fd510da4760a7c908910d04f601641a2834b105645a421f85faa21b48ec14f827b0416064c050923906920d14168834b221a0292922cc4f032e306290bc2bf242d48ee91a8970a41b48346028195180d48e60c98c43032a065c614916b181948d62f0917ea33b0a848ce520b846602b4355871298bb31749058bd4a33b48d48bf806b243648e48ce844d08a21a828ced17f00d6486c91a923901ba46745d580710d51467603c8297047608fc1208029039246048ce806f174548e606e923900f20a5c11d823f23260084014802d230248ec91b806f0272301291dc43f088e1134229840319be338407281b3019548e691d9239089a1144920924382723062920d113247f04e460b523d9926444c648523b80e248ca91cc0dd0d5248ce09c8c0c8d53016413f80ad0da61aa43859232a46b01ac8bf80070c4a18749089235189e444c2cf8c4d140f15dc2f08a06a46b016413f8073089a02b436986a90e1648d4621923780f20a5c11d823f048207248ce523580b209fc919c5e723b148c61ff9213080a00cc041522f839e15dc10c522d80b245b410b8577192148ae0569229a38645b2913c7db0e1548966068bef026a2eaa62ec24b048a3172911c60518a5486e0d782e723a51b063ed86c0a3a7017409746a1976e444c5da406ba2fe09fc003922500d6488c02e81af05ce0d041a4834b0176032414b8c6f025245ac6138c41032a486c33f802b01fa100c5f6818b18fa05bc2d9881f129602b426d86cf19061a8428686f50a26071a035c06b00de01c46138c6f0356474a912c0d91751488e003921f9816487c62052218c0a31fa90fc139175148762d98c7ca4371134228921998fa444c63d51c580ae02b48e28124a42f0b240f2831e8e771ffc39d51af81b2034c8d79179173548560638348a42701ec88983ff17ba109466a521181ba03645d2520fa2721962906c197033a308a905c24317a1482663e857719a5481e3f686c4a40b0b448b65203984e30d42bb91131865438e30d867921c61f4a35dc6bb0d29480686887aaa3ff03948fec047012d47ee0388059039e476411991f98e1247de3f68712a387470c38551f580b247628f9c19502e202b404191f18d9e1fac36151ef8bc22be28f6c0330d5e01a410986bd001e1a843b183bca2f311548bc51b7889a114466946b18ed602b435886d88d5f1c1c38786a10d5e1af43b491b6a3d71aa48f4c6d30159479e05686cf0da61a8435486bd0ece46de8db8068a3cb02b41de86d323c71f6c3b351e184ae08ea8efc05900b631ea8eec27f0c0a31fc66a91d908a21c3c3578769077a0dd48c68cdea3b7072411f51d9839e084a8bcc07522f1475e1ba84b1078147562bb83bca3a7451414b91d1805208fa8e7c059042245b40e48c89239b0a5c11f51cb889a11448e4cca3222632828e0c5b306ea136c1fc5151a2263362106c0eb01e646046144007a2fe001c1069150a35b)) (q (ReplayFast.packedGroup 6 0xe04235917924824acc9588bdd02e248c2959c06f18f22f4c01c817101054ac602a927f8aee4762920c0551882313462591d58aee4c328b7c0b9018e018c0d784530326015403780ad0da21fb437487130ee61b7c201836f22261b4c3ed876722de31046298c4d07aa47528b7c0630172031c0d784530326015403780ad0da21fb437487130ee61b7c1ff840522261b3c3f587810d1e330465e851b07aa11ea36fc06f08a6064c2f7868f18ee49cc5c88cbf09b616cc57b823307ee0fe418d86890dbd17be2f78c48970b16cc57b46cb80c606bc2f19285018a035c06c80cf01b6308c6248c5718b231145e78c5325b645e462185ef989e0c642d984db15ed018e2f18063250a064c06280b900aa30146058c1f00de1b2c97a85ef181a08fc016932518420a245c2874701b2033c97b8c0e970b031c05f856d0aee0f2c60b4747a2de084a2f7c063018e031493f806318160a042f18c1f25ea1b2c9428c0500de2e140c980550bde306426d85b315ee1a2418d8c0701ae02b436887ed0dd21c4c3b9823307ee0fe436fc5d3001a0dec1be90e302e6056a2f7c0c70172015488983ff0806305c202836f070215dc60a803907a20ef43b187eb0eb60e622f1c0630362302c0d98c13180e18a430e8305018e03142f19271260249fc3659285180a01bc14380d7032601542f7870f0f3e1b5c05683ef08a2490460c45ef850e0ccc10845e380c606c460586cb250a301403781b318260a1c60380d70c5218741828193018e031402a85e3042615b42f785ff181e30842bb8c172226306422680ad0d9e1b443f587ed0d861c4c36f8c0d063216cc11b45ef8d964a14602806f1826064c33f867b05420da493b9325184217bc96346cb818a02e40e481cf047e30322f1c05500c606c40d98c13250a301460380d700de18a430e83050326031c062867f0cf61c3c3cf86d70d960da493b85e324fd1b2e0d88063180e035c9428c0500de302c0d98c13050e064c02a870f0f3e1b5c056870b0fb61c5436580c7018a1b7c60681cf063208dc2f8927e8dbf4a140d88c0500de301c06b80c5017208ec96d8241263e2f2a031c193018a0154314861d023604e499586df00c60cb414382d5060a4cd495880cf25664c8c9838bcf0e164b6c3ed8c430e8e4c9a958c19305aa0a1c99a806f018e031402a93070e1e1e7c36b80ad25624bee226845125f54c8e16a9335065a19fc33d836915364c8c54f5335a50a308a031c13900c63122999c5b319194b1e144805501b202b436987db0e16179c109406382721f5462b932b250a308c0319285184601bc0c980c7018a311c1ac8c4501b24ac46228453246e1aa462146df82724a1499987d50dbe308a3eac1b318911b7e09c933318ae0d2c0318c488dbb1fcc3ea861a80c74cac09c80c7018a0d04168806305124ac2031c05501e61b7462784db089601bc0c980c7017e4c1c387879f0dae1ab436f86ed015a04940ad921100c612c40b68c4d258e072c8bec3c306de004236ec193018e031405c91130806313401684b1047e049462186dd050245f48b65333a656046c314861d065a0b541829330a5470204951870ea6630cc44c6532385aa0a1c08d932318a94cbe0e78319265b0904118532380de4cbc626932d2646314a996c19300aa036c221932ca65f01bc0c980552226313c28383ef0a4e314c06d932d815a1b4c3ed870b260d4c06199930095372a6c19a8ad0959f13fc567532b82723102994c68f18ed4c9e18c8338a64b031c06285faa4e7031405c81c9039e49ca991c5270a0d4c7e019931ea64315b42ff531f82e2020298ecc9b259a31b298dc67b00e201b40398c4317aa324c91e9179096214d464a851b116d4c66141827919394c5e06380c50892113466c8cf5262b164c2ff53138b663382988c28b19354c3e09c8c4e99b7164c9798cdaa61b0f441de530b8ada0882984c34b056d4bce06380c50b1217fa942d2f325094c1e06280b922da08448ed8c42a60b04e462b530388a6457a8e1d1c3042d4c061988a8ea5f7313c8898c4ca5e74bec97952ff8d1e326a97ec7c50e914bee0d692b3818e031409c92b2a50b45ac0d58c13018a4a1297cc34b04820aba97bd2db17954bd6225844f1832444c60b52f383564bc609c8c48a5df327416a8c0ea4c70a449315191a4e22b52355c011015a1aac35147198f3e1c625f9c6290c3a04fc09c8bf3182203f402e812b025a06bc17e4c5f98be322403c9190a5db03f497252e3a5c630f2966c1db25994bae14685faa5d3017409652e781921222972c05d036204aa971c31919351d7e3ed875ea5c303f48b952df8e9a1daa96ec359056d4b6e03a825304754b6614985faa5af47c405652d58da202b2969cc8906323272968c079253d4b3e9508352a59b01e4128823c98ab4a3462a52cb86320562964c13517e54b1e06b80cf188a30fc8fe8bcea58b0c6411852c389d2123c27c84e0a58306ac95fc29106894af606292aea57701c4118527b8c6649ea95cd14501fe064295bc331069d4ad6146823ea567315c34792b18bf6316239ec7f30e79496e8a280ff22d6496c5f3813f180d4abe05982b6a55b19ac18952ab8e9a1b32954c06108ae4a9e1bf83c2a54b1c64951c79f0d9547f603a80e304be47f2950c7e10ea14a7e0f08295047d4a7609f8c22a537144c28352998e32) (q (ReplayFast.packedGroup 6 0x2cc05c8c9518860f540b88bd5008a026420281bd08f548ee3ad867b268e14d40d8934b269e48ec603534b8eb619ec9a385350362018c968928523664c94988931f0326015405686d10fda1c4c0a88ca90daa1f143a49309269205b49a55351880a11ea9a3c507268d4d3e0b7813917cd4d2e942806325a246cc9a68139179e310c9a58c3ea69b30345e58c0926974584996c1cd26594d260b88c43187e07341238230a68f4c94942815102da0cb40da934702de05c49a48c030d1e30029a4c0fd02322f6e03192d1264a4c4498f8ca9250a46cc0c980b3018a02fc026804517aa4be45ed534780c64b449929311065a4c7c65492852366064c06380b3018a02fc05c8c591886315c97c85ef18960e04201530980c64b4498881930166031405f81d926111d6e03192d1264a1d6c994d32919351d6e992875b26764a1403192d123664c7c0c98055262202b436887ed0e260c649a4823104824d1a9a4d3250eb64cec18c928500c64b448d9931f0326015498880ad0daa1f143a48ca90166031405f81c925a24c44984c21f05a24c2419c534799524d160599343818a0aca9a0d28500c64b448d9931f032601549929311015a1b543e287490da61f6c3b38ca90166031405f83bd0ada0abe11182af05a20d2c19c52f980aa02b436a87c50e921b4c3ed87670da21fb438983d106e20ef42b6822104460724168823125f20ce299fc01904414cf62588c18a677018c96892852673196c5278c3ca66f2f7c5f284db266b16cc1fc532b862e438a919c06325a248ca994c06325a2310c3478c97246706c4919531185064c423add31f264a4a1403192d12366064c06380c5017e02e402a83ff080610848bc84050eb6326c647828b264602b23adc36f263e4c94942806325a246cc0c980c5017e015414180ad0eb64c8c3478cd0a6471b4c3ed876706de00b402a83d126160ef23add28500c64b448d9931f0326015414180ad0d9e1fac3ad9323189600e41e88398a6470a0c98f928500c64b448d98055265206c461c8ccf26462f8a994c283263e4a1403192d12366015409c8c1517963014991c03923e54c7e9928451089e33d40d89183a3063162986c40319254bde8d18cb69973468c6084ca980c632e497b8c9d000e4bcc654530783ae07542e990e287e30a0c18c800d001e057c1f88236a5ef32e46548cb900c64bcc6558c450d1e329c0d88139181d4b1e3478ca69973031c06285fb1971479e02a91e6997332e462c8055250a018c65c800725a2490462491b303264b1c62185b325f602b436987db0ece4bec06380b900aa17b46279113080631341b78381077a0f4462552c78cb64b1c62152f58d1e325a963c319136149e68898ce0a4e712c48e251c780c64b4464692852366031c05c8055006e0734008823306de16cc93c4cb980c64b4406380c5017219fc33d867d0bf6001c1b491c719720d346648c8d195a49cc01681d9080609b465f85b312e149ce03180c5017e087c17592c69973018c06380c50bf6001c33d867f06d2471c9689241250a19f497b92f5187a326c939826d03b2018c06280bf043e32e41759182a5eb4a1403192d12366064c02a92f4a5ef4a1403192d12366064c02a8cc925eb17a48b451c7818e03142fd82a325ea471c66452f58546268415180c7018a17ec942806325a2471c97152c78272304a8dbd1b719ba112467252b3998a06c460952b18d9e02b2945d179197d49ce1a683191441490698c827d1919018e06380c50bf6018a569c3190a362b4a918d1b3185246b60e78746a2bf112c22791ac8dbf0c6457846cb8896113c65f812da22632f2031c063035e04b42f1c5e305120a2c63b45e3990e0a1c664412d8d96018c0d785e3250a064c06280b900aa04b46438c3d18b2332467a915f00de02b436987db0e161b7c64d823f039208440a282d1197233c49458cf68dbf4a1461e806f032601548af80ad0da21fb438986e9018e02cc05c8319039e08c4120916302b20574006800109b6339488983ff08063374202838123e633445f283d122f21ddc676412d8d96018c0d785e3250a04b46418cc518721b7c64b8319246211342289151a2a23382918c6df192e073c9428c3900de064c06380b900aa02b436886d30fda1f6c3898767046e16cc6709113080633641b783810aee4c3466746dfa50a30e40378193018e031405f80b900aa08fc01681c90806338422687470ada15dc1e28cd8825b1b2c03181af025a1b7c9949231035e1a3c939523188a6064c02a806f035e1d1c2bb868f0ada031c06280bf017232f4646823f005a0f2a36fc063035e4a143478c2e825b04b42299285032601c436f8c271856073c963412d88a61b2c9428193018e02e402a812d0cb6309c91891b31852293c05685b32226100c369920318660dbc1c087db18621d9c9865231a50a064c06380c5017e02e402a823f25b600b40e48bcd00da1d1c2b68577078a30ca096c4530d96018c0c980c5017e02e402a806f015a1b4c3ed870b0dbe48c46208c43047e00a498382d1025948c622986cb0326015403780ad0dbe1b3c3f586c300c606bc347806f018a02e4646823b25b6090498f8bd8a2df1a3c64646df88a61b2c0c9805500de02b436987db0e161d9c36887ed0ee61c4c37486cf0fd61b0c03181af018e02e436f911307fe100c202836f22de) (ReplayFast.packedGroup 6 0x301c079814d187e076412f91a6829b015401b81cd253208da055c063250a031c062814d015630cc8899315267532a66108cc901e60c640af40ab81560534942806325a246cc0c980c7018a015491a81b303621f549928ca922fa444c8b092cb0dd21fb436891a501594b2e0ad815d01e60c646094ca9a64a48d40d881b30156053406392cb19524bc488991a5a34a499418c8af70be204e462c52f199ba31348db844702e2484a654d2cb264a03140638063029a48d40d987d5036202ac654928525a246cc0c980b300aa02b436887ed0dd21c4c3b9916325f6444c98380f302be0c649785307982630641f89334a5f732f418c9316a597458491ac06325a248d499280c5018e05343ea917f050a32a4959d1a3191548d699280631952053491a80ab250a4b448d9819300aa02b495991a322fe4bec9659113250a018c96891b30326015405686d10fda1dcc0559307266a32c2983c0c7017e0f0a97dc14d195d4b2e03192d119154ace36887ed0ee61c4c37491b303264acc0ae815b001a48cc18c8cbd1992444c99a8cbea567064c05980b902da48cc8b192b3197a3124889816f02e232fc5fa8bd90b6601141fb840501314ace18c931715ee444c91dc68f2625458e62c8cc922c60c64120815f001608c2919d24d19191b6636c80aca36b1a3c6704b9789da0c642d984db09ba0fc411a823707ea2e5c345930699b7307c26d8c18997333743478cd88157053403180c7018a32e40d981b10faa02ac8be9113262a469409c8cdaa34b30842268c18a2fb06c491d47d58faa0a0c1428cbd262a33223ead2d1191a324498a9310815702ac65c81b103660534942806325a246cc0c980c7018a015405686d10fda1ba438987d522264c548b0917d02b2002c0798237236a30828beccb922c206cc27b8319256631228b0c06325a248cc62147d5982e324465e80f3259502ae3ea93250156336e97d8c588157018c968814d19b602ac0a7815102da32a494291b3018e02cc05f805502de05c48d28447089a484c5fd8bdf19a647f48b08c67048200dc0e682310e2a1f6c353917c87870dbc1e151a582e202ac0a7815122ba458c5f2844107de0f9c120825f19da2b9411a8c6d234a1c543ed86a699b748f42268c9a8fab32e40d9806325a2336c3ea9243a6224d1a3eaccb90362336c0a8816d029a32a4942806325a246cc0c980b30172015405686d10fda1ba4389877324864c5c889931f18b21f5462783f10b660fd411a840500fe090404e8bcea63f05440b681b119524a1403192d1236605bc0b8813917ce2f2c8fe934ca62f05b4626816f02e22fe45ee91fd22c24cb4632524380c64b449244cdb829a018c06380c519b617fa65cccb924864c169828c1ea48732e426d923b222648fe9218c4ea47705348e0d23f189932e6031814d246a4b443ad92852366064c02a81af182a0c6414180ad23821b443f686e90e264c940ac800b046e32e466c8cf522264c4a65cc14d197148d606380c50bf64c0c66c931724f147060b6806325a205343ad81af182a0a0c18c92852366064c02a80ad0da21fb438993252382336467a8c57222605bc0b88ce118022f8c2d99161048208d28e0cc151973136c347915c982b32f4662911309b632fa3add23d09b6325a0a6d28500c64b448d9819300aa4c9498f814d187a30a491d8285015905363ad932500c64b440a68c1515ee32e40d98c8d19924d042d98cbe9973053460a8af723824c949429235036905360a691c10eb64c7c992928500c64b448d9819300aa305465c80ad269206d4994917e997347043ad8ca9250a018c96891b303261b443f686e902b603cc65c8c12982b47043ad931f264a4a1403192d12366064c02a8c15015a4c8c9a4c1b3268f32341428cc8a647018c9689285036a45fc1429248982b1d6c60a84f703661f54959c139256530568e08ca900c64a140da91a3188e04e48e0931f00c6031c06280bf0172307c26d8c1908064c8c1c08c14a3831d6c98f9325250a018c96891b30326015408d81af256632346648285015a1b443f687732682470465f5341a50a018c96891b3263e064c02a875b264a33246468285015a031c06280bf0172471e2019323070232ea0a6c14d238d4ca61428c0d192e12c42f98b66a38f471c0d78ca900c6468c984cc47027230428e3c16d0eb64c7c9928ca9250a018c96891b3032601546468cc918920a140b78171015a2fd45ec86d123fa45843f68c6304821a8c38991c68eb74c7c992928500c64b448d9819300aa4c44056875b24754a5e8d9930902be03cc94b5309a5c60c6497a524da5ea326a91dd31f264a018c94280c7018a02fc05c933b08064c8c1c08c308eb7018c968932526521d6c942806325a246cc98f819300aa4c9498880ad0da21fb438986e9195202cc062831902b2002c118824105652fde20283fe8eb74a1403192d123664c7c0c98055264a4c4405686d10fda1c4c3748ca90166031405f80b902da48ec3ad924d17b60c6497c815f001603bc1188bf70482012404b4bdb988605bc5f7475ba47605b43ad928500c64b448d9931f032601549929311015a1b543e287490da21fb438986e9195202cc05c934706324c240af9349001a002c5ed82310482025c9a083d517c14d1e0b6875b250a018c96891b3263e064c02a9325262202b436787eb0f02)))) (q (q (ReplayFast.packedGroup 6 0x54e06180bd003a136c6729303034201bc0318055253e08fc63e802903920a2405686d30fb61c2c10882d102520d2466d82d5197d00760378055003a055c0a9807b22261184983840319b2325c1c08ccf00720f449378ce922f22f8c067931f04ee0a4c14e8ca7190609140e7823100d21b0438a526f80de015406d84430bf609dc14f8cc5033e02aa0a9c157003a01bc02a8ce102a6116c989827705260a7414f8299194e320c6628c9701b2073c0cf932307de49ba991c45b262f015497d5313a21a054e0ab8ce100de015467480db0882054c0648277053a0a7c14c8c83198a325c0e7819f25f5054e0a985fa98d7110402a837518d548ae02a8c6b87aa0ef20a9c15719c233a405e846519b20dd41ea9313198a054c64b8c6b245646e2666d16d0eee1aba635c06306920f540ab8ce106ea110402a8c6b1999487e1ac8cb698d7338422080db00de01543b387db0da602b41408c8305ee315c09c8cda82a7018c1a482d119d2036c0378055253e08fc64181c903b631ac01b80690d7a1fac34f801102a6053c90f531382ae119466c83d506ea02f422080db00de01540cf8501192e0a0c05686d30fb61d9c666c3bd0eef15b42fb450180aa4a7c11f8c8303b60a1c8b08c6a82af1ddc235815705320a741498277019202ec26d81a100de333488983ff22f21084201836f235a2f5c02a85f50ada4c3c2808c7aa61f015422791eb26152f5e06c80cf17ad4c2e02a87670e160ef41e891d918f146b626d81a100de0154051923d191e033c019844f2359333614c829d052609dc06480551926328c63e80d90a03073c2fa856d0a021d1a3bbc157053e09dc06480bb09b61ddc60a8cbf19820ffc201840506de469a3bbc157053a0a4c13b80c90176136c0d0806f0eee4c2c88983ff080610141b7838124d633328d6c3d1015702ac0564ccd834201bc8d68ca519aa333406c844f261b0f448f351ad834201bc02a80db088a469c8d68c7aa617015466f8c7d01b611140e792fba4d61d1a3bbc1570532030426d81a10eed055e88685fb003a055c26d867b08ca1184669931719b612c427d853515d5055e8868156a34b01e411f80212619055e98f815705064c2c26d81a1003a01bc02a8cdb19be03cc06d8445015a1b3c36886d30fd61fb43ed87810dd21c4c3b381590bf6337c22280db017a030c05b846519a60f5498292fb0461055e26d81a100de055c8d2807b08c2008c201530ba21a4c2a986c67f0cfa01e411d823f0196076c989530b80ba00748d28283263e17ec03784db19be036c0d08055088a02b436987db0ece1b443f687130dd21b3c3f5878100ba018c05e80b708ca334c1ea930504624bec0ac80eb02554c1602a81c9001e073c1de930b18f94bee0b6867d04824bec04b809d009210d297dccdf088a2f7c03f84fb08f5469626d81a100de055c9838777a34a48f20abccdf1926111403c929f047e45f40e492fa803b055c982815102aa01bc02a801d0eee11ac986827705260a7c14c814d191a1b2c64e80cf0066091496b8080a357008c0654777803a01bc33e91ab00f611841ff8403080a0dbc1c0843d00fa4c3413b829f029a1ddc60a530da63e46aa94cc243104d46ae26d8157045b4c3c66d401d89b60c6494c8021003a008c06080c3047e4c320abc15702aa08b48d58cc5053e48ae9298cb6a43f33a40378441243e325c140922aa43f33a422083e500de052c33f867d246e329c96d8be30872063420688e2a35701bc18c8c9700f24a7c14c9307047e320c67081c903b60a1c63580372356443467451ab80aa036c2208747015a15b436885ff0fda1194351921f19b108b602e9299045a305414f9322845b017494c84db02ae05440aa806f00aa113c8d5932908d6116c8a4814d197e033c019807b07fe100c202836f01061b1c36287db0fda1a9c3688011045a02b2994c4db00ba4a6433e931700f611841ff8403080a0dbc1c0843d00fa4c8c13b829f234e0532991c4db262e4c7e23085faa62f32fc14f9316a35746ac22d928524a232328d5c05d00c619f498f807b08c20ffc9838403191a0e0414f9253087a032c07191aaa63f324c65f8297262f494c658529989b60554037831925321d6c03c929f053208fc0e4930719a64bec22b85faa627039413a530780f20a6411f802d08c2100a97dc05519a6337c63e846501b6111414385ff259715b43a35299863205548d2c44f09b601bc02a91a508d6116c9428c931886028c03d83ff01ae00cc20291f3251709dc2fd528588b648d614c85faa34b113c26d806f00c619f48be807b08c20ffc2018405005a0dbc1c0843d00fa46948d380a3053208fa8d3c06f0eef036c1ea8776a34b09dc13e80cb047e038c644517d80aa313c6498cdf01ae01e494f8299047e0f5463e81db050e319c8b0c0ad006e02ae36986c100d1018e06280c7250a02ac06780db00c62f3461b91790bf64cea625ccf50962308261fcbe322f233a22f7cbe522f233b20a6ccc519822f6426d928a8147325c5ea8c9509b645e464940638156036406b8063188a028c8d18c46814702ac06b80cf179e036c6299179189e018c9688c43264a31642d98c4901460c641b98af718960fac2178ae4814702ac06b80cf179e036c6299179189e018c9688c43264a31642d980d9188a028c94291b3189217bc18c8c570362) (ReplayFast.packedGroup 6 0x2b436987db0ece1c2c2ba805f0da21fb43898063051e46ac6748887245615b411081c90bda08da443c285001e178411b457599ea0a1466c806300aa189430e8c830b3e073c2bb8219110e0b4416a812f183d028e00e814d19ea08b48898cd908a201ec0378c97253e320c1448577014615d4662819f17ad028e0a68c97045a0364051828d194d2f5e5eb911323ce33625ebd11319b20f441ea8ccf07f633a2116c14d045a035c62b4b978aee2be2281c28d25b508b600e814d19ea3384226822d198a15d464b85b30a061aa664192f7000d140e00e814d19ea15d464b806f02962e5c65386a90a0626c25cbc0630522487c1a2457580de018c02a8079253e0a5c641823f06920a240e482d104221c3c3cf86d7015a0fae0ca8c56845b00740a68cf5089a01bc02a819f051602b436887ed0dd21c4c3b9822d25a2325c2d98319172e08dc0058158845b00740a68cf5089a01bc0cf8055051602b436887ed0e26320c1168c970b660c640e78236845b0534641801d19ea1134037819f00aa0a2c056822d194e181467483eb016a032424284050ae917be2d790e28aeb113405686d10fda1dcc2f085e707ea003c3a3456f8aea15bc87143eb80f2018c02a823f234a072422b87470aee3362116c0790da21fb435186cf0fd61b0c0a6806f00aa0a3496d823b047e2f8c12081c90066054e991808107d6053e0a78010829b00740318153045a2f5c2f78c1501ae033c06d814d05364c2c0034c15845a00740a98bd70bde3324142807b260606840378055015a1b3c3f586c3182a001c64e8605198247540a64bf7848a2fda60ac01d260601bc0d0822d02a62f5c2f78cc9050a015405686d30fb61d9c36787eb0f02018c14791ab269e30528f5c5df0eb70f5403d80550eb5305666091a3196517be0d0806f182a0a3c9a48c15051e17ba60ad34b050630542f7c68f0bdd1d6e91583bf06de13e49a884008bdf4c0c1418055015a1b4c3ed87670d9e1fac3c086c322263374655875b00f617bc67691d5848a11545fbcbf726453056347806323564c0c02a80ad0da61f6c3b386cf0fd61e048898cdd0eb633b25ebc153003a47ac9868c1501b2033c06d814d05222f5a60ac01d02a608b48f5930d199201ec064840307020dbc13b9113260606840378055015a1b4c3ed8767182a0a449a9930f0aee01aa60ac01d1992015460a8c7723aa32ea986c07b0192100c1c0836f04ee444c98181a100de015498680ad2697033c06d868f0bdd4c3634786d30fb61d9c981805519ba33441e884ff077547ae0a9806323d6035c06c80db17ae4c2e8d58c52a3d708b400e91eb19920a140a99113260606840378055015a1b3c36987eb0fb61e049a5930b26a501ae0358c74a6171c2c3b3828500f61d6c98683fb08aa100c1b785e726154d4e6648c7b0d5232829a5c01d260601bc0d0822d23d633241428055015a1b4c3ed870b0ece1b3c3f5878102a6444c03191ab26964d3e88980630eb64d3665e834506b232ba9a5d30d19a94d1e03191ad98ee46b41a2533b85a20d228d5c07b23554c36142806300aa31fc66081cf0aee0d241688218a3d700740a9822d034201bc18c868f23d549be1c0925381c610f28f5d1eb019e036c2f751eb990e073c141911300f64c0c02a80ad0d9e1b4436987eb0fda1f6c35e87810e261d9c11891eb19564d04122838117ca10a420051eba226337403d930300c61d6c67691ab88aa039c8d3d1ab08051d6e02a83d500f613fc27d83bb08f60dbc2028400845b018c116875b25a2323414d834905ee49223adc01d045a33240a9807b26060684037875b234e032413b8297051a100c60a8c77193a0e042bb80d9261a32ea8d3c75b003a08b4664815300c6028c8d385e304fe0a241a28c71235b0d6463a51a780f608fc0168401080a100c22a823b0482187488986250b3e4c0c0d0806f00aa02b436787eb0d864c8c93780950bc2179c8f7815112b133268bf8cc88eb708b40a99113003a4c0c0d0806f00aa326c6378c8d05121d6c05191eb24a51d6e00e8c9b18de0a243ad815300f603241ff8403080a0dbc1c091a72359494e36d806306920b441068c0d24a6322a116c153045a032413b933b051a4d1c9a4c0d901b62f5e5eb917919494d1e00e8153222601ec2018381260606840378055015a1b3c3f586bd0d1e4d0602a8cdd19a200e41e88068a677007497f422d82a60074051822d25a24bfa996c6051911028e03d8063019a036406780db014608fc01080cb08aa329496d8be0845b007419685e302a64c0c0d0806f00aa02b436787eb0d861a3c116532380660212937cbe117a62f741ea918f8aee479a116c07b00de018c64d823b047e090401681db080231b4202918f006e02145f2415389b6007498181a100de33940a9822d192649bc65f829b05224cb4991526f89b600740ab422d82a6007426d8ce5052e1a3c65f4153803a136c6729303034201bc031805502a6324c142868f197e0d2499680ad0da61f6c385822d24dd4cb606b8c4ea6530b4409743c5816e0ada0a9c01d09b6339498181a100de4ca40a983c4a65303640678ca325b62f7a991cc7d0d52328a116c2f704594c4e3028ca2a4df0a140318c7d0d1e32fc1a482d119b50f1602a8079253e08fc63e8021005a072414487470ada0f149044cdb80aa45b20abc68f19c9)) (q (ReplayFast.packedGroup 6 0xa1402a8155015a1b4c3ed8767190131e62b7801d029e117c064806318f2322c65f834506b232c2645c01d08ce187423186250b3e15bc66480c900c616cc57c8577235931e62b7801d08ce33240a7828508be10fc064806f00c601540aa80ad0da61f6c3b3870b268e073c2bb8c6b04324cec65f414f803a119c2b7814f18f24b440038c8c98f300742338459029e15bc664845f08c610fc312861d0b3e4cb43c1815523de31362bb860518e11e0e3628c7926251b1613f828918e1053e2b7814f25a24acc646414f8ade00742338cc908be118c22c843f00de0154312861d0b3e1b145c58783029e140c637828925b648e4358414f829e06545e747838cfa01f4206843915ca17b457146c58ade007421f80c900de018c0aa81510f061b140a78503191a0d141ac8c8a829f15bc00e84671992117c21f8bd5029e2f4a3c1c56f003a119c664845f087e324c63e814f8512053a362c033081a020c36287ed0f0647822b7c01d00c615bc06b9305228631329aac2d5152b16cc54a535188b2118c66a53058ade035c06780db179e01d406c8c45269e0c640668063260a4d4c9a8917918a54d4e02f828f01954c1600e845f26094d461d686250c3a4b642cf8c4f18b231042d98b96a69f310c2818bcea62b2f842818c94a60b15bc06d80cf01b2007422c91e719be32945f08503192a0c642d989b083af1ba4389877303ad15be00e8063231a15ba929c07b08060e0401183ff0cfa0a3c8d59253019515be00e80630ade10fc28852cb853a4c522b9c34d15a915be2b78283033e0074037806300aa02b436887ed0dd21c4c3b985732596075c98752cb8ae6007403187bb0a21319e14785fa97130154965414d833e01bc0a647bb88c6119c66e4573803a018c288856f050601bc0cf8055015a1b443f686e90e261dcc3dd81d70ae6017c36987db0ece0c6400e80c908b2337c1ea9305046209049898b83816e032415941d786320a0c0cf806f09ba13541f885b307ea08dc4468235080a174c00581cd03ae0754120868b02b205b403f90e317062e24023809e8ae71eec2ee83ad0ade0a0c037819f00aa02b436887ed0ee61c4c37483190c4a18742cf8573171748248f745738bba18741d686250b3e0c64141819f00de137426a83f10b660fd411b8af9046a174c0e781d703aa15cc5c590e28f7700743dd8c6719ca4bde233929b853a17ea633c01d00c6319c94d47bb8ade0a0c037819f00aa02b436987db0e161b443f687130632007427b92f718fa073c11b823123b2171c29f85b70af21eec3f9933f90021a4294dc05f0ade0a0c037819f00aa02b436987db0ece1b443f687130d9e1fac3c08319003a018c94d8c6b23c215b420283ed081a4cfc44682350a22090405b846701362f929a5c46725b14bde2b7828300de067c02a80ad0da21fb438986cf0fd61e0418c801d2536018c8f083ed046e14440e78467190d4a6e031851123cf11642338ceca3c30f5494d847a8adf00748f0856e923701ec22f840307020f94196814b0cfe19ec91e8c8f08a2110c1e88c9b192a45e498f8bd5031a0a4c621836902e232241a6891aa3c3018c8c6456f803a018c44391e723c20a2c0cf801d00de018c02a80ad0da61f6c3b3856f25a2324c97b931da63a4d22996d32d19294d260318510a63b4b4422c8c951903179c635456fa3c20074031930d190215bc987d14319a515be00e819f00de319426e84d50add3196031914318f515be1458055015a018c633807900c608ec11f82410392076c8a186d30fb61c2c36787eb0dfe0a2c02a8b9318ca00dc0fd81f9042608442e482bd0add320603c828b00de067c02a80ad0da61f6c3858063075a31e463e92090426085c0e482d105aa08fc60c80c1025d31e60378055015a018c1ba815317a2319e064851097a301e436887ed0d461b3c3f586bd00de015411f81c903b6316c01b801100d203bc1eb83d117da320424d8c7882a701e402a80630aee1444064823f03921d1a0a7c07900de0154056801d00c60a349668503047608fc12081c9029e450c66986d10fda1a8c36787eb0d8601bc02a8c6517ba00dc0a9414f80de015405686d10fda1a8c36787eb0d862f4401b8bd718fa2f4c1ba814e97af01545eb4bd18da21fb435186cf0fd61b0c037805518ce2f441ba8033029f053c040530d851601bc0cf8055015a1b4c3ed876700c6324c63792db25ef450c64852db80c615dc6358c95243f116428851e1803a221c03191e123cf450c8db51e1993601e494f832d0bc6067c037806300aa02b436787eb0d7a33c48a18cdc99e3018c8f083d707aa33c467684590a4e14328f0c07900c601540348033006e14445f28c6d019247828eac6d30fb61c2c64d8079253e321c19685e300c6015498e828d039608fc108802100520b4416a8129184145f66678cd3192211049428cd4999f11242218c93250a337a61fc27d050e31c260ac05518f6324403c8299047e0724109488780c608b21f5cc93250a45f2116c4670a21053607980a385aa471200ec01d029a08b48898cd90146221c2ba8cc507d61aa667a86a9050a11440378055039e2f5e2bb87468aeb221c037819f063215d2443c0cf01b630fa2baccf5050a444c66c845100f6015405686cf0fd61b0c2ba8ca70c0a33a48bc845517ee2f8a2bad11319ea3364228828500aa) (q (ReplayFast.packedGroup 6 0x1a3c67651db8c4a18741d6859f268e067c0378055015a1b4c3ed870b019202f400e92ab0aee2bd418c83350d1e325c8ed8218a557067c0378055015a1b443f687730e261ba400e8cf5173233b48ea845502ae0c641f88af702ba057c1f985ad0b6a1a348f0c4f301f603e487145018192067c1e1801d00de018c02a846108b6119466f8ce918fe335414380ad0da21b4c3f687db0dd21d9c3bb91d7179e306a1e1c3c30a0210fc9a445018a0231dc1e180630a220074037846308ce117c65e8cc9197e15dc1ba8c6b269a1d948c7c7ed0ee51406280843f0886111c22092d922b914061e180630a0214425f1c079051a032a5eec07b07fd15be02a83d50add14060cf83c3003a01bc02a846308ce117c2f180ad0d9e1b443f587ed0f021dcc2808c7b18fa321c1ba92b323c11406037819f00aa02b436887ed0ee61c4c36787eb0d86117c23180c9017a007428083d50f76334c98283f707e616cc0028bdc8a0301bc0cf8055015a1b443f687730e261b3c3f586bd0c3a119c31284630b3e117c061801d0a02334c98292ab07e51406037819f00aa02b436887ed0dd2007403185010632057c57a80eb01e615dc0958c208a0301bc0cf8055015a463c8ea43c3803a01bc02a8501261646d45f18cc5197a06840309113197e4b642f18cc9015a1b443f6877307864d328dac445088245425f1d30b0a024b642f18cb9222601bc0cf8055015a1b443f68773003a4d6c5f191b5033e01bc00e86d10fda1ba418c815f01d60184031812b19514d6e03083c297c71b443f68773003a01bc5f191d4a6af015405686cf0fd61af403480030e8d4c2e280801d00de015405e80c9087e4c2c6628b91197a06848898465197e178c66480ad0d9e1b443f587ed0d861ba43898773269a0014006800f06f60df40af9357191a0c6c2d9823307ee1a242e993598812438a9abc50304762f64120840d01094d3699a83f3191a10342818bd8a61710fc280801d00de01540cf930b0bc602b436887ed0ee632e48899313269a2f8c8dad33523692f8e3478ce1192e0fcc281840d17c54d362808055003a4c2c21f806f033e178c0568cb90da21fb437493470da61f6c38580c306de0034007815f078e15b419a8218a6271b443f687130dd2067c037915d23aa0fc4989534799064cbe3478c86a6271b443f687730dd2067c21f80b7017a0074037915d23aa0fcc18c8405080e10340ae8cd117ca05b40248098a617067c21f80c9017a01bc230846519a631ec14380ad0d9e1b443f587ed0d861ba43898773260a0fcc00283f117bb3244281823b17ba09040425305850e02dc05e806f080a101c2068ccb17ba140c0248c91265e026a955c055000a01a2280c01d0c4a18741d6850125b2167c95592db98ee2f6c66452ab8a024b642f1844300de01540cf92ab01594ace99a840d18de140c5e94adb86322b6a955c05508860f541d692d90da61f6c3b3856f0da21fb43b986e9033e1874312859f0dbe4aac03d840306de179c91552ab88d619ec29a8443075a007403792ab245648242ef83f88dbf11ac33d8535003a33d462c91d50a361b7a955c01d00de00341ba83b902b6313c0de8b6e8adf0eb41dd83bf06de0dd4645920919c914061d6801d0c4a18742808cc518ee06842b79297999247762cf8bdb8aee17845bb456f8192110c00e806f00aa118465f83750ade1dae3bb8c6a8adf1d943b387ed0fb61dcc36983f3015a10341408bd90a063232280c3d508860eb4235806f00aa067c3b585e308d202b436887ed0dd22f6c28080c3003a018c2b7450180de067c02a80ad0da21fb437480c9017a00740a592971896140411f84b103922f5c6054bdb8da61f6c3b386d10fda1ba436787eb0f02067c05e83d508860074037805507760efc1b7800d0802057c0ad8405063211ec8ea81bd0aee31023b5c19f0192030c05e844300de018c02a876b17b602b41418287190631bc258823f181600a4095476b88c2067c06480bd07aa110c037805523ba02b4141828707d631bc1ba850304760eec5e982410ed610349559322a3bb015436886d30fda1f6c3748767029e0eea5edc4610192110c36886d30fda1f6c3748767029e1ddc9154bcf818615be0958235833e032405e806f005203ac07e823f02be056c18c8bda829f067c00e806f001a0dd40af831907d50076031801d0ade053c06680d701b2033c06d8c49188a2f3c148834500ea314c1ac8459046946b69288cc8829f0074031814f0a21456e0a58195241a3124659c2f7069132c6148930a991701ec2014235a2b6032a0a7c56f003a118c2338cc9029e4d4411a8a078c0a328211ac063019215bc00e8463269a053e2b7801d08ce332423184590c4a18740a78cc1046a001c63f859f140d08d603180c90ade007422c814f19820d141ac8cb2829f15bc00e8467199208d40a7800718f3181464e414f803a119c22c82350ade33240a7828507aa117c231843f00de0154312861d0b3e31e462680ad02aa32062f391ee98f3018c02a8ca324124772626c6d30fb61d9c6268c6a846b15bc00e845f18f208d465f91a3196108d6640856f003a119c664814f050a02dc064806f0b6608d42f38af8846b15b4635876505661fb412087130469320663c801d08be03242b78063190232fc1a482f7247d320621f806f0ade00742338cc9029e) (ReplayFast.packedGroup 6 0x111c220915d2596494c66942af825a0a3c0318b91055e04b414792d100be00740a580630cfe102c3ea834905ee2e542fd917f24922e1407391ab019601d4465818d0b662074627817117bd2e565c2845723812e16629813918351f5620582af025a0a3c968805f003a018c8e185fb170a1f545ca91d4970b330466480e723562e1406551d5a2de326a8e1d3510be6319c8ad91a38d1e1b7a8adccc108ae32f2633c5f319da115c66e4adb992a115c64845f388b6119466a440b825a0a3c968801d00c62b6c1a482d118ce4b648bf91a30be614442054c6795b604b4031828f06920bdc16882af25a20074037805518ce45fc8d185f30816116422f8c9519be0a148ad4caf995e02b28d1cadb025a018c147834905ee0abc968801d00de015460d8c0d23560a1460c915b815a1a24657d18f0da117ce03780f309622d9c2f991c498cf01bc33d846708b62e6429a8c9518360df407984b116ce08bc8e24adb855e04b414792d1003a01bc031805515b617ec92180ad0da21fb43b98c6723aa01bc02a812d25a20a3c1578adb0bf6490c056805f003a018c90f8b958632221434780cb01ce33b256dc2af025a4b440378055172a2e6492180ad15b6330422c8cc495b71b443f68773055e2e6409692d1003a01bc56d857508b2117c8f3868919bd2e66233845b19d12e56157812d051e4b4400e806f00c601545ca9243015a1b443f687731732319e6468cc1199246ac3448cbe973301bc02a80ad0da21fb43b987130dd202dc157812d051e017c00e921f06322bdc97c815f02ba1a3c3468cd1001a002c07d80f9173233b41fd823102ae171c2da916307e52e56037846108b6337c6608b95192a0dd41418319015a2bdc36885ad0b6a1a343f686e90ee6057c8ee815c855f04b41478063055e2e460cf915a86f714448ed42af855e04b4031828f195d0abe157812d00c6319c1bd929b0faa33148a18cbc970b335c65f47d5a5a2007403185110dbf336464b8cf522260c645c28ce086f701bc02a82af025a0a3c63387d5015a1b443f6877325a200748d186df172232346648cbd22260dec65f4c67855e04b4968801d00de018c02a91c318ce490c05686d10fda1dcc8ea8c8d19921a249298cbea3ab1b443f68773025a4b4403191c78a2215d600e806f19ea325c2ba868919c1470e157812d051e4b4402f801d00de01548d19243015a1b443f687730dbe32346648689197e01ec8e346df89ee1a3c36f51a3855e319e633812c855f04b41478063055e32be1a491a305ee4c22354c465195d1a261ba9334824b0eec0068375024a3062205c6a9192d0efe5b884fd16cd0df657884fd15d10abe157837d033e476c2318cbc86fb0abc09692d12386490c00e806f00aa02b436887ed0ee60efc5c88c8d197a33248898463197e33141bdc5b3269a2bdc1fb837b06fa0c6c34484090816438a1dfc12d25a2470c921806f00aa02b4157801d26261a3c1df8319195b178457b43bf992e118c64842af825a018c157819f033a32b460942af825a4b448e19243003a01bc02a80ad077e1b443f68773055e3314664845f197e0dd49a642af825a4b448e1924300de015405686d50f8a1d2436987db0ece1b443f687130dd20efc05b828f00be007456d831902be0034005922b046215b412082ae95b74b4464b845f0da61f6c3b392d123aa4c7464943bf87aa470c096801d00de018c02a80ad0da61f6c3b38adb19920efc656d1e119590efe60984b116ce17b41df4adb80de015405683d5003a2b6c90fc68f23a9478602f82eb252a00a409851c3825a4b4400e806f00aa119c230846523b6470c65e8b9319223364669831905062bdc05685ad0b6a1a3436887ed0dd21c4c3b9815d02be0fc48eed1e107e5476e0cf81a11989470e2308467025a4b44037805523b6470c0568c490506310a8edc46b025a4b4400e806f00aa19ec29a91c3015a476c28d8cc50506325a8edcaf116e208bc19b8c8ca38704b41478ccb8eee311e36987db0ece1b443f686e918d648ac0a78cbe97e7018c148834506b2311a5f1cb710bda2dba096c063025a0a441a2835917e6311a280d1c301590f0e140916c825b007428083c3087e4b649328ccb02590f0e1e185011982018c5f1921f19892f8e1e185011982039c5c88c77003a01bc031805503422f8c96c85e3199202b436887ed0dd21c4c3b98ccb197a01848898cbf19ae032c1468c8d039e16cc99a8af704660fdc006837b06fa0c6c34485d302b6458e27990e299af01e499988ca9997332463b8cb98c4a18741d691dc97c70f0c2808cc118ee0074312861d08ae116c94b8cbc8a03018c280843f0a222f8a286c43f00c6143400e814b0cfe46dc66a917907f6149c0c68ccb25e2335c1ee892a97c72f8c9818cf508a2113493c8cb897c710fc96c45018a020f0c9a4801d0c4a187422c846308ce479c9a891dd18fd140628092d9268e067c03780550786140496c85e3015a00748b183ad2226476c5f1831924762bda5f1c06100c61a3c6748c9701ce2f8a8edc19f00de015405686d10fda1dcc38986e9003a33b48ea915d01ce0c640e783f107e622140ae8231080a01fc0b68241013a2f928b1c5e307860074312861d0b3e32e45ed86d10fda1c4c374819f003a01bc67691d501ce0c648b1815c8a030f0c28085e323b632e422b92ab99d2))))) (q (q (q (ReplayFast.packedGroup 6 0x322403c8297047e0d240e4919a841b444c651801d00de16cc1fb8475166900c6106860501f600c4968924300de015400e806b041a1b6c0cf80ad0da21fb43b987130dd21b3c3f586bd02960aba018c76b00c60dec07d820d0db6083430283f100f203ec2f1806f00aa02b436787eb0d7a01ac106856f00c21dac8ae8c87006201a41ed92a719a100c60378055015a1b443f687730dd2007401880050002000c01983f302b61aa45f2840502da090404f43f181f6178c1f8820c8ed7083407d876b25a2490c36d819f00de015405686d10fda1dcc38986e90d9e1fac35e92d101f601ac00e814b0ade118c36f868f055d1dae10680fb00d615bc23191db01f608342f186db01f6032405e83f1047e08ec0e482410d52181464346a980de015405686d30fb61c2c00e916904220b4498043f180de015405686d10fda1dcc38986e90d9e1fac35e80fb00d600740a58605055f457464d92e307e20abc23a83f28adf181466e420d825a03ec0358c9d194232ac1069349258d08360968463258d03ee035806301f60a7c1a4820d25360b94354420d825a08349288063053e0d24168806f00aa119c2328c7b19b209ec0d09237015a48a4648420d9942119492840fb80d604b400e806f00aa08342b792d125364904233846108ca476c5c98cd319b232f464880ad06321b4457b87ed0b5a16d434686e90e261dcc1f8815f07e603ec07c93588adf01ac031856f06f601ac106856f00de1dac63b923504f60494646476b80de0154035820d04fa02b436887ed0ee61ba436787eb0d7a15bc00e85f50ed60c64157815f001a002c23a8b8907e648623b5c06b0ade17d42b685fb053201bc02a80ad0da61f6c3858c150b0e32622b7c06f00aa0324233846523b631ec65e8287015a1b4c3ed870b0eee31ec02a91d918290836096806f193a32840cf8465246a4b2c6448c71187e04960e7931680d704b400e86250c3a0eb4092806b000e45fc2cf860517b631c2035c06b00c60dec092856f25a20074096820c8adf04b4092806b00de01542f1856f015a067c63c8cc88adf178c1ea80630d9e1b4c3f587db0d7a1d9c385856f0a221d8c3028c4b00ba018c02a8c87189601a4001932904211d8e64e812fa58e32aa092c06b24a201ac94d806306f601ac1ea812d00de018c02a8125263202b436786d10da61fac3f687db0d7a1ba43b3870b055e0c6463b935722da01a42b682d1000a17fc1dd80c1024604bc60946e180de01540969319015a1b443f686e9044a007403192d31102057c07580f318c5049609681250dc230fc13d8c768dc301ac1ea806f00aa02b4117930705324c84623422f80de31bc9359356824b04b464e8c89260e0a645c2406b825a007403592d1024a001c11786e1033e1b6a370c01d025a01ac9688125000e0836117924307aa01bc02a80ad0d9e1b443f587ed0d7a1ba410682af06321b6e3028cc8855f0074037805502be0004034422fa5a632b4655420d9912181464d412580d603240318467024a476c65991b8824b1184233806b25a203241ea812d003a018c02a82af06920b4417282f7041a049413c85f116ce08bc574412587aa01bc02a80ad0da61f6c3b386db024a32dc3b1933c8be3329c2588c0e841b0eb464b8c93181a0dd410684b10dc24b7c1dd42af88c20324096806f00aa2074230806b25a20324096806f00aa3234644827d0be101ae1ea812d055e1b14035819f1992181464e805518e22e442bb86ae80d704b415786c5019201bc0318055015a1dac36987db0e161e0c1a4917f05a248bc0354783825a0abc362876b044a01bc02a80ad075a1874312859f07aa2e543c18c8318ee321c22f8319189a2e2a5cac225025a1b143c1932f18ed1e0e0378055015a1b443f686e90d9e1fac35e801d02964d5c034857700023324971815e8d8b178c362917e8ed719f433f812d019202f423582af172a08ec11f81db04ea00b41d6806f00aa02b436787eb0d7a1dac62f84690f0633c262fc3ad080210a43029340972b4cb464d476b98e2317c65581cb17ad0abe06483d5025a018c02a8467055e029c0d091db1906329c1a2834906960b442058ccd192d102e06480bd047e08ec0e4824123310abe23380c9025a01bc031805508160d2416882af1906329c13d80ad24522e52157c12d055e08943b58ccba3620a04638476b855e018c064840b06920b44230806f00aa02b436987db0e161d8c66d8c7c8ec701bc02a80ad0da61f6c3b3876a855f03242058461017a0f54096806f00aa0abc11f802903b62e54665827b18fa316c01b80690d7a1fac3b1876a99970324061812d00c601546518c5f06ea00dc03486bd0fd61d8c1dd84b118c704ac6074b95819202f41ea8063068a0d2c157823b0482015405686d30fb61c2c8b48b9180c603241a482d1017a473c63842af991231bc13d82ae91970c644d4440b88c2032405e83d5025a01bc02a88cb081608fc0ed8b8518ee3274631827b22c12e16096806f00aa30fc2f848cb88c20324096806f00aa207698c85f1999602b2205c0c9025a01bc6448c8d18de09f4157c77726ad04b600e8063025a017c968828f055e10fc205881d0bf62e14664844d0faa039c06585f111952e16981801d00c61b7c286d1430a192076205843f051e0eb422487d523564b648db47d5a4a6337a205c43f0886) (ReplayFast.packedGroup 6 0x117c3ea859e813b027422d92d900620364031801d01b603ec4658c9c813b00c406d80cf01b200746528cc111964c52018c01d0062053c018809d087e4942157c34d15a100c604e843f00c600c43658511198900c60188319003a26a2096d301153500c604e8031025a007403182af26060dec1fb8451089a14348a843f78cfe19ec664836918b20d344dd437ba39632aa157c09d04623234157923d0896221c64b42af889e333c48d8c96846310fc91a40fb994a322414c91a4813b007404e80fb029f053c8bf420da226167a0a7c5e113e9049602a840a81f7027414f803100c60d2407d812504f2053c88682d100de31fc17b929b183617cc5cc80f3033a49ca0a7c0fb024a09e4031809d053e0d24168803100de01548b6870f0f3e1b5c05681a1173217ea092c0fb0062027414f914900c60d2416883450696015464a8079253e082c11f8c7f0482072413d9198813b03ec018812d003a01bc0318055045e04949689241015a1b443f686e90e261dcc0a7820d0a1608c46608cc9197a444c65f8cd70b664cd41fb800d001e10140ad823302da09041228bd901ca0272118d1c3248208bc037831915ee22140af815d055e002c077816d04620904122824324260dec34785b3261e1b7a285c20d029e00c4117806f00aa03ec096812525a2490405686d10fda1dcc36787eb0d8600742858cc119921a2465f807b22f211545fb8bd88a1708340a78031045e01bc02a80fb025a04949689241015a1b443f687730e261ba400e8063063222140af815d001a002c077816d046209041228243055e142c1bd868f238d0dee6018be518da012c1bd450b803a0c64442806f016e116422a8575266e1a3c04b8c03009631b2157caf70bc233b2106c031024a4b4400e820d2386324464c805f0b1e0f22106c20d024a053c03192d10a2248ca106c12525a200c464a8c8d029e326c117806f00aa03ec0969241015a1b443f6877308b21a3c2ba414f806208bc037805501f604b409292d1248202b436887ed0e261ba414e814f041a330422d85ff0b12331a106c29d006200740378319110a057c0ae800b01de05b41188241048a090c8868bff17c231a494d804b016e025a0a7c29d25a2325422d85ff0b123262092c031045e03ec00e806f00aa04942f180ad0da21b4c3f687db0dd21c4c3b9870b029e08341578cc1197a31dc6649113197e476499a856d06e6142c65d42af803a00c411291c30bc608bc037831915ee057c0058231048a484c15783eba43a321a157c22f00de007418c815f01d62204031805522da476416885e7025232a2106c14f006208bc0378055024a178c096801d00c608346608cbd22b631dc64680612226469465f80b5079202b436887ed0ee615b41f58746841b053c092820d190e31942b7420d829e08bc0378055024a178c07d801d0d52083415780c1019215b42f383c919b91aa60a78125003a326c91e83e5261a468a157c079015a1b3c3f587210a021d1c16881c9260208f412082a8841b01e410680fa829f00c4117806f00aa04942f180ad0da61f6c38586d10fda1c4c37486cf0fd61af407d801d075a053c15786a9063231dc93f8cc88d531874312859f003a01bc57b888502be057457a800b01de05b42f6823118064d041208245009a2f941bdc0e5012d0abe30e81250c4a0eb42cf801d25b600740188125029e08bc03780550bc602b41578c8718de0dec9a4856f8d1e320a1bdc0c908aa2f441ba8c7c855f00740968031024a053c30e8625075a167c117806f00aa178c05686d30fb61c2c03182af0ade469405a861d0c4a0eb42cf801d17b60074018814f075a01bc02a80ad0da21fb43b986cf0fd61af49a083fb19ca0dd41bd456f875a326c9168577066a2bd2157c01d006204940a7822f00de01542f180ad0da21fb43b980fb017a032422c82af041b08fc106823a855f326c8b78574829f187431283ad0b3e31fc5ed8cec824b00c4117812d00de053c2f982af26321aa42b7812518ed15be0378055015a1b443f687130dd200c42f980fb003a0c64442815f02ba002c0b682310482091412193170add1aa6018822f00de04b41579319029e17cc0928c7e855f00c4117814f0be60abc91a8c8c855f0abc018822f029e17cc07d827d246a48f4637806f00aa02b436887ed0ee600c42f9801d0bf617d405a8b8907d71214007917a845f067c0ca8c48829f053c117812d263203ec00e806f00aa02b436887ed0dd21c4c1f58c77063222140af815d001605b41188241048a090c2b7cbd323fe316a1f5c6d30fb61c2c22d805524d908be018801d119633020a7c01d00de0154157845b250a4a2c646819f015a08bc36883d10fda323c374877307f6053c2fd83eb016a0dee1f9840509090abe07d803118fe3254660828700f20a6411f823b033e08360e482410d5103ee018812d003a018c65280fb041a32ac1578ca12392115c1bd8c8907e316cc4fa437b852e4692157c00718e232e4655420d81f60cb4018812d194a177422d91ac81f704b407d8031194a1d8c22c934881f704b464e819f0062329494286e1191100c60188443088e11048da888722b901ae18c82d5151d00c607d803122fe1814035812d01f600c4003917f140e1b14037806300aa31c410680ad0342450c653420d80c6015436886d30fda1f6c3b9870b041a)) (q (ReplayFast.packedGroup 6 0x14440a78031013a220403b806302d6007c015856f18f60f2c2c38c848adf053c018809d110201dc8b580630aea05ac00f80ff0bf60a640158c3f0ade1aa41e585f3039e01c45c4844b0eb5220661f801d00c630d46138511003a48d461481cf00e630ac06c80fb1872457c98b476b89ae134c871409d80624a6c018809d22d61b6c0a7857500ee018c0b580ff0bf60a641f885f28db70074031851101f515d606b80d918890fc61ba844900e630fc03b806302d603fc8b58055015a1b4436987ed0fb61a8c385857507e21b5e605813517d90fc603b806302d603fc075916b00aa073c008803517ce0b548b6409d8062007461a929b029e007461580630a22007461385fb053230a40e7844900e609f406c805501f64bea018c14f00c602f423283f122d605ac07f86a9029e032405e806307e205ac014823f0d1203fc8b5801d08ce03ec22d80c3013a08842b6858900611a2698c9241191100c60188cea813b02f4031814f07e205ac07f916b08b60ffc04e85f287ff1b6c60d409d887e053c61f801d08ce03ec22d8689019202721f8c01d08ce03ec22d868908ca10fc0648c2b186a30dc619827d0139053e00e8063029e30bc5f580770dad053e1f880630cfa053c3b592d1051e17fc440846908d601ec1ff840324de4d4a3b5c14f003a018c3b5888700f6444c2018c33005605aa443c76b07e2178c0a78063110e17fc1468a0780ee018c0b580ff22d6232c2f9891b80ee018c0b580ff22d6007432d85b30add232e03b806302d603fc8b587d4910f007432d806300aa30cc61e8c27186a11a4039844d259a140c8a18c25179a03ec0e580cf0bbe1d1a3b5c14f00c614441f8814f003a018c443807b080600ac8a2876a910f0fc41d685e3029e007432d8063236e1dcc2ff828d249a01c491d888580ee018c0b580eb22d6007407d8c211896321c16a91c501ae31622ffc67f0bfd11a600e9338829f0fc400e865b00c603240a787bb01f611a49689311110a319c56d85b3110e334c22b8cde910b032406183f125a222048b580bd00c605ac01480eb0f7610fc94a82d1110a46ac3448ce91836325425880712389221600e865b2492460c2d9923e9103007432d8063186e30f48d58a4e88d300740a787bb019202f41f8806308d222048b5816b005203fc11f8885110f444c8d58cd4910330dc22b8c328f77032405e801d0cb6018c22c91e708be30dc66f816b0b6600a411f8c9488d30fc40a780c900c611a48d592aa88d3007407d83f10bc6032405e806308d245ac0b5802901fe1e0e11f888488d310fc06480bd003a196c61e8c27186a293c0398503047e2f340e480cf17ad053e06480c3017a0fc400e80630f06053c07d87bb25a24c44440916b02d600a407f8221110e4b4400e846b0cb611a42c78c9919ee16cc67147bb803a1e0c0a780fb07e2178c465414f819202f400e865b00c61eec8a1845f029e16cc66948cb819202f4031888122d605ac01480ff047e2214443d1130d531aa460b4885803a196c91287d50b6617ca440c0db087e032405e801d0cb601546198c3d2226293c61a92cd0a0608ec0398c25179a09040568037081a47c4042478387e21e0c1f5c06324b5028e06480bd00c605ac014823f01fe45ac00e865b0146117c1f581a31842306440ec5b318190fae988801d0cb600c43e883eb0aee1f566108135180500c606d843f006217ce2f98c18814745ac30e83ad0c4a167c06480bd00c605ac014823f262203fc075802b07aa036c235843f003a196c02a80fb08d21004202875b014648cc03880ad0d9e1fac3c0847b0a361f542ef8c588fab13f45b2475b983e04d460040a3a6220f5406d801d0cb601543ad87d100e202b436786d30fd61f6c3c0876708f647ac27c8c210146321a3e8cc9b0aee31ba3add31101b6015497f80710eb51e0e00e865b187a1e0c96887d08f07007461e828b07aa036c21f865b184e15dc3c187d1949e117c3b14783803a015428191ed17991dce00e876b987a1d8e3478c388eb702b436786d30fd61f6c3c087670eb515be2b78c0c8dc30a1c63743f187e2007436fcbeb185e01dc03186d782d603fc09a8bf48bff01dc8c3816b003e03fc2ff80ca87e30a4c943868907e217ea344c0d701b6314a1f8c01d08ce03ec2328461087e02f41f88283250e0a4c03186d70d1230dc8b5816b183603fc36dc13517fd1b5e00e80630d9730cc8b5816b182e03fc354c13517f11a2600e8063013a30d48b5816b183203fc2f9c13517f50fc694383f125a217ca2ffc0e3032117ce00e8c290aeb45ac606807700c605ac07f856f826a2fba205d18b0d790fc696c85750526007405e846108ce1194205814f07e203ec143856e8aeb033c06d93148adf01cc21f8293003a015405686d30fb61d9c04e8c3717321ddc8b591d71835053e00e80631866053c648440b803a018c613814f18dd0fc600e8063186a324c0a7d1d102d503ee0d181a7183e45ac61c409d8eee00c602a80730d6231aa00ec03101ae0364622801d0062035c5f9401d829e018c00e803101b2033c06d809d01f6102c5ec8cc922f20fc465f450d98ee3324312861d0b3e32f42bb8b768a171f443ac875706a5102e00e88cb029f00c406c80d7188a00c406780d7269d03ee312861d194a3304676931506321a3c57b8ce90b6617b466f8af52226) (q (ReplayFast.packedGroup 6 0x4ce4314801d060a0c640948c7d1832339490482d5152504a60528031267218a430e801d024b0c14054c31900122ea45d093551789029601893390c52187400e8305191a324c6378c0d19360b54052914325e9029664d8b8d0c4a1874648859f0fa22a4c5608ac9062e137426a868b0b5e16ac8714031801200c45d1406b8d1a0c543b54031803a02749a586290c3a0c140048ba917422ec4521806a803b027400e93390012189430e8ba917622edc5e283190b662bdc52191430b3e2e5c5da401da50e00c40528c371846037c00e92d8814b4b64943809d0062119c00e80a5024a02a462b80df1731049666f80df189d02a618c867b0a6a136c1be40a59982037c62440a380122e9406f8bb8813b00245d5406381960094095403180620a0c1408c7680631b84646401d88ca477c233843f236602b436886d30daa1fb43ed87c50dd21c2c3a4801d006202dc14982b68063119c004803105a22e8c0048bb100ba00240948a43046900c61a5846523be018c9938031184d018e23291df18ee00c614981cf0eee086200ec6d10fda1ba46468c931852325c26d8bce8013018c004809d003a0a6c1a482f70062028c906812f08be17fa051c031003a028c004403180120074031829b06920b941a2867f0cf60db40188009003a018c14d834905ee4b442ff83eb025e119c8bf403180120074031829b06920bdc968809d23764bdc234401d80c6029403d801d02d600ac201845f025d0076052807b0062027405080a7001200740318c27185602a46148297068a0d2411f834b05a200b40928402815300c400e8c27014a444c61983e5013a02a405080a70012196c02a86250c3a053c8bf859f24061acc4b791d923261abc8bc83d5186d053e004829f263d02960048063014a01dc0b58029239a02948b58009029e45fc1f5c09d003a196c91c85b32489053e031822d025f45ac04e812f0272069462b412f980e066c60f40a58062027405080a7001200740318055184e30ac052807904160a5c11f8241068a0d240e4919e814b007461a809d0012018c2348c29053e0d2416880a50e1e17ec2fb879f08b611942b68769186e31ac61940a3842e001a04ec3eb00c6028c004814f025e02720a7c00900c6035c06d8cb10ae902761f580a30062444c004801d00aa189430e8c27186630ac13d809d22fe167c22885772462212491b40a38012028c0a7924f0012018c14d834905ca4b24004806305360d24172801d2505053e00480a300c604be14d834905ca007461640a3801218a430e80a3025e45ac2ba92c124c60d64180412f81ae007461140a38012018c314861d014609dc1a28349025e01dc8b5816b060200a41ac823f19964922097c00900c609dc1a2801d184e09ec93a8c2a81470fac0188009065a00746158c35184e028c21f844d2359028e00e8c3500e600240318055015a48dc369846918521f6c14f870b240a0d22018c009003a018c314861d05220d141a4835925020c02004c01d0dbe053c00e80630062002402f92d10d12085c051911300f60f9400e8063025e45748e48c3302d600ac20184550c0a3352097c07b00c615bc1fb816b005603fc201845508be04bc3ea860507fd0fde00e806300aa30ac60291b3187a036422880ad0da61f6c3b383f719160dbc1c08c3107a20eec2588511187115be031916b07ee322c015812a87ef007461e8c2b08aa46f210bc46125350026018801d00c60024051d18d01f50026018911300f6007403186cb029e00c461f809d00f6018c004816b0056100c051845508be4aaa004cc3f013a0f9400e8055187a30ac613920308a2036410b8c8b070230c41e893570d5e0024109421788be1dca04ed113003a018c02a8461260e322c0158381228a30c46158c33184e30a401c83d101b201a435e87eb0e0e49b2018c031042e4b44234807700c605ac07f916b0be600c410b92d108d201dc031816b01fe00ac8b5809d003a196c96883f70b6648921fbc05f19ba33dc2c783c6842f0274018814f003a018c2f1856f22d6085c0d180fb2286305a10bc14f006202742f1856f00ee018c0b580ff22d617cc01885e3029e02742b7916b0c521874182801d0cb617c410b837b089a0fbc1fb4217a4c201dc031816b01fe15d48b587d50d521b5c0398055015a1b4c3ed870b0d9e1fac3618241003a196c8b485df26021d1c10b83ed0006072c16a80851812095c5e546a9981e04d45f845f19236232a2b7c01d00c630f46158c351866309c039844d0ade450c07d456f81b2007432d80550ade301416a85df0a0115be00e856f01fa4a745f4456f80c60184095409d806202749688a0708d10fc640e8c2082a7328c64485b319550276018814f003a178c04e815301f61b6c05187ba82a7053c01885e3013a01dc031816b01fe00a48b581530a2200c42f1814f013a01dc8b5806302d603fc36b8031029e178c04e916b0d5201dc031816b01d615d41d691b707e215bc93082410be11aa630e83ad0c4a167c0398ce51832338490484b1117517c61d6861d0c4a167c02a888522d215dc8f7832f0a0115be65192ef181e17c403991c487e302742ba83ad236e01541f8924d119601c40e792090e8d054e0648782813b0eb48db801d187a11a461a8c27013a0664611409d80e6007461580d902a61d8a018c031253600c436d803100c6) (ReplayFast.packedGroup 6 0x1ec1fe440180f61002110c05f0441088e02f8222847f01e411f423980f208e211dc079047508f603c823c82630174098409980ea026204bc075012d04ae02e812a82cb01dc0b2416380ee058a0b4c07702d10f1e03083c6879301841e446bd87ca0492359c07925691a8600486a08d5300245df46a580122ef2346c00917711a2e0048bb48bff00245d945f380122ea22f8c009174d16d60048ba48b5f00245d0457580122e7a2b9c009173515be14f92548a1b1754343450380de03bc0b7815889ab10bc24244698f9e1c72201c5d904d90ffe13e80dd069a0aa21fbc6a50e250fc634d83ef864a43621e5c0b50bf90dae03083ca86c719ac268416b8f3e1d2a0b3c36b0d060d8a097c5e716ed04a63a68778824b0fac00e829106b24abc1a240ad84f6034c8b682452545007600e83ea80d701b4069824b007a020200ec009176200245db80ad024a4b4433d867f06d200748b58009175a2e845d2834d249600245d58bad170219fc33e925f01fe2e6c1389145048a28b451581ad144216b42da806b177d049600e916b0c521874182867b0cfe02b41b48308815b00c4092828f00be00740048bb7025e2f14056812900ee06b40aa40ad80124b445d5844d050645ac5d08057174a066403980a3015a1b443f686a3001245ac5d0805700e601dc3478bbf035a450c0b58167176a03ac07f8ba706ea2e7c0e68041002104be097815687d700245d741258062049400e437b80ae016460541258296196c8b5807700122ea45db8ba517420a1c0cc82d5024a2f142d98bab051a08fc0149145035a04a2092c07300b2002414992871772028c22080ad0da61f6c3858125043207240e7823f175504961498776803b0074968812526720a742fb8589187504be14785890bed04960048bb10cf619fc0978369003a4b440928ca3189e324c1a6831915aa0fdc97b85e119c9049600e812f0cf619fc1b48124862f02cc05b8510824b4b440048bad024a4bdc1bd412f806204bc0ebc009176d04be18b812f003a4b448d9819f25a2490c147805f00122f145d5844d0b660c644468af71112075c3f686d10eca02b4051815503622e841f58bb500124b445d583191902163c5e143eb889a0dd444480090bce0f0425590f70a4e2ef218bc12f003a0a3c92c415780122f0a097c0091762055c09742318896113467a4157803a4b44943800917560c641f5415380f2438200ec0fb003a00c20a7c22d025b00248df40a98496034c8b4401d8152007433f86290c3a19ec1b48231025a328c6728c4f069a055c67081b1060a100a096c231018a02e433d867f003a0da405486290c3a0ffc0d8830502a608ec0968c41170e316460382d5029d04b612086290c3a0c140968c3f033e01bc18b834d01ba49dc1f783f10807178493b43f1990e01648b443178c5218741828c71171e32ac977814f829e1784938414f825a135426e814f24ed054e314861d060a19ec33f8369187e054c1f88c411886316460382d5062d0fc609684d509ba067c037834d01ba49dc1f783f100ae02b436a87c50e92100c2d985af0b562e3463782d5029a2a2c322932a8807067c6438c9b05aa4c9a0a9c15325a64642118c01d015230fc0cf806f046231f46518c4f069a0374201815719c2144421f84688807328c627834d19ca19ec33f836919260c642f08ad4846300740548231045a0ffc2018c590a221164911414f8b5e16ac0a78a8a880730fc2018511190e1164910440381ba0d340cf806f08061134288846980b201e4064823b048245a2201c34d033e01bc288805900f203248f3823b048245921ffc0a9025d08c633d867f003a0da4054823106f700245e28bab174a16cc18c8572846330fc0a98c7119124b4c1bd8cab11122bdc56a868f0666075c65387ed0e12450c9178ca0815300740548079053208ec1208231187e067c037822d00122ea45d2921100b20d348b440a9a64a02a21fbcad1159e3382116c009175902a6054845b0a2208b2157c6d5015908b633d867f003a0da4092c00917562eb45d28a4306320aba054c00917560c6411683ea803b03ec0048bb100122edc00e85e30cfe18a430e8125060a02a49668503031a01bc0048ba917422f145d28ba71736016416a844d007a05c4068891123e60fb448540a98c521874092830501520076992801c87d719ec29a800914862efc5dc8ba50a362bc21bec00917890c5e18c8a94815300240548baa824b007406392d9036204ba00ec01d01f700245d1401d803a00c60048bb0803b01bc018801d00f20a3411f80210476090428192cd033e049418b800901f62eda18bc0e708ae032a07dc009178a11345d4805901f504960cf806f024908d624790e6829f0c5c34590e2824b00c48db91df003a01e4146823f004208ec1208503259a053c092815581ce1164065414f806204be0048bc502531a3c5df403180122e8c00e92eb08ca00245d8806f00624a1c00e8079051a08ec1208503259a08948ef917d024b00245db80fb80122ea45dc8ba717360a1c01e840d01aa029696b8084803b189430e801d00624ce40cf91db197e31dc6468cc9228616cc2cf8cbd0a1a15dc0aa8af8806300c4617934b01f500c69a591da803b002400e8031267202940948bb1024a3394347914319c10496314861d024904a60048bb10c3a00c4312859f014a)))) (q (q (ReplayFast.packedGroup 6 0x1cba621c2bd02260b2a620c2bd059530fe319833521a930ee12382431c9d077e0ef86d298731f7c39586d2986f38fc1228ff298631904617c633252530b61938c20984b14f42a84c2387da137a372c64d0dc9308603a80770319307e00a8027040115fe2bf863098371b8460cc6b70c0d305e3b08740982b1b843a5854e982709c405d80af056d302e00a8027040d2ffe57885b890cb17042e6886497f72ffc5fd8eab02ea38ca39cc73910052ffe5ff8f769813122421c4c07857e1cb2602c17902de38b2601c0bb015e0aca600c63315a92ffe74b81791c512fee0b781711c152fe60ba8e3a8d631ac41dd4bf78092026a5fac5c704561fbc39d831c83cf079c0f4863097e701c413c915897e307641104bef97220ca404c4bed8a1e02cc243469f80b2072c34f4beb80e6112c3b7451d81a6037467f45198a3214746f74be7808a2f9a5f4cbe90a2e14747e54be9a146146c7e44be781c6094c04d4be58356058a5f0c6430d25109e213868697b741ac1ed9080877311941e4419d81e6067402b92d523d247143519227077208625d3c5c9174d1ff63fe87dc97b3437432c4bd78a7a15525e9c60917a31adc3f24bcfa41e13825e6c4db07e52f161228bc497970f7c1ed8f56978b020495292ba87eb16cc1fa4bc38eda1c1a5dfc29b043d2ef62a38bb98ca618c21fbc27905520fdc95d4bb78ad217542eb809e976b06a40828130972b11745ca4bb383560a5c19f47978ed6201c3cb87610bc216dc30886908573038c04d42b1857202d41584751a24a1d425d8c09503212ebe148834897532ea41b64bada1a21a425d5c32d06cd2ea60aa8536974f14ec2a84ba58eda201a5d1c6990d0d2e8607f8162973f17843494b9b8c56158a5ccc7610b752e5e23385fc972b0e1c1b547bd8a9e1dc43de4b938dc21adc3054b9181ca026a5c7c7df24f52b262e18ac889cf13fc27345bb8b8216ea190c33106412e3693d87e10c662e2e2e586de9713189c2514b878746128a2ddc5e10b752e16378870697031e8c28f4b778a8a00ba5b2c4fb09c52be608b84a295eb15142a1802e849b0a8c1264af18ec21b82191c2bf06452b3e039806d159d2b26039807115912b6e3f087bc95ab4a4432b4acf88ee1072564c53d0b792b0600b82008db715f43ae86da9537012404c4a958096081a0d1c1a3033a2a520d1c1a31e0206947c441a38346067c0d38f08952b06840cf8f5088170ef4205806895270f441eb90488bf3116c2fc4a8b8bb210ea527c0b7016a17ea521c291056528b61598a2b81921212510c0b30565281e0d7812a9237039c159491188b2143a1c5c38b071218c2465c45706d522ee91382109113039c15b488780ba06bc06548858efe22060148118903b0d7c34347ff85a2474a3fdc29305651fe6073848482ab0a440d981548fe706cc3f94715839a08cc38a81fa8fef0dc41dd456f835e01742b747f585f20bcc31847f3853e43ea3f8c46307911fb61bf87eb88c6441a1c2c24707091f8e15f831c8fb70b24395874f069d1f662af87d78cd616a23eac26904ce1a1a1adc35b0d0d1f4e1bf910686170b4418547d18dea071a3c2c02104010a96059834884df0a943c2426b84de1a1413547cf8b921ba23e2c29f06891e063c0847a8c371da430d47bf835e474a3ddc55f04051ee6072842f01350e1601e81cd01024a941194383870a0e0c31847b78e6a1ca238ac7030e291ed638387b38eda147a3d8c27b0f5f034c01e824b0f511d9e3b387068e2f03f409543038cd6169a17dc2fb0c460c0a19cc71725fa0ce23d4c06d235102b603680ac815301b405440a580da02923a3c0590e8d140602c85008f4f03448f946af80b61aba3cfc07125891e7627b931a829b0a1c0a6434380c20d0a3ccc04b221d1e36221922a8f1701b49914785850247ea3c1c00914851dfe02582008efb0f7c8844779801243ca034c05500d1154e31a85528aab18d42aa415980de0562108c059042102160368084846701c4119415b80de056a0afc06f02bd0ef602d83bc810301b404043f580e60fd21ddc05b07750f0602d83c082bb01bc0ae421580b2085210cc0590431084e02c821287e701cc1f9408380da020a043c06d010d106623b8418859b18dc16642cb8c6e0b2a167c637059d0b2631b82c8846f01c411b43f980e60fe232cc6330cb11976319865c8a9f18d42a745518c6a15423bbc7e30f691dce3f1878a8ee31f8c3d746e98fe61ba2353c7db0d4d1c0e3ed87028edf1fac958469f8fd61a7a3acc7eb0ee11d5e3ac87568e8b1d643a247338eb21cca38fc7590e3d1bce3ac86f28dcf1d64373476d8f521e9a3b5c7a90f311da63d4878c8ecf1ea43bf47638f521dba378c7a90de11d863e787be8ebb1f3c3db475b8f9e1df23a6c7cf0ed91d2e3e787b08d5b1ffc35647498ffe1ee238ec7ff0f651c4e3a687848e1f1d343b047058f3e1c1237dc7c50df51a8e3f686a28e171fb43ae47018fda1c0233cc7fb0cf11c1e3fc86788dd31fc433c46e18fee19e236fc7f50cf1186e3ec861a8db71f5c30d46ad8fa6186a27ac79d09e9004635680108d4f1a9c00846a38d46004234fc69f00211b5e18c819f05060ce21e1c0590785140e0ca85028dab017c94a46d38c6e499a368c07922391b3e02591148d970184878409f80ea027a04dc0750135087e02f821e87fb) (q (ReplayFast.packedGroup 6 0x409a7b0cf6119c3018409e8ce09ec3018402e8f5f1ec20f7c2958f5c8243048442e515d8ffa49ea8acc0611b7637041e98dbea28704ec6b747238e021c8a7e9cda9048a2172780cde3079e37621dac27b0396092c1da4dd78162004c78043b5814a02141da86c7244e084a6d9c01f00263912669c35f1111074e0068379095e074c6694d9b8182008412082391b3634041218d029b3709141258d829a1b224c151885c99a7030c06080b100c200846f98de119a60f4c1e78def1bf2375c87885330d021a0c34d8889112612146d9842f054609d442e4bc5885a1212257c379001a12bc5e285270a5a370c6be8df90d5203043358d0d1b662224885881c9a1b01746a581970d52030c058801f0026037495684850936375c8a1840500be366c13d80611bc2030402980210f5617642188de9047234342248da71eb300fc75ac24501492f16257800d178a074c6f783cd0936375a65fd299013932a606080b10565314e0618023191604925e2c4af00c2074c6f044af86f2018402e84af07b60f445e28f5d02723f3a5e2c06100ba149c469cf6102723f4a3d5c0c30162108c24244af801a12bc1bc455398a649f2291c485096717542d444af8936018402e84af07aa3ad47a944af895e3d5409c8fc6895f149c7ac81391f950de6291884286ef185416542d78fbe1cac6204219a15e0f7c859400d801a07460308d2500ba3a0409c8eae801b00340e881d3818602fc28841d180ba32fc74440f7818602c424240f58abe345a006cd2d001a32a444c84d11a55003602f8d1900ba344468f80c300a634540cb813b1a56149c6948ced1a5e110c1e680df0cd600341db84af096603d40e880f700da01cc67c8bc51a4d074602f8d19018202c4143827b1a424b7468e40f7832e45648bb80f681eb34ac68f866b00be34645ce81cb03a603d468b87ab0fba157c2a9865711a503de091821881eb074c0e886ac801b017c68c805d1a222e74029880d117e0b4c16b828705aa47a48e291e3001a03d407b83c10af215c48ae42d7973a4352169c577051247a48f183c1001a0de41bb91c505ae0b4c8aec6570d5a1f728adcd2b07a634a28a8c4891a51148e2898522a2871a1c722c3270231148e6548e450a4543ce87986868a4732a423c8523018602c424484d11bd944ee29e85c30aa144762a08564a22b19741f187638ec61f9a887c5a90b4e15042b4510b818202c42d485d70565442613d805322b245dc08e8210a1f701bc3d350f38232438e19383128a47148c65484d08a4711e487183d721e619743f3876d0a46030c058805d091243de09c8f66a1e732a442650f18abe2a52871cca91c8a11e406180b100c2122485550e189123bd27f9c72b059d3e266538f509e873d0c09c8fb09eef3d2409c8fb89ea341cc784c3d120d13c060c380969dbb157c6554eb582723f12755c06100ba3c5c09a8eae9c9f18ec3484e45898e12ec45f4e3f8bb2025421e4e33866244ea716c0bf003e4512714c0c1017e0d541a3430d864e0c32691c7df19eb1cac164440b8816345467c81711a25102e2058cff02ea3542205c17902de33f2007cceb1b75000e0078003081533c602e8d4c99db018467683d507b63b72676c0611a4a0f346914cc780ba331a66fc4e90d7532a666f8ca8823b047c08e86aa99d70f541ed906499bf337c4214c6d8ca20c1c6364ce9826635fa672c06100ba0f54671cf5f19c304e47e84cdf88f220ea3edc2bd0fb5336e62382c899b30dc41cc4cd7865a0c12667cf291b1204e47cb489f80be01746cc8f3302723e7a44cc89f116a132444c489f897e130c44f4ca9999e32a2668c88920a932a6654884119a2334a66ac889209d334e030805d1be6352c2558de099a3017403080c30162122485e8f69215a0f5c2558898999f030c05f850e999b370409d8d3c9953030c05f850f1951331e6628cc71a3e0174665c1331a79331e02e8d6f198b331409c813f1cf5331675481351e2132f66a381331a5132a6654866b197a329c6f74cbd997a330609c8fe2997f04d409c8eb4997701746a58cbb1af932f602e8f72997704cc6964bad975a1e822cec5fb0b3932e62f38690996f0d3c659c75710112ec61948bb0996304e409f8e84995b030405882b69957004c01082069953420c653c0c301621222651c27b0e8d1abe35782128eeb0a24109475f8882101c1f983990ebe1dd264ec46506d5326e14a825505650f2e05b83ca978b10a41c083fc8f3f078c10f46ed8632091437681590002002c5e246ed8dda1bac38c86c90f3e000c040415f89b6057a5e2c2791789326602b81a522b132561c786309923040400c8118991f0a0410c426f80e616cc0e7826f0e8d323619492b9031932263a4872880c701740314c818b9e3202643c69b2215321632885a50cd9320e29e854e99030e5c2a74c7f8d020da220fc6e10eb6107a3dec5c90bc214f43de85b68ecf04540c8441989de1d9c20c4c7d8bbe14fc2db4c7b8652176404a827098f3012404f41df8c6e077a63bcd91202a0f4480b47cb8ee21f2a637c64f18db1a643374c6b821e0b32634c4cf0ce1319e1258e4498cb11d43034c63864e063262fcbc30a41316e868869298b33aa474a81711c11315e1658c538e661fa432b4c4f89e613b44544c4d8bae1a1a625c07500f209c413585d7181531262a88c478e96) (ReplayFast.packedGroup 6 0x7441f18e8a83a3126c697400b83a60d1c335800b093600340e8844f0972030c058805f00ba014c10783d5090a3a147618bfd034a12c4451880d117e197403385cb0fca0b4c60c420f83a6002c24d81d1001a017468884b11146030c058848508ea34a2005c1d30936002a102c05d0336069469a400b801a07441a381d30ec6083c102800b1a5e0f8e09c8eb6801700340e881d3068e1d8c107820509620e4c25c866b00160f8c3a687e50cba22fa005c1d3068e19ac00681d10ec6083c10284b1034a113c02f881d1132227c21784291d863b34775807306ea002a44fc1391c01226620282050cd620740678033034a017c02985a90abe226409c8ea5076a3a8a44cc1391d4d20762ba8bba840b15d4202844f018201747428bc5085e14b46fe8e730d0e066c1028cd31cf1081602e8d11019e00cc745805f1cee014c009802104f60ed405282051ce9083e3b181d1001a017410784b1194e3a12107c7630aea00340e8844f068e074c02f805d1132227c6538e851d86069445a8e11085210cc7758375103a3b34039800b84f6036402991e900ca478c88483c10016083c8e248b58aea329c3358405116a3b345ddd10b103b32b41b0c361103922d6067803300be3b0c0298013004209ec1da80a51d760816120855f0409227e06180b121c1226606180b122a11d8e1d181d107aa0d1c69787d703a514ae2f3857a83a3074c24d81d08a2f1d8c1f044af8e660b3a1a3c1d309363aa402e8e7b0272347a0e9c00d09ee017c02e802103a62eec44f8ce518ba145c227852b113236c46f68d491b32038413d83cd0962375440690f1193236248bb81cb04220b4416a8dcd095e0d1c29748998a2e14ac27b84a719a2226228bc06109ee01746ee8ddf1a86378c28b84a9116a33462978667099a22fa62ec06100ba317466883df1cda3d72668c06100ba338a62ec05f00ba008422780f707a20f5c1ea909f204e3d9c82990f1034a12c406c9005101a01940e58ca3076244225ddc1d3001a030c058805d00a600845dd8cd1194e33841e883d718ba39147438f3d1eae3dbc06c90f11e52121478d8037080a10bc0cd83b51c4939160068a9319c1317627b80c30162017c02e8ec51e6640948158e4509623172670cbbb00c201746708f5f028a3c5a62ecc5d090933866708bba9ccf196489c82ca868f030405f869b068d33465dd8061001a0174668907515263d22668c061001a01741eb8e6d1e892eee02e8cd1194e074c00684f700c201747228e671b62377c6a4844f034a12c47a98bbb0d0214ca5ddc6a5101a2eec02f8d9900ba35240308ddf00a61a1c6d98667112635ec45f82a7069a0b4c8a74f539bea399e733800c9cdf46741164e6780c201747338d431cdb12a44204e67894e210262ec46b0186030405f8021178a43c4217827510ba399c34391a518ba08b2733c6670d3622fc44990cd17a249ea722c6830a6536ce34d853299cb01846728db31dca0f7c7714db387ae0f547784ce580c2456c6924a93896221020e9c05d03a62a4c668cd3d22863702549c06100ba2a4c83a813d1e892a4e02e83d71eed227e0309159113e0f5c1ea9080913f41d41ef90728a5703dc6fa83d31be1074e00681d306c232b228cd09907ba42ca1bcc3d107ae42920e9c4f70a66074a07bc3d701ed074e65381d306f22264257c05d1af637b46a4851b096222d21bcc05d07aa0f5c87b41d3994e01840e9889919ca42aa0e9c4f700c201746ba8ddf0a32350c25488b481ef0f5485f400d801a0de425781d30a56334407b853707a20f5c2958009018202c400f8013113e2f1434388371c8a0ad244fc0c3018202c483588891ea6121207bc1d3001a0de4257852b0a6e12bc0e98cd107ae0f4402e80f71f9204e47ab4829839e1d1a07bc4af03a633441eb805d01ee3f7c090c1391edd03de0068379095e074c66883d70242017401080f71e7a43c479488371bae38941258828906f007c0098329023103de25781d319a20f5c07b81391f5503de25781d319a20f5c44f81d319a212bc00680f7106e10bc1208a92906f00344148db3106d2a4e1eb8405152604e471d4a9384f603641eb8053004200cc04286c7244e04e48788f9703960ed408f8210824314ac09083d707a2002406180c10162017c02e805300421a1c5e28f57204a2a4c3d580d904f63f24242909b032e10142ec8431089208e47338e6f206d04861eb83d107aa002402f805d00a6008c0098021217e409c84f8f6720a61a1c87880d90ab640141d58037080a17642198e6d049604841da4cd1801a0de425781d30a56334429b4fc5850247d212ec25d0efd33460e984af00ba01846688ce29ec33f5409c8f62978b030c0588bc499a3074c1ee806119a23ad675a8fc49ea70d7c86c82b29d6b018402e81391ea539be0198eb499a302c4061848506f2003425781d30a560024216868719a236cc7378329105220de15188369cdf003466ac01f00260462668c0090d0e007c0098e4500c20174656813d1e7514ae06080610d3639bc6688f610a5633527b0c061195a412c1ef904c99a31a6c06083d507ae33442958cad20a5334666890bc9cdf030c058805f00ba014c01080d91ec20f541e883d72052457c85190bd1eda4314878848520123f74202842f006e065c1da8e6ea2bf017429590f7a1ee3f5a814d0290a56))) (q (ReplayFast.packedGroup 6 0xc3416983b5001514a62ad85a8876b110c1ea80b100be008c0098d6b0b6a35fc67f866b177635b4070827b076a0eac04d80990a96156c2af8241065235a43438041039614a40fd8d7d0e0a12c44068c98876b0f5467f84291afe19ac23583b487630034186800b01da0b4c01d852d07610ed688d85a887630f5401180130b6a35fc33583b50756156c1d843b588d6446c1ea85a91afd0ec62a5806d07aa017c6b58d7f0abe0ed46b48d6d039609ec12581fb0dfe465c34f83b1042514b601180c31915047e655811f1ad10ed61b08312823f072c13d8085076a1b1c08f88ba8a472f0c29240c18a5a1a1a010c06f00da01c406080bf003e00842918cfd1a0608e419481628a4701bc03980b1002606145f784251abd135695d871917e5108e62980c1084512ce62980c11afe108e335888922160d821f1c17902de38ba186c00b026a002c09b830c8783043c252430d801604cc6bd430b8c4218bc18242d38016043c6634211818602c426a420f884212120e9c1cb04f61ebc0e8834b0d8e489c185821083a3092c040400d801600340e8810f1d550746005813f0019061605f801f030a058a0e1c0130f0906760bc80d1010504762b180ad8c56128a006c00b00c201746a181331ae9002e06180b1001a12240e8800b00c202b46dd8db9079a36fa056c00b03a202b408e414d80c235cc6bc83cd1ae904760308de31bb20f346f840ad83a60d8c006c1d10016074c0068061041e02b40a68d751ae61d8c27b8d7f0cd604746b68cad09660d8208ec05d033a34d42588d151afe19ac2968763089e09ec15a86870a46070c6cd851d02390ad627b84b2833b0f346bc414d815a07446b740ad841e074400581d3001a01840cd80ad07d6347c6dd8db9089e0f341b88dbf029a067468381c30569067636680c30162014c00f806d01a200fc36c8287090a36dc202808302da05c45f28d58829b01846dd805d1a7a12c422780c301824b7c1e0856d0aee17f46e340ad841e074400581d3001a03040308053004205346e88d251bc619ac1698d09007e067441b8cd5195205b41868daf04720b440568da2833b01846e882d31a1200fc068868b033613dc1f1852d033a1a1a1f1c0611a12374434585351bba1a0434d84170a4610f4656889104ea36bc151885a85a719ac030868b09ee070c15a85350d02148c88742b58a5a0ad434341c3906e375a0cec0c3018202c403080530042121420285d9084608e46ed8da308960a040528245056636ba0a6c1d303a2002c006814d09ee1a0429a82b5033a066c02e81c31a9a343c06883e2856b030c05884310909070e0e984cf001a13dc259814d801a1d8c0e9800b03a20674343852d030212c40a6418180ba35041e68d46829b002c0e881d3001a1d8c107819d0d0e14b40c0869b0cd2113c0cd84b9117e224c31d86570fca1adc3d3814d087906066768d28829b18cc449880d0972030405880530376070c40c82d31c7e06048a782b51a1a05346ab47a78c662034006844f0336074c25c8053114611d42e5860703860b4a3b1c4f7018602fc02e8023003e16bc645914509621e0c45944b38d0212cc29a43e380da074c00581d1001a12c4267844f041e12e40298bc11bb2055c1e68df10a5a1a1c2df88bf05a6099e32e8bd10c0d097602e85af1a820f346a38d4d0a5a19ac1f1419d80ba06746888d4d19aa19ac871419d89620304010819d04ce1d8c6978d0f04ba20dc6da82391fa51d8e33f8685002600843358201190e0c4a133c0130042099c100419d89621a143b186851a5e362c2b5883710ba21c40fa88b8823b02fc029801f06e221741948cd502c6345c67c8d130396010c036811d0339083e0e8800b03a60034030805f00ba17cc6ca8d911a7234646c984b1079a365c6ce852d0cd6083c34288370a46375c654885d1b36363a107c05f0be60f8a0e8c06100be01740e8820f1e6204e47ce43e389661a1a107c20f007207440e983e30f4e1eac296881d1132017403081391e892266296800900c2007c00988991dd21a1c08c84cf21c52266296806100ba226445ac1391d0122663358009003e004c879481d801203040308053003e004c0108eaf1f663f543358687106e04646eb8ca902da0c3471a8fa904720b440568fa28f57329c3d3c3e3041e0f6c0e880090016074c03090731dc642bc29187638cd6443a291c66b00420c4c3bf8c8709a10f8e1f1820f00720f6c0e8800b001a030c06080b100c2017402980211ea23d143d581a5090a41c47d984050bb210c422580d7047239648198281014a0914159903a87c70744030805d1ec2074c006866b07c612ce06180b10a450f8e34084f70a6a1342042c24b01090d1e2a08562841f002c0e880611d690746005805d07a23d0c1ea83d1001a002c02e81d115263d520e8c3d1001601740e88e7f02723ab20e8c1d3041e14b40e8806507a20024005800d003e004c1a384b102720f8c3438837023232a442e83271f4e0a8c44943e383a60f4400581391f9a19ac25981d0868f1014227805d1eb63c5433584b300ba017c7978053003e004c34388370232375c65481831c463ce4781806d04f61e9a107c3d507a2002c0e9805d041e0d1c09c83631eb50d1e6538fc6841f01847c441d180160f441ea80c3016201740e884851ea90746549800c8017074c02e849b0016) (q (ReplayFast.packedGroup 6 0x23a2483ca7509e6241a61bc04f0096128a35ac6b50cb1122e245865c97b3170c5ec8c82986b1744374496183ea2582614c733185130ce2f686430d2130a630a82c8984f0af405082c8983313f43484c07876e130432b87e50eba15ea40cc53f0bda20625bbc56b0aca0e9c5bb4bfd988e0b3a5fcc1c50a452fce3298300978b2f148674bef857a0b221c6c38d192912be25786789477170c51d4b5b96b617442e78a3e96b729542e98b5a9477171c2e28a3a97db11842cf4be5808e02625f0c45507f92b5631b8ad497b713f462f4bd78a7a170c8808550978b0af46914bc38842115424e849119152f0622a84889777193c2cf4b8fa27219725c0c64509fe1aea5b4cba50a3d2d96645845508792d060de891e9673132c2668b3895f30e9457c4af1864a2e8a567c0ff02312a26319863515112a4e26384c116d12a1e887856a8e0b18fc38248d1805200ac11f80c9191518f606280c70c79233e3c98b80917f052c19148bb821e0b2a166c2bd059922e634b868691674b3c32b48ad8c8e0ccc349438f871e322a451c637180d2286198927b224e1f8a401d27d227249ea0f4c1e903b6159231ec23f005a322a169c63d05a617d23cbc797100522663b685249127348c32e43778dd21b7c3ef912506ee19621a3c5a1068d22468ba88718f92181a42ec66b1add216e23c8606909b190c65c4849897244ca421cff30fbd21065ed8dc0906f006c103481d855a09d20f2c32303ca1b4a3fec7fd0cad20661db857a901b17840a4480ba20e167a3d5c5e1229d0b5e16b90ce8f530e9c3d3c1ff0ad11e5e3f0927a8f17449416547858bce2f823bec6e9171d1dee2e486788eeb18ec617476395b616ea3afceb31de2146c77b471f8b922df238cd2910cb91c1625e8ad48e0717242e08a868ddb09f4376470181a61ea2295c6430a551bfe1b9875e8dc330ec61b451988b22fb2042c03d01090de61bc851882bf06840af46d18b821e5a273c48f09cd1ae62748b648d5f18cc86a419d807606722fbc5c317ad17d62e08c7c8a5b033c3c5441b801243fa061c06f00e630d48898c3300e230a49688c27260e30f4312861d083502fe0b4802b230e031c64581ab0039018605f80610d16030c3b185110d5114760d681d289c706b40b244b389d213bc45344238aee000a20ec06f00e20c8a20dc5770b3e2122127c82f049e108c27b86370b7e01bc03987ef0f22138c464424f905e093c31b85bf00e601b425986e10836108c467868108d6107429744b38b7e093c567875b0c6e16fc370441d8972108c12785bf099e01cc03688a111aa11d420e865d0fc21dea241c10f059d108e03980710b7616fc31b8af088371d6c20e424f8c6e16fc0398071049e17544568af10b75093e12786370b7e234457883e380e601c42dd424f849e20ac2ec883e849f16fc038806d03ea093c38f86370cf10ec6150836c86c71784303430d8052005c10342d395b6195a15ac62d0b3509763058bd10cb9000e00186ae846b073c64742198b82172c2e48b5a84270f8c5fc8f7a842313fc11a42058bce17845a041fb8ca615042cb40f781ee37c43be8df481ef03dc10c41d3821a45120e8c1ad1741070e06a844701490696276913c830b18c41c181818a9200ba0a4c63b0a59047e2c38c9c81db078436840b1820a45ca050c8d711d607d446c405f8bea03242fb40358092025a011c5cf0a9d004e277841a801b15dc3ba400b80ba004c011800d001600d41eb8053827e3c6a01ac05d1a9200860a08d3480270174011800d0026008469a80c3016212241ea805d1e310086005813f004601740098ca71a8e11e4421401380460b4c006800b01da004c1e880350a4e008409f80a100ba02fc02f801f1e2a3c3478f8f1d042219ac2118edd0342386c7878f0b1dfe058c0b681d280430f4401a852700ba017c029813f1e2a3c3478f8f1d0422108c2278e1b1e1e01b4067827b25aa481c3808edd1e16072c12581d1022607e2009c0ed0a4e017401185af05a600340058d351a96081408f80c1002600840a48cfa8027113c02e80b1002608445f781851a8210142128d3306e23514077816f09b60fcc8c4815a8293017401180ed001a0b4c2938d4b040a113c69a800b007603440bc81491a99053626d8d448293017402f8d3900a6108c69d827b25aa481c0e880811a6e09040e1411f8d0a2f1412e40f18d8e1c0c0fd40ed8046047c02e8cf1001a03b40788edd1a6d03c602e8023023e351c16985af001a33c4335800b177634ec070844300be34e425c80530082072c426880b108209ec1db83af0c7e328c10986570e121f743f386a30f0e1ae40788149033612da08fc00d00460174005810f07aa32c478c40ed80ba06041e883d51ea9008e0058135023e0c3400580ed05a60034087813306c605341d880c30046149c6be84b3096235b44598d7f056a38b46a884db1aee0ff42128cff0a3a06921d8c66b1afd047e0058133061a0b4c37f800b001a0ec4076810f018602c402f8053026a35ac6bc8bc50422108c67f8d6d007614740d28483080a0e8c08f41a580be35ac13d806d0b6a03042938cbb034a113c25891c505a20b547148d708dff002c37f81351afd1bfe099800a8d3f1724303452da1a61a421d8c00b02660ec21dac1cb19450ec600683d5061a0b4c1d8836386c635fa1d8c3b1001a) (ReplayFast.packedGroup 6 0x1754947408581a60212817c5d7205d2a2631b8a8899bb33748bf9113003930d631a8c34a323147c5d28694a31b0ab415580caa31713ac36f4767a28a022c3b3518982723d7a62bc11318ad3bfe77f90e2a30717042e58b60a2fb3b4c6e081351e9145ee13a8273055608fa8b7c4fb22612076044881ca2db01240268188a2cb0cc465b516180ea01ec21d515f86f237d28adc07700ea06228acc5430742158a376c0d30dd9454609f81331a75226e26284cd1135453e1938190a28713dc299514183660d1289ec6530b3544e6200801ca05f15140fe856483d307a411f4e2393020fb44be4ccb9c46294a662ccc51ade332c68f4c89991216e2413c22d104e15ca816c2bf22710d3e121834e9b2b13a46ca4feb874212442514fe984861f8a723c6830321319e8168c671fd11b86370902f1c8e092c7f5512180f6448289cc331063d44de116801d197e17c2895c28d0475449e19686ae904f082c413824501392b060148ac080c301840c6819100ee43dc07f924f009a0074890c381005d447e2008543070215a2885c0531d6634ac884c1391d0d014e88080531a91440609981351af543fe14b823e997f082c65f50f7805a00a48a29181018e43ce645801ca1e3128c310862f092617940ec8a078602281c17e44d98e7a1b7426c831e82c305840c550e386620d42848cfdd21220d3482a50e1a0be421c347908aa1bb194c7b98630a06740cc4bc4a8d86622a32867d0cf2662263a595c4cb1655435618090d3821218c27b9c2c31ee51ee602487b89ee70b140174cc19bf233047b950cf86660cd44d0483b801620ea137c28904dd2a7e27784730a492a7654f85ed1539433624784ff226d42ce7de8dc502723d2a84dc5e5005e045424f5053812a10e2825d05f207e0d347dc5037827e36aa819c6d3134140ae08081030c6128ce31d8a32a0530b1417e4f2f987249ea456cf2f1159233e27d88ce8f0b0cc43c24c8d819602246464e6d862639b23edc32f0fb5409e23c8477164540962f09116a01343445cf4c4783ea311a73ac3331ce9401626284cd14612cd659384eb16693f4e27b915c9f9313fc6c745bd844a16f27e3d03f210218148454fa989220e7424e45bd87ca16f27d3c53d0b6d3d162308f4499af191466b4f8989fe3e227d1c6530b313e762f08bd30cb93e26247911e90e31eb443844e189c21fba5e7c2a3196d28ce3228647157511fe32284ff091e2f3c348447d88fe11f406547058c661c122a3c4cd146506062a3818099af1e1c868848f09fe12dc34a811b19ad348e1c98d229ef70e7425147978f2e363a2aac5d10aa91ff631d87fc8ee309f407091688aab18d40fa86df0ee2449416782c9021e185c2aa84a297af17845eb4f7788821aaa7b0c0e107ed3d763ac86c297af174431a86e90fde2f5c3e487490c12090c78e4f55839e135613c84d498b70eb42cb47c798b61f1a3cac2cb0f2a12da7a9c645091e13fc5e78694968f13fc5a34f5193b213ac4f74f4580f6469a79cc14b0315184e30990d68a4711dc2914555872615525d6c6450bc22eb42904f318bc219147534f2fa2562fba588c4fb16213c7629e85b899b717842dc4a558b822952612c1f519b63092285c50b0c153c0e15190cd0ea71d4c1a74899838a226277fc75105951b8e39586e296b711841c6c38d191528ee51d8b5a8ee7123c27c87732585301e31f8c068ea71adc3a94cbb82124ba255bccbb156d3bde15189ba919f13a446784de9dd7117c5ee4edd88aa2f72766c5e11a193b161f28393086913863c884e09d8713f44264ebb891e13e48904eb58546182238ec71d0f8d3abe4b582a313793aae2f08ea78dd24cfa752c45f07f93a8e6838bd1227d39fe15e872c9cef15042b34bb9838a0d4a1d3c541177102462ea801b01220e9c5b24e758bc21aba16cc2bd0c820b62604c07500f602bc05e8c08980f14fc2ef8c069cdb04ac17d4e5988ee11e45354e45822a128a71ac53f0bbe16e2717c4fd09f629e253dc4cb098a29ea716c6330e3138a6268849c9c4712fc5244e1b82463d92595c4c5099a2caa396c6370e59375e27784e915592d965b2843a9b4710ec6cdc0e50911366614682389b2f11dc27787b49b2b13e44678ab69b2713f432285e10d212fe62648bf88f671c1c27e84bb0f65363e2f08e4e94af170452b46738b4219ca51fc5c1147d35de2e68a1c9aaf179c88b48bb891a186445d4b1189fa2c426a8c621092a19b265bccb70d2534e622d84889a47123424e4d0f89fe393a686cbd324f5341e2f3860699ff086c67ec59b0b3233d6232910699e313f425e814899db13fc34848bb9176128a55ecabd09d62aba672ccf510012b563208ad494af173452b4ce382260b3a670c4fd228133560fa8cad8c7632b2668c4f109de24da62fc1bd18bd1e5639587888ee71e543b99120998f0e042004a3f8b96173451f4cbb8ee61e5252ac5cd0b92295265cc27f22d132b693d90df0fbe185c67a4cab808a025a0bec1bd02f92e1631b8b84995312f42638b2e994f07d44b54ca38ca615243184c9983ea25ca64ac4ff09f62daa62ec62b0c4231723c5c6330f15323e239851e98fb07d44b44c5d8436167a629d0dd0cad312602683aa8f172b5436f86150f1517de5fe85f6988f31241674c3d987a24e42778954987b13cc2788b58876b03741da4c3b89e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10445fa808080bb07841a580d10152144c0a48195038e1bdc90391950aea01f48a7869b00660f5c041808114da14cc26783fb02722cdc02e81af0bd204ac075815a966f174c74482f71d0529b61eb852705f244220f0c34b01a202a42898149032a071c37b919514da2cdc0f0852719360f5c8844c9b9a562fee09d8d10966f3a2c079815b07f617a42938d2f07ae3be2536c05b069603440548513029206540e386f7232a1bd403e914f00da0be40f083fb1db617a449d815d07660cdc3b7494d89b6349a2f4cefb09b63bba17cc5270362127c249812a83c3016c1a580d10152144c0ca81c70dee481c37a857500fa453c036869b0a6612e426783fb03c234b476c8eed00661124040876f048205ea0f0c05b069603440ca81c70dea15d4036844f0ede09dc17c8d21050e0a2c1418d191a62346c0f0858904410be61fd834b01a206540e386f7240e00cc04180810482174c0bd8ed705ef136c2088e2d129905ee13b827d050e0a0c0bd8a6d1d7e03b4763417b9236059a0a4d2a90aea0344036834b0a26344c74c805500660f5c74e8ea10a4e3a7c0cd844f038e1bdc37a92070ede02041208ecb00ba3a5c14382831d1e03b474840a98bd205240bd80a902da05c45188179166e3a8402e81391ce1017602e81af0f7e04ac17382f705e60be419d8025002e00ac86a847d0aae0eaa59fc19b032e3a2259bc1ab02da461a51ac1ab230d17a60a4817b015205b40b88a3102f21a6c68984e3099e17a41aa8e8101811fe6122827905511e2e02683ab0bb600b454a826a82f71a6c0bd816d02e202a424d853303a21fe41aa87ed0f163562508c55f19a91e2e0b8878b07ae3e0a3fcc69b093614cc0b681d1029205c451880a908b21f641b692e106451f661ab87f8815305ec0a4869b01521f6424d853302da126c02692a9023205b40e8817100fa03f451a816d02763e1a3ecc0a902f205c42f444e38a66138c24f40a98d3628442998149099e126c95480a922d605b40bc87d91a5e29be09c8e8a8fb31f643eb42ed85c20bb451bc5830c611f661d18e95230d02a60b68171146205e403e834b1d3e344c5fd8e990336113c02a8ea1146e29b474980a90fb23a32536c52906c128de13e828705063a4c7478e9101ce326c1b04a1182f605240bc817102da149c508849f2552138c74c8d1307ae3a72508c16d03a205b40b8817b0292149c51b804d14da04ec0a28a1094db1fb47c64a37809a0eb408c80fd146d29ae1d5802b023128de51a81390276358a51acd331e0e0f5c782435f86be1fe2518c0bf01f51fe6343842d0ff1288e22c87f8942344446994555850e1dba0bdc69b02f6126c299804d02da07440b8816d023203f4191c55506451e2e0b68ed28aab051409d8d328647358c09c8f0682f705e40bd8575166e127c25c84cf0646321c50883a30f1628dc5378555167d1e2e511878b180218fc5364a238b9a172451a4a1182f228c48e88a1115b246e45354a1180fe288c8dc8a108647052459b849f097205e40b883231e62475c216817902e205b47658e9502c528c6590807f1461475e21685bf02f215d40bd8171002e00ac1d585591d96042c318863918013cc6216916b1d2a04ac00b802b0756156c7504e958166031c2424b3782f205c40b6869b092a14cc2718d13028a3a72191c17902e205b434d8323099e44cc299849f239e138c7654323829210b40bd8b2900fe28dc59891d709fe2cda0a4c17b0d3614d429b84f7099e126c0a483230b7e3a5459891d7146e01fc59483a31e61475e2df85d71e632cfc5a186351e61474651b807f16513a5634d85370a6a1fb424d84cf02920c8c0b881790e3245ac56e8e818a5234ba191c1790aea1a6c29a87ed02e205b43438c8706461c640d6918695bb04e4658895187aa3a02191c17902e229bc56e8a370bd249f41af87290e760c8c12291d08ffb005c4a847199d323a6c1ea8d128bd333148b58e9482931a6c29b849b097214d427b863302f205ec068806d0ffa052438c81990bd617a430085cd0b9634a4296805525ad475611c8d1aa3a33a4c8b58e78a39f06c48e94e799cf2454468e49dd93ba01fc4b74ecb9ce204e468943f7839a090c1fb4ec99d961034764495180560eaa387c70f0d9924864a881c51241473634b8536852b078414a821e923b07140de891c9d4b0e0475251cb88a6111c28f4f879cbe3ee4769c17902e23b4c0e88f86a3930a843054cd5809e08223e5c5cd19a9008e23a83970c0e1f2c01151c78bca12728e2c505055d1dc622281a70ee1341e3ae88048efb11d468345178a2e195a19cc4ed0dd10c5631984f30ef9075618a81d506724aea8d2c0e1088a45a2893c53d0e961d848d285509a1b17848938369054234328e1c63309e61c62448c8910b6d47060279120a37f15dc83c51bd8b82172c4ef40ab80aa02aa1ddc44906ea0eea077c0ef032a056a73cc13f027239e28ddc1391e510b5680e82d520bd46e631f8552a36f195418747398c8a1ce493444198b9610628daccb321c546ce27786e8a0c7418c2bb9058a363134424f51ad82a24b0a8d5c2bf063d33a609a8ce8a35318b430f8300a34f0afc35648bb8e560afc45d86aca34b3c740f6822504d9468e2eb919f815a15a28cdc09515153e9e2e18fa69e3b170c78e51998d3614d23d4c5d90f51320e2e18c82a32f) (ReplayFast.packedGroup 6 0x13c437446d78b92182210ac1cb04291b3665389f88593185c16446a78b9232b2309c42f153517a60d985328aeb194c18245618542449a271c10f09c5140e17e8301035e435409544e3a4fa12e45c7447b83c60a6c178821e813f01140178115013d11b62a084278baa0e8c2b144238bae1592208c3a309390aa602a82a887cf19fc33e826d226d0aa602b805b1a8507e606c8279039a00dc12182a90e4607e21afc68503190bde0ec8a94845343cc1c0801c844f18ec5ec41e1809a12720cec33505820c720b5c48f184502a62339250810b05ac04280a882f717542b5416b82f202a20acc4510845033e067806882ab0a6411f414d88ae0f2207ac4fb21a21e44309869081d3384c74e81711d6502a6718816f1c4d02160ba8f7480d7281464c898a807700f412580f10109000634d834b0a2602a4000849b0076315407780e9064e1a1c07a80a7029a0d640358140829b000424d803b01d2315434d83270a6614dc077845906be0da207ac69b064e158407a836904c2080a07ac56101de1a6c29b835901ea158421685da81eb10b403e82590f1503a6000849b00763154054834b0a2603a41208c870bae03d43cc80a68293071c37d872481eb034401e80810d921bec0e38193032a2e8419140e98002126c01d80e901ea029a077c0ef199903a6074803b0d36000424d85330a6e02a4289834b007a05241238c5508b201341af8119005236640778da08293034440788110102055436486fb038e06640cb8d3f028a3d3a074c0e90076000424d80a9028203d4053824b11e503d6000804d110903a6000849b00761a6c29b85330152144c07a92a901d105060a0814502723cf20a0c1491a7503d662a8459009a03441a5835f0fb204640e8802901d60c8c0ca81c70dee46540ac80ef1b32368418c8db681d303a434d85330a2603d2053c141028a46ea035c0d100d61ebc36480a70df6071a07ac04d01a20d2c0e88119064600a40ca81c70dee1bf4903872700d608f43fc80f481d303a409c8149827636c207ac0f5028a04e479b41419b1204ec69b40f59b0628446d440ef828a04e47a440e99e7a34ec1eb8f3a810f40ac08c405d83ba2a5201dc0010d36126c005d2ed0a65000634d80010282002c29b853305f2442a005c00102820344054807d229e00ec289834b02660174043806d01ea149c3f6800b22d6473c972802901d206540e386f70dfa1bd48ca920702d603bc0418081080a09042e98ea5029236fc2068dbc829313ac168806d05ce0bac0a68de51b960f9c0a4414d80da10346ed8dc90886052636b81490ede38b4412414984ee0a1c11c8d8c81d335746ac8d6100b6110c17382eb1ab6354c0cc828722cd002e068807d0d360d2c2898d470b5e350c6628443029206640ca8d3f1a660d541ac807701d245440a68d45081a0674366871308f6002c30287f31a9d05362138ea4829300ec06881c70dee481c0418405081a3a946a240f580020344054807d229e144c1a5813300ba01b434d8535255203d46a585af1a8633140cd805b089e071c37b86f5232a1dbc0a48d33146a34fc145827d1a9e39e422d835e8293352c07783fb029903d634d85352552125400080d1015200ec289834b00ba01b41fd80f5032a071c37b86f5232a481c0778503010602040bd81e100b61dbc0a48dbd09b6370a0f0cde109b6376a0bdc3e71bd2113c6ed414984821de413b82290292369c26d8da4829308e401481e705de4ba207ac0d122d6000402e803b00fa453c054806d0696144c6b28d5d1ab2357c0cd805b06ea071c37c86f70dea481c5f5808104ee090407a86a70392089c11c8d5481eb45ac075811122e6356c19b88fc810f1a6c26791330a66473c0a08d4880bb04fc000c0d101521a6c1a58513000214d43f6805d010e00cc0a481c70dee481c041869b0a6a1fb403e914f00660524068834b0a26071c37b9207010203d42368ee3076623920a4c195032e1c648b589511d0903d6120840500aa1a6c29a87ed01a201b41a58513038e1bdc37a91950ede09dc56e916b25ca1c6401480eb02b208e41148ea51d91021e05480010d36017429a8513010e052468840879a521fb46928d2f0886016c068806d069645ac97287190052005c01580eb032a071c37b86f5232a481c3b7815902f6021c0408405007a03d41d5417b84ee090411491d4829302a4000869b0a6e144c1a580d1032e071c37b9207023634bc66287d70aea156c2af83611a2e01ac68e405d80fa453c470400180fa453c054800100ba05240bd819503362cfc8b58e9e82f70344054807d229e000402e80330696144c0e386f90d8201a20a4c1390a4e0be40a28e8680bb104469692a9125234942588d1122d6344c1fd894d12550006235807d229e02a434d83930a2600048b584e30972133c293805d167e05246888d2d096244544a1414980ba00cc02d916b0aea0344036834b038e1bdc37a92070102090409c8e89089e28d43b78e7d02f63a2a02ed16b255222d46924001a552034403e914f01521a6c1a58513029206540e386f7240e00046928033010602042e9805d0a663b9c25c84cf07f60bdc770405d8a4e05147724001869603440548513029206540e386f7240e463c8ca81e1065a017400084118a4e0be464d4001973a34b41fd844f1a4e0dd426d83f902b605741f9800101f2)) (q (ReplayFast.packedGroup 6 0x18bc17f43c38d360c9c1b343bb9be637dc3478dcc86d725441ed8dde8637176424242af815245fa0f1c46303c503be077894c85330af462b428d8b8238d213bc5df0c0d08de2eb8568841f0e4c1f2919a83c706cc287417381ca025a0afc5d920a5056e316861f05f904a62148cc681ab0c9c1b44005888a035420684db02b61bbc37581290d920fcc0028082821b043481882471fed043612582451fdd007e1b983f48007000c00f410b88aa083a082c48507e21222066c1e30441000e1ff8003003f2cdc6fe400d821604342ca40038056000c70c800d0e1a007c0018e19053a380c06682991c0a0f0c168889e819b007c0018e19053a380c02c81051bfe0a4c7038ca7019a032403782770056489c62c91e8801b000c70c8109020e2f2464e4003819a007c0828dff00de042408382771792000c703828f02be003467c8e1702e6441470641739c0601642288a3525a900360af8709003e000c703828f1c060a3470281cf02e600347064173803e0324015836a82bf04146ff801f0006381c1488e0b051a381418c828f1c06073c0648277005647dc11b85b318a5000e0018e031c120bac44f40eb8b1a28da001c02b15ba329c06681051bfe01bc13b801f019200ac00191071c1a15dc3ff8500819b04141fc8dfe803f38041dd8e0d02be3864015801f088e1b2c708401f820a37fc0ca83bb1c1a0c6c707801f0ada2e5200fc8291c0604146ff806f04ee009400f800301d6032c0668173055e382a1ddc15f1c32009400f800301d6032c06681731c1620a470181051bfe09dc2bb845107750c6e21f8e0d02be38642268025003e000c07580cb019a05cc70588291c0604146ff827700560dac2b6831b0a22385221fc15f1c3220a47018577004a007c00180eb019603340b98e0b1052380c0828dff04ee11241ddc3bb07f3065470043bb80de140416887be863701bc0d082afa67614020afc0eb1c2e04240838bc90afe17f2075c7fb1c0a04146ff80eb1c1a118c22e84651c2a383c4308e1881d715bc70888291c062fac3fd8e05039e10fc02c81051bfe01bc13b80eb178e161470c846708c2385470781a109b629b41ba82af23d21b643a386eb23c604a42b8857902be056c1dd83f907e60c6c25685ad22c516160e7843f020a37fc13b800d0aee1c442c292df03421e3470a837508be383a2b7cbeb0ff6381421f80b702e6382c4148e03020a37fc13b802508ae15bc22c8e0d1c3238542bb81a10b092fae67c8a3581ae38023c6c78d19f105ce0828dff01d600a451a81730dd62fac23384611c2a383c0af831918452fae51a8109020e2f245f58c9d8afe385a62cc44918a7322c7074beb8bfa28d2386cc9d1c1905ce51a81051bfe067c03782771052380c02c8173055e10fc38680290bfa15b47e28c2282e7007c0128003019a05cc065845b1c2128d600f80250006386451a80cd02e6032c708845917d5308e11f8e04946b38640828dff033e20a4701805904ee00ac014823f1c0a073c18c8a35046e16cc70790fd17d52b7622384511c221b2c7064a3580de09dc8fb92d508a2113470691131c1d20a651a88288b2b16442ca8630913f000c8e948298052087a13bc89f04ee00a410f889f15ba3864145882895bb227c13b802915b9227e70182811c0a09dc3fdc029047d1c861618c5d19450ffe095800399f2385c0018e0d184638642c38e090606314a0b9c0db19f1030606383c8800731647018b371bfa06bc70582870182384470080df19f20f5422180030aee386406380c52641030667c80c119aa382a060c89f1bfa380406b81a91bfe01bc0d88e1518b2380c143846b00b2064c06380b317922f1c6118c531c3238242448513173a383422782af0ede1bec39080c11c0e0ffc1a685cd038e05cc60d40c19d2a031c0598489018a334c3fd85d9018133560d78e01027237f2666c1e7047d329e06c8cf8905320a47054c9b8b1e088262ccc591c32308c67c4add95ba088262cd2f31c2d314e70981451c01308e70081391bfa06bc70581b117d71a3c70a4b9d8fa6441c5c7c389094502ae06d80aa96ef06cc1a44131835e04c2137c44d04dd2cfe08390d2966f380409c8cf895bb162470b4a8d833209f43b74a6d87aa33e251ac2eb1c1120a61728e088b0b01c4414415981c20a241ea815882930ffc1a68199029115fe2c2857e9423175c8874961865202240c8495192a237541ea909e92a30f341e88dec810b021462c494d9f7235bc09e8f1091e704f40a181451ce52316462824704863882462ce1d048a3c9245acf431b7122ae19a9190915322a40e281bd11bd22a64de81bb11d1210e0858162904b0ccc546481192f225844df452389de148a370c3310dc1084e2ea881081d3084c074481187464582407c80f115613a4454480f89d613bc46247f9848e091475c47d98bb243aa3ebcfaf02723d02380c0330e011ef615f8efe8a1302f405c84cf0a111ebe2eb8c868f2301d403c87910f5e34041218d048f5f09141238d848dc301d403c86e0856b188c15a47a7866a1aea3ccc0bd0172143a3c8cd031b06092c6cf478b856e09aa3bcc0bd017617ea393c5d516ed1c96421927a858f00b401582c68e4717542b140ad874602b48cb47198b8a13cc374471398a6320a37ec43d08720e4c1f287bc8df3175c1d487a68def15140fe91968deb) (q (ReplayFast.packedGroup 6 0x172c2914e0b867a032a6b4ce0b1ad224aa70fc2a11c2d24be59384f3125d387618790889c3317842bc4e17865a383a18fc33522de13ec0a8831f100138561948e13812a063239cc1230e71337e27d8cde9c23044c4014e0f8d3603525d3c17710052b2e2e487748ac317842b04a99985a2e9c6d94825904a2a644128335159537367a78dcd02723f0211ec1e7047938363fe883a8b5b06f425f85ac9c1713b42798b229ad313ac4934a2b816a28aa053c0a71ad23e5c09e8f0a9ad3029c6b44e0994860d9a6e3c2bf184910363028dc6880f3824705840d080e395a705d067082e396a704ce5d20fa103c8344e07a28a318a590c4c516411e5632687949c0b13bc4e34e038542358a6d3c3291b4d38068b5818a858f0b1c3a94d1f8c5618bc68f4dff83a6062a6a9c1ab031520ee41d8d5298af20ec62b4ba790762e9a104c83b0411161641d8584830320ec0c04dfd907647026f4c83b21b92bd641d8af4813f20ec04f4de59076471a6edc83b2319375641d91209ba720ec8784dd19076426a23ec83b08f9372e41d8f72991b20ec646472790761c9a0c2c83b03091fce41d87f2819720ec065402f907600ba2f2c83b0bc91bfe37f86069b9307b489d4da99d2a14d2578c5d915e1369e2ec809504e5158635b85c90ac218226d2c32506d9368607284849b3f429c84e84db1f15366602284a29a4f0a8c4b14b319a4e2cc26c6c21b1f452f4632b8bd10f6d36260739352967f2cfc0954d838b9e462a6b6c69b064e0db228dcd6f1b86146c6df479582460af43ca4141828235b4787813d1f55359604d8188869f175c875432f865e0d3c8654d1d857a34726b1c329012a176413a4c658652175c45c42d585aa3d223ebc32f0fad09de2e0827695b311e423b8ad8823b17541d1811c882b105430347b78b96319216ec7b705b905d636689828007000c0ba81711d61000e001816f1c711bb60b886ec82f339840bc8fbc9ac3001c8794d5f848638f26a3c3cd1a8d357603680731c55208e2f088229ab705447a94d5580e201b40398e489aa717942514d4786e2351a254c4ab0952413a6a3c05b08a24792611cc231f4935168458605207d34f64b982a313892e2e44480c91a550abe157801c8b7319643ef91751716090c2dc4c3b89de30ea119c1cf050208ca69dc0b721e934de6da86051be134ce09e8fe095b704f47cf48438356210a2dbc0b3018e122220ac415080e16da146d13f15b60a32698d2e5060934b684791bf20411fe63fc80029a57039c2444d27965612fc59e4b3196562cc42648b6a83a314740e8849e88bf06b422f91450056322a692c6230c5a1662690c53b1901347e3a9859e8f9f104431591968c3318d43e7431f8e7a1e4c18f861921ad09fe13f91cb22d134763208e6686ef18cc1bb435186620d4268dc0dd11891b7629c86dc86a30d44950927a9a3317044c44d17804a0462689c5e10b82306a688c0d1014934160898d049a0f3adc6748f1e9a0b06ec3de40d381a6029258ec2870506403a491c923163a06ec4a94d0382de438a680c6230c5218bc6664cf9820e04c225ac48f09fe12d2673c33524d1336e19a91308f4b13a43d24cd588f211d45a74cb38b9a3ad260cc6451831329e2e08cda82d713ac0b5481d864e2072376c19f0dd9328e0738d38904f464c41340cf8066033a2cdc61d0c4a017c2cd84652226494400e461381ca184a64ec32522f5018633f8060991f19147c44c258b8e309209bc1372201317e1618ca2971f0dfc5c74a83a2264aa421c49518c6618dc5414209809600bc10483a1238d0d76024838108520eaa1abc35706ba1a1a1b5c36b12a20f5c1e983cf1ba50dae1b58c5f07ba0f646ee4c5fa12a0f7c6e8436b86d6425a007c00f20e5316626786970a5d148630f862d0c4a148262bc117022a0602491c1bd038a248a629c48119cd30e627e91908f4f13f43d34bfd82462ff2611c6051f7d305e7ed866b1f6d2ff619a82c10e7115e62e5857897d7086c0f54bd3860e0f0a372c2c10dc92f361518bc98c8a0cc495b8cb30d292f1e267849e9753133c09580fd0212127a5d3c69b064e2ea41e144e189da05442704b8b97a619625bfc10f1e711e3e2a091968dcf1b9c3c7436b86d642aa59bc5a118d92b762e08f9c848b40d47318245208529b62f085e716fd1f5e3eb8db6946f152411f452b8a762134683852a90e317242f0887119051f1e3e38606918b01c490547a18f42231470f4a35858e0e2a2d6c1230b5925362788c5e86032ff45d3429b85fe0c0414d80cc913f3e6c79681391b211c3e2ad85a48ceb133c33a4551866a28a21ccc03f07321c3c04142c98ba207d43d6872b05921542430cc390cb920a619892688fff074c0c447fb89de323a00fc44d003d1e8603e88c51e46092c79a478d80fa091463347538716441a388d20119051c362f08f1c8897112c5e646ef831a01140c546e38b72305c18e46d9808a02622d6c113028e1b8c620452187160f1a07ac4e909f603d43d085208b1b18741f8458595ea159a2bcc4770c0d15c62e583148adf18dc877450f93ea14f44f84501874a128a233c329031511862798b8a88bb1d4c30444478056006c08c410d821a394c72082431c9510fe7a38ed1026a36fa1ffc5cb0b922d421fcc1ad2289050e8be83f91cf6050c69e43f9827a04dc68f43f58c42) (ReplayFast.packedGroup 6 0x3c4e27484ef13ad3b6e151895e9ae306446b8818a8e3f170438f4eb9a0f23ae48374cbda5ca36a2658d1411b520d121c7ccb11979025e5b2804502e6025c21a80b7071d37d647b8e2c82b33f5c7e88f9f1f5605646bd457d8a7615f227ac60708d613d26b8c049034534fe6b88145027634fa6b8cd71027a3c4a674c3971be929be5378ce91a5d373e6e78fc3027e3b6a5e0cbc10875068e7988190800b068c7a08f7f01e60012798c09b01664512594d0c916512d762e585c916b93cb634b86709e4b144429a4c3d9492294c50f864d1871254e4a98add18793336666826a9e4716a40ab4f1d970634aa787c5b51e16383c116924723393c2e0ca819701f645ac2d74deb88b21212683c4db1bd529be683813f14dd0de61bc915e9e0b3c146a64ddd889e11146ee4b3d967a3c2c1ee83d91be13c2e6ec83df21413c2623c847513b137d67e68dd902723d6a5e5cf6717963522110c54104412cf685290bf07b637d2594cb2908ee2cf2674cce91a993c167b583db1eb53b4e2798c3496632cc4599cb2b1da52cb659684ff16653c06889800e82433f7c0908df49dff1b545df8368904f053441386ca9df7059c777ce570b6e4554244438b8716440c3a948278b160e2a1b2c82706c90de61bc8f009bf711642994a2d81ce28b269bcd371bf53b9e34685ff079a1a2a675d0851b8a0f6c83747c78bc21f1a007c00f19d63c246df4ed38992130c5b54ec5896241ea749cdc5210a0f5483c4531815244342984ceb99d60f346dc4e57819248525d7c21b0a0528861b68367175e0a44510485d9afe21746bd4aaf84260e8c55748199ad218ec72b8c33103224c65a284ed126120ee41d80ac9caf13ac279893b10322522619ce57126920ee10983a30baa3fac5b2804710761bdc04b80b701ca322c88d45ed8a7e17b461984a70af528e676984f31d2523de51c84f309d623da51cc8f509da28e26fecdfd09e613ac48a4dfd95be13b4489475995c213cc48b44f58f5a45d46418ec51f4d0fce27a875907e506065de81811bd1057e6b18c7b1c7e057c0ed88d11bf9399e2e58ab29a0740b4681927c9217399c48484eb12152a3e3698a8e9baf3b9c8d1441f8726107a55ecdd715793a7632c87e11d39304e03c807518253bb605683a30dee3b9e0ff883a8b7b14f45ec85bd22753b86342919e9db319542d34ed78b8a470a769c90109d6240a765c5a7205d39d62f087b69a4714f42a78d230d592cbe2e086e8865f1754887817a86230c4426684c5065e2cba4e1c5c30ee90cbe188832f098a1334551432f9cea0c4426684c515fd0c46765899f06223b2c32086570fbe1cac4c48c4311dd0c4618889c30c82195c3f487570fbe1cf43958ecb13122fbc4b8832f13613a5e4ef918b13e90c4676589890c82195c3ef872b0caa0c44620810f06523a5a4e1cecb138515862ec85609d97433c3d54ec983da043c0564ec7a5d2331275fc117022a2bd23b8c0ad232e045c08a821315e917d63b8860684ef11e413b44098bea102413b4eb987a237122dec1ed072616f275bc4ef1861359677c8df5027e3f7a5a0d1d3176a4a240598d64920b06ec4824161a5d205848e9494f929e06ec5a08b1887130e2424e4eb58c6e1c62759c637234d12d632284b48e4f1c8c3934ea58d3614da6c6c5491b191c8e2a187229abb01bc6ae4cf985e633e2615c4911ef5303e0ca8c2b032e45ac6074ea18cfe19f474fc2750d6609ca45dc63711753a7631a86de9123170444842998c820a623c6c2a10f192a3606e8a8c829303740a440238b9e008a04fc075013d075614181d48c93192440c4e998b92170456345bd9b4e16f48cd4e9783162ed4662494f923e07144a74905838a2412749c4ed14e13a463108d1e8127006c049804d16c9334666889369d1f116c2424e8d893218c2745c80f1c593a2604581909d0b243c2768abe9d070a8c95b4cd189da13cc5aa495399a2254c2798b56869302d4059834901a93a068a780ff18c5316e2ee8c5a9cff0cd45cf4e7d92fa13ac4c042b984be0ae273dd2e92512124c24f47bf8f7e0d9a270c48f09fe13825cdc5d51735395647584f313b52ac655884f3121d39162768e7e8f3f18bc311879f1a49001682e905b20c23dfc0028e5498770a240e785b311892abe3158e4515e9286e2528bf70321243648684f109e62aba471cc3b13b213c447145d18ba2286c2e18a1c8ba3171c2e88ac695d71314575490d921213bc486495399a2254a73cc9df1ce713cc4774e71861e0faa18bc3170a692f960728be49ccf13cc2768aac8e470e7c3914e63808e012c0c84e61818a2cfa2c2c115022e161230fc3a11cc10a6e34d90e88443187c31686250c560a6c07e812b018a06bc110491b816a2a6a147c28f12350d6e1aa835a9cc315041d48e3c9cb70e8c2404d39949e34e272bc4ed09e62d4a724ce49003908862a2822102b51f160dd8920835706ac3e24b9b87462e6c20848618cba1fa43ab87df0e7a0cc44308fe9256d2e061988b809ca7005c04d4e4b87ea0332654c6ef0136318a1fec3fd005a08e259dcca9167531f663e89809c9304944134e4183c200ba71ec5e51bd128de14b8a369c73011413a4e359e8e04e46df41e183c2127a719c4570ea538c60d980ca9c5713fc7194d5b89da356a3a8c6d30ea24ada713c5cb2315388610d913c8a47)))) (q (q (ReplayFast.packedGroup 6 0x9b403c8a13103a0d520f4c08f032e1954595823d05d103b60cb865501da175c192826d04ea246c88e8541062e28420a9c365093903b60479005153e174c18a8928811f03b4193808f032e19541ad880b0bae2a1c1d483a103d201d41298153005216120a9c7fb005e108c0a985a683d3175c155827306ae169c0f4480b8caa03b41ad808f064e300c40c80e317ee026c00c880a90334d146018c63228a00a400b802b0b0b13446e845599ca60d821adc08f06b6175c643911f003a0d641f5410d864e32a2076c08f032e04342a080ed055a08dc54d83578bae0c9413980790a8208dc32986f90742372c968911f024a0d5a076c08f147e0a8432a80ed06b7023c34d8b83145a14d411d93430a21043604786551032175c19282ad05562a1c2d38a9b205e08fc13940ed92a638b2047c1970ab21504086832701da175c136881d04ea08dc625808f07424b446e58cc706aa1204329856d0b0a0d6c2814585845a17c40eb85b50be61a340398f0b08820ed21adc65306b63a342ba916b08cd0d566438e0f105a43fc24d90f708cd03b608683270caa03b41aa8a870d020db21aac1970ab2043411e858506c903b608681970ab208f432a858506ca2a1c33e868101da0d52405c4d11436045c6f24355864e194c2a0836905be0cf417283548b0b28fc74543658a82331c89b861f01da054a11ec3270ca615046b68c2d1c1e0b7c19e82e5041608f433e835583d60e9c0e986ee821b065c2ac8541021a175c192826d04ea08dc18bca9b07424b4432980b7149e202a11dc69b062d043649586550d36043411d8a87048b1a141b6423b8ab2043434d8c79047619fc1b2423b98f2065c2a080ed02a6187c05d80bd0bf628fc71688f7189e208c122410d8d36065c2ac8a3f0c6608ec33e868501da04341b4832d1c5a28e46fe863b0cba1f7c3ee87e10e7a22ec8688e970fc616c4349410d98f2156c0868df4847715042b483a1075208f41aa823a847b1a6c343911f226d08ee34d83690cfe2a6405780b9017a1214792415385862faa076c65301da08ec0a9823d0192347a2acc65515460c9c2ac85d704da09d4047807914260e842eb83270b4e40bc2b28dd10d3613422accaa30caa065c1748481147e18cc32e85a70fbe1ba440785850b4e017c1d084d1078e431c07b820485d30c9c34d8d6d185a383c16f82e905ca082c2d385650ab2161679c862b0b0a128a2acc67d075215640f54aa38caa206448dc5d7064a246c13648198c76195c3f2875d0fc228fc40c45658aca189434348198c7618cc61788191d2d2a8688f801c9237169c543902f12350d867408e0686af0d5c1b082fc925313342628928953f13345904a9986b6372c3298e3d1bd200a410d84951a6236ca39ad1b312f915e634d83271441065e18885790caa065c3f3825d0e691f9e2eb8e71190d15e60cb825d0af21cd655e8aa71c590b6e2778b9285b313bc3ba4197832e190431986590fbe3c4c8de86e8837317043f341978372065c25c8311236e2a6214cc97912b63a0c4bb41978372190432b87dd0e6a2a7c2eb8311223e321c40e8625003a108c196924719920a6441682bd05b20fac0eb85f10b6a0b6c1ac830300e611340cb822d0ada0ed254fc1b9147e0c44193869b1a1a190432b87dd0f0e38b454f8b55191e2d2a54fc4eb13e928666868988942708dc75f91a2905b36cc6f58ea48ff7175c2a28af5011e32723f3c5cb15c915e60dc83110caa0c3c229c3c31ada0cb45168fd323310a664c485c1064e1a6c686427f865a40243ee425d8b82399a0dfc5c10b9624da0dcca1304ba09fc120829906220d2c50c84c71e12197441687e50fce264c41988db10621adc3b685cb153e1fec2bc860b037206fc2298cb89433238c4e385cb143120b612e829911c646f456a427f853223a44cc89d90c8219643ef8eb513f9097614c88e314260904188834b14f6260c416882f12f623644ba897d0cba19043f3876d153e06e40df865d0fce1db423985cb04ba09fc5e84a199c5a30c45534a13853228fc471865512562ccc6188990925728fc4718e2c8533195418783110d360a6419283eb18990a6614c8a3f1256284a14cc31105320c942eb8c87223e189400e823722ae2a6c0eb86bd04e90a6614c865d0fbe1f8439e86331c5a23dc6fe8e970456242c0ce8dfc942724c46188a1309822a82509cc31155524ae3198a13125630c4374880114322a947e48aa2943311d450c492b89e613ac4954a198c66178460d4a139ce630c455484c118622ae2498c931098235a2495c92b098224ea28ac5150c0d252631986e887c313cc1f0892f125b102449643e197a211d42f083e112b20edc4a048f58cae1f846008d6911ea33446198c07126123d631984f31c4e2f444a485df12950a662e585cd142623d414c8a1883870a240e1491b993a246c11f4d0f960e343c5824f4189e6237a79cc5a70acd35de2e08d76986b18ec93d8c2f0fbe3ce461a85cf12c9338625f8ce09e7325b42e989da944b17342e58a249997250c577831f1575068e0c58191008e068a0f5c1eb0c611e2e03c8075015e02ec3c541eb83d617922a3c547199508ce8fc82329e6b0a54799461b8c9a186a15cc04705713c4e7898f5095d7172c2e48b088997132c5754f31821e20ea30dc61b1d75151e26585469e573e6479581391b15) (q (ReplayFast.packedGroup 6 0x19540bb832704fe062c6a981d3236109fe31d835b0cae1f7c087827f07c10d6e32a84cb06b6151c6e38a7a87c326241648553144d0f063ef87ad19060e4c3f286b722ea3e9c303860907ca11ac1508c7f08690dde30e8686851b010c0f686a7008607b42e4863b05190d5e016883686a349f45bf91aa81634b84058818a843b06b46d4410d821a15648a24177862249ec0bb8351064a1f942b0821c82ef23bc0bb85c90eea13c44fe4177931223bc1a88325043a49ec3ef872b0d3617243ba84ed158631040bb865b21b10d461a8834b0a96295493d87dd21a21f7c31d877509da0d5c526853d17b20e4c1bb8e7f117628321bbd27b0fbe1eb489d853d0fca1adc8ba8a0f0bc23b3465381f31ec2181a1abd27b0fbe1eb43e589890a7a44ec31d85e106ad0d4693d87df0f5a152c050913b13121f2c47c421d843a08640f686a6843b172410e8a590c8208640f6828da1be14f44c4421d8b9e0a3210cc219000a0d4410e8043161229d4499927b044e1d6210ec00504390d4610c800506ee2e34279835124f50dde0218005043215c448f43518fba434449f89171c56251a113c7df0fd21cac39e87571a0508661138043000a0864047c77524f61fa43ab87df0e7a1cac3ee863b011e13b41bb83511a062b7a047c9371202023c489437794ca3844566435194be06ec1a8422787e6173c1bb83c10f9632b427981f31bfa0f84113881f0c76228419883511282457435786b5033614141428d1a87e7173c51c877487c30e5c6b443c18b9e1dd21bbc0431e82173c1f08e2d072612e44bc83c106ed0f863198e9d0c2230521b2c49f03c229ac24e43578b8e16e21aac5cb1b2d0c5632287a685d3170468642d986961f12165c64518710a968758265031a493c0c8408f8a7a023c5ec4299857a0afc4c6408f872622ea021c08f04820d2c002804304320a9416c8298854b49ec3f0863313b2389c4f74043854a49ec3ef873d0e56010c0478325000a195434d8219059634344d842cb8d360c9493e810f229e062c0a591ab065a383c1328f2321d50a9604782410696001410c82a5051a0a62152ce550ee90a6693d87dd21a21f9435b863b13be20fc41e8b9f1d9a1e5c2f085f4851b49ec3f286b70fbe45d431d87751cf214f40cb8bd8843b18ec10c8c2e82a702d415283688087054c002927b0fbe1f943d691750d6e08744c48703190644ec021823714e61e5c2f084fb10b61bfc7d34237a4f61f7c3d68c8322ea14f43f286b7032d087604781530d360c942e48a18832f178420a4153811e001493d87e50d6e29d40a98a851c3226220a9c00514ea0c9434d89890b8a3432047c153011e001410e87cb12ca1f2c93d87df0f5a18ec32a89631a420e5c64084cd032e25ba10ec153000a023c4be927b0fbe1eb431d865512f634841cb8c81099a261c0cbc5390ca616a423a8bd118b6145a0a9c00502a6261493d87df0e560c9c0028655135a49f4087818b22d616a453741538c7628ec72a8c2e8177179c3db408f811e001431980bb147649ec3ef815312d6259475b895c811f001432a830f08a6023a0a9c7cb0e6a260a05dc9f913b613bc61a408f947649ec3ef872b011e02ec164897d1da6236205dc8d712b6310c4ae408fa4f61f7c39587751562241c6218c2680c707d44b740058caa065c047812f000a150411b878b0df20e846e586530a820c4c1f58baf0c3d0016097808f056215040cb86550626001425c889b1656054c1b286270c5e15a43408062800b04bc0cb808f147e150432e828d000a15a433e86810fd21d5c3ef872b0caa0c4c031862f05760a62031c6530a820e9c2818493043a32c41fa8cbd0255001609781970caa023c1898a3f1c5a0ac41b28cc700ee01e403a80af017202ec05e8c4f090a018c1a285fb0a220014870849b05961e4463387a1026a1fe2165c8570662216214cc4a3021e0b2c14c42d38c922622146cf131c5904be09783e1011e195434e828d025e19542688412851b175c19485a70ac904be169808f0caa0f843c58a1307520e8409784b91d963742097c63b0cb21f7486887e50d6e0f8419485d7011e04bc6c78add0bc20a841368225051a2cb43db8d0f06ae2d22097c6590fba1e1c3f286b70fc218cc1aa85cb025e30ba169c3e1011e144c0b68a3f0c7619643f287dd0eba1adc86882e90c7630bc32c87dd0f0e1f9435b875d0fbe45d43f08633025e20342f08607088a0b4c18a8e7516590b4e204853f05a615ec1ba831789a60fca097cb35062e1edc713812e8827023c31d86590fca1d7435b87dd21a2104c174c63b099a401417482051965104e32a808f0825108e6fd853685d30ba457f8b030bda2c02209c5a7062642221f0c3e1082618ec2118931185d108e31d86590fca1adc3ef91750c66108c38c8c2f1cea24b2211c775125e13cc26089408827172c2e08b4b09822c9a1f0c63b11ea0f84047865d0fd21d5c3ef873d0e5634642e08b0d126e340c0dc43e18c7619743ef91750fca1adc3a685cb1c5a13cc1f084131d46181c2f0895886b72a4c59d435795c638ac5a94355964e0c5e5af8b55219a2d2a174c4c105d10c5651e8ae314ee218458542e996262c143be85cb16090aae0649128847b37fc25140ed8c563afc251408f811e12e40768b2b1d4a288c6d941e98b823b32076c08f01da07a459585d7064e) (ReplayFast.packedGroup 6 0x1c2d9844d050217ca004c5d70abe458408580bf0186101406280b3018e064c004802b16ca43cc64591fd0366221c21a91490bfe027411685b50b5e1aa40eb837d1ac21b1400f80dd00ae4c0c65740098bae157c8b081fd021619fc12081ff050a47f40da800906d20cf407d41b58326031c05980c50c4a189c8bc8391003a075c04e822d0b6a0eb464d81b3110e452411880dd19ba0dec61d85f28013157c8fe80c7016603148b080bf018610d41f283870552141c00488871462027411680310d521a342da834d15a5002605f91fd0a0e064c0da834105a202fc06180090d4228c404e822d0d5216bc6ee80a304f2495a154c0c5080a144c29a81b122821a84116803105523b9c34685b50146110c5468780850b157c33f810b080a175c1388a8b087a4a1c1f2837d0ae61a842ff8a31013a016c228803f050a43ec2da410b8652384c5d880ff0b1a358c08583c28b1b16345d883291c2603fc03b81ff073e18f48cd458d97620ca470980ff021631ec1e1d2bd228906b623c8d9482171a24323855f1c7e466c22a81fd185a025419485d71762384c07f81ff070e45148b59181018a02cc0d6910d0af204142c683c30c5203ec354810b060918f631e91448d1330b437f4647985a1c8c1948719176203fc7094617a4fa3b24369459b8c8e0cd466f45258fb2120225ec63717fe185c396440f8c8a1784676428f8b824092085c4f705ca0bac34d8327060e383c8cc80e7051e0aa42d48241189a16d400e93031e161acc9218edd021645e420285ff0ae600fc68843e7a11a3b147a643038ad219f4318429d89fa12f2149c4fd16d23062041c373081e112c7ae80828513116471841cf85a2048c0e7866b04de067c9448ddf1fa204fc772426fa29a0f1c0a6802b25d22f2a0e7c1cf229a0f1c0a6802b25d23c120e7c19f25123f54774813f1bc5067e7b1866b1ebd04c60de84f10a49006600c888081b7035c06d8f1881f70fac098801b005600b40cf81cf00be166c9238155264a293c2c38031003a02748a28f451baa03ec1498ee7045a45e42b986ed0b69073e0cf81310036189430e802b005a073c09286bd04dd073e0cf85f306fa0a2402c8131005a08b414e801d03ae43fc226809d07ce16d490881cf0b66452c785824111890a76312861d003600ac01683e504df444c6ea86a10b3e17fc1e7815706061a920cfc131003600ac01692d10daa2efc10f809d045a1a24018801d018a032414e91af07ca444c6ea914517ba0df43508ee70bfe03ec202805b08a245e40cf8f590ae504c633f867b005a04c45df80311dfe2092098c67f0cf604c49239325149e00c400e8f45104a0a4c1b441318be6189430e802b005a0df4102856d0b3e0eb41c386a1003a049487f9181026208b404e920d04dd215e31988568ce7193c33948578cf230a4617484da32e07b47974739866a1ce241fd1b5105120f60f68042906f171c1158c8924f91cd639a89be905b1d5c39987451a0507fe0ff81fd005d208e1848651062515462a88a1e903f0cd4165481d82ea071440840d58d32035216cc92105b206f458d4819893e12942498d709017315c251420d96b6083221cc07500f610e23fdcdbd1b86136c6ac413d827604f46bf4379967a232c1bc47f98d361432163c2c7220d12be31b84ae8fd306c459f43b98b0e0ee2254d197000904de82a84a91e7e129c79d4021a21623cc3f4813700411fa64798bfb1a291f3669f8dcc8e4f1d4c71987268717124c1c547c59976127a3dbc967054626e21e2c0c907891e9e4cc812313c91e864c7812313711e467588d79026a3c623bec6511e591d663e990748e9b0e8c0bd412f815a04ba27ac62109e9113e80b844f203d0a0602c82808e6b0a8c4b6472788c614d238ecfdb1fca18147d6407f876e01fc7354281839e0a04462400380063de40018c051d351c66817802f03fe1c9a388c5d703fe0ea454345458bae15140fe85688e0718ac37c85e4897b1c1467884bd0c02122a37fc3a314251aee25f894c8d3b2e540a6914d0869173e32885ce865f0e8c197464989fa192232bc521229a158a324c51f174a2132320c1bb127917d631b898484ff09fc2f845ed8b9a17044b844c18ca613022e7c69718d116e619d91708b0b14f42f08022841f21c410788908af713f43228bab0d750bfe50387cd17e20bfc062812a8af32f042404571931207d44b845658ca2392c17d4561888e2e3a2acc7171c01154e08988fa8a8f111c615452b89a22cc486242458d02091228bcb3109a242f2282c327067a0d9a27ac62b0c5e140a08bcfa91ba20e9408b84a489971c445cf4277899609da0b9c4fd0a55011e023817289e7444c541843a89971c7432444c197e603f450344538bc2262220ac76d19c1104e10d8a06881343fc96882fc87e702f488343e18b92178427a43c18e561cf41a8428d9e0210d211ed18506cd05de0bb86550a960a3411e85d906b60a340bb823d24f61f7c3d68bb1021e0f041c98c830e56262493e89b0878305dc146823d0caa38fc5d8919b1786125c714435b9e460a6a11ec655047a05dc187857884ff32fc116423d84fe05dc193865524f61f7c3ee87ad21a20d6c1e08c83072608f4187934502cd0f064c482c914a2289c5238ce714390d6e93d87df04fe18ec087835b07c2152c52a8177051a0c9c2f083c084ff))) (q (ReplayFast.packedGroup 6 0xafc31b8237044a0a144da8699064e1ce44c8830707d62e8c13885bf12c615ec86c8e0484e325ec11b8285136a0c9c11289c913460afc13e89cd0e72264418383eb0d320a2c4e389d11b8e09c2145c237050a26d419382250d32272413e89cd12f6268c31b84ef0ba615ec18a830713210a1613e89cd13462724140c1c5107d09f6112827d239a11ac34b853309ee2724322828f13a109f6267822484e314344e740fb81f644e211bc22711c226d40dd897b02261ef44d14227844e25ec4708225099e27344e4811319c21e8c395927d1345089e1129133132225ec4708c430e6623844bd863713a2170433c84ed139508964bd822703da08944e389d10b8a274c42b84eb1395089e11289c713a217144e98005046e273a112c27113a6089411383250216001c47087f9139a09f41404227844e258a140c4f10e0a2722113c97b13a61f2c4e789a312f6200c7648f2e844b25ec4e9927b136a0894470822713450896112810b04e108964b189d3044a173476689d084e309c44e7427d8b822742139c5c30b7909c64e9927b0fbe1f9435b897b0f96258c2ec83e113a1001e33d80068383070441f426788ee0b6a12bc3271745094e00383ee82d71b440b542518c96179c1998bce84730cd404642318c6e1734383422f94de0b9c6e742259a4e26d210bced10cd63bc2107cdab0cd636d20ffcfd51f9a0f446bf41db8bc20a4a0ebcab71d75072619388188387192433b8d56803f168400f41a1809601a2013c027002a312c10041938c4218bc24982fe831f0b8c97441718b8e1dd20b0cbe107f6150c2b4415d94520cc45174155941227b41db89d2829f25d44ae81f5133504b67d48e40814717842ec80a282534a2465d84a2824b4a240b0411f897e13f45d64109884e0e8c10980ec811b08ac0468bf48107063437780e50105040e2e085e104cd00fe1948095007e369a07ccadb1ad5038638b812b02121282069c2b10406038408180f9023e1f2c06982a312f1047e07081030b9203e4656895a81f3204407c82a301c2040c4b38c7d098a038431f865d0fba204407c82a312b6040c24785a90626047c837854d1d66257a08fc3930e2615c2081c73501f30ac418985a92081038615882031a7a01ac069c3131fe1032e2e085cd14a103067938d8702723e5205fc6850d023824122408388620c6c5c8403980723e6a034c1190206127201ccd91027e227c76080fd01c200e4974812b0982030201cc0e1028a4074069901f027e3b0444f80fd01ae405c08f8f7d017e01a424d901518ee00e41b88119088e0114721817101060e6420b9019080a2f8480d4069835e03f424d901518ee4ba417e8639202e0dc401c816d035e404c06380c51efa113c80f819b01ae01540348e43031a032c04183990652053c80c840507f901a60b681af2026031480b819b01ae01544e484ad029e04b41b88039035e404c037819b01ae015409283bd01f21afc03440f983b63f9c0e48371202601bc639870b0d460e6c07c854d0d1e1b6a092c76523c61c2c8f48cd904fa10145f39010823f45ac44f40e1828a4074069901f027e3b0444f80d718ea188c31681291c8600cc0ae82f30586126c80a818f01c2405c2278e61023e407c0cd80d702e2404c019901f00aa04940aa814fa01e2c740a7415580da08e40aa82412046020414592d681c345ac7be8171010603820c7c49b202a00cc63b83db2226406c365916b2032111c7be816d0105057609f8ec12512227a092c1250197404c019806d00aa032c3fb876523c6481c8f4808104fa090415990108253051480e80d3027e3b0444f80d700aa04a494481a91efa01bc0d79013018a011403a901f033603f41618dcb02320dbc0b6849b025a403c58e8319029e2ba426d9019070e405c2278c770d61053e27f831900de057437591c4825b404c11c824104a640440b3834d16220522094c89f020e04aa069cf9b01a63642092c49b2029047e8b58f7c81c3444c80c40d3913e04fc9768ec0819736447cd80b3017f04fc44f87171d81028e29e80950dfa11ac107409d8c960ccc2f38cb6811b178433b831d0dc61d143088809173d01e633b85e10a2a363a01fc18f044a22fa01ec66b209900c60f68e02803f193c3364009a1a2103a003c15702161014120800725a200240fe82510abe095c87f81551516178c1f291130d42477c2ff8a31045a15cc1be8451007e08bc0694009800e4b4408580bf018619fc31486250c3a189c20285d704820c0c1cf8a310be217cc02c800904ea15cc092803d08424c1c20d868d06fa06840e14009a5a217cc02c8079080a04a4046842f04a600740eb868d045a1104070827b0c0a0df408f87f30d161aa41ba844b034232ba003c6250f5219fc08585d7000e09cc5db840302520492003c67f0c4a187408585d70abe4584004800704e22a2c21e928722261154073837d0d16032c6c48a31013a0a442f9859f006215dc18c91ee800f06d408591fd0bae00240468241003e001c2af843522260f94096814f23be08b4518809d00621a3405186a10be60c642218f54829f085c1be412da3fa053a003c55f086a444c8fe80bf0186064c8bf80070d8a04b46508ca5188a303c64f8c710aee037c6a3412d825a45fa0dacf0b0b69064e14f8f44803f47f48bc801d1462027411685b503ae45240ca80dd06fa) (q (ReplayFast.packedGroup 6 0x1f3c11283c7013e02044c9895d00fe2672040c123072227747124063806e239c1e1810f006e236489988db0176123c27f8794806f02ec01b805789860892029cd4d028a3c7a01bc32701761a648998053006e007c09282250d4a43a41a781c9021e015c091899d133e0edc13b82711331015e6a4826f1ebe0f4402b855b1ead015e7b792891df100de0688053006e276c18d89df0a7a25f415e80bb13ae03e411b89d880ab0e440e78063140100de8998e7b01a2039c193816d06e202ec899834b1e3600dc19683591e7a037402a80571e5202046a481f704b63cdc1fb81f90dca0f0439b4057869644cc1b880e706b23cf4120816d22a63ccc6a481f704f609a402b40819c4a3cf40f687b11e6a09aa02ac0e700aa11ac1018f29006e0cb405d808102ea13bc1b7408181ce307402985db053500de07380d5006e01540298a2c80ab080c7948ea51ece11dc0ba403781aa039c78d8c1d02da090401b80db1e5201546a481f701ae099412a8e251e6e02040e680f080ab039c60e80d501b63ca401b82411e363d3c0cc831b02da0d2c6a4805501ae07dc13282551c4a3cdc036808105060e1436386c30d921b043b786fb019e0fa40e38397083107de0738c1d04ad036e34c826121d100de6a4803700663ca412f8e2481a3039c0298327226625d44cd822b1cf6307406d80d501a207dc79482611745036e07391331cf6014c4c980db13320a7c4cf85e11ee10346073913301760c9c73d8f1b183a014c1158241132620c4419816d069603547a781991746267c13282551c4a3cdc068808105061b0c364876f0df611bc0e3864509fa0a3a115c203029e3ca497480171681039e073820303da44cc05d812312ea0c9c34c86a521d21f541af826102960da419692171319039e029869904563a9421184850d323a946d98327226602d40738b7706d108ae02991330176048c4c9811b0f4e036c06a822b055a053c667422b863602ec091913300a6264c3d380db08ee148c09c8ded090e116422d83ba81b70cb427780bb08ee0b2a02bc7011c49014e34c83990d4a1f6418d8203064e2e8c89980bb024a014c1e583ef045619340918f291e6e015c4ad896d12e20a64620872f0e521d2c1594057839a3c6c1b88243048e3cf471283590862497c219842b0f9a35245e58f071eae0a0c06d803700ad08ae101899f131a25740a7822b1fd90fbe105912b01a90f2e1018e871d7a048c0a74399864e1a64352850c817702ec8998327024a25fc4ca82bd0d320e644f583cb13ce30944b38c550fb10f2e286862708210e6611280bb064e25fc34c83990796279c00f8c4d13d207244b389eb0bbe14fc0878837134d0f2e4f5858513a902ee1e581a10d320f2c00f89e912fe44cc4ca88e50226310439782250d6e02ec4ea43cb91ca279c2e4897f226626540898e4513c504c6264847902610f0e89983bd8f8a00821cfc0590aa90e6e2ae85a481ef03dc8a68b3c87330c9c89986a5024a4a321c8c123076e130c1378f5f25123b921c3c3cb1d1d0dee578848086eb1ebc1b2437181de44cc73d436f897e0b2a19ec561220d0cce11f92bd04d50c7e4119118863b388c4c4431b8c6a17d218cc4cd098a2722113d27d1355025e2a3809680fb1ed425c8191094a01f420f40f98ee6075c26e861a81e722a438e40ab81f23c3202bc19500de015c7b38d491eca11040554057832a01bc02b813901e637b46f383731eed08166c08d331e41070e78a8d73026a3ab20e0c6d3135506fe27e81bf038212fc1aa41c1837a144c0e081bf080a146423b8c50838306fc20284770a2613f462941bf840a06fc14e871f038220046c98b7d03862de2102c1bf09e213f432282050b8217846c98ea7100218d431b8793235a29fa102c1bf09e213f410285c916e605448d6831f1ea611fc3c98e99066218043d18b1f1092147a102c4fd131218dc35d41c38c6a13820e0c29d09e21e4c30c91ad16e906fe0df84f109fa070423c84bb03b6147c3d1872b02da2624798927c838307041988335053a13f432281c310021a446c98b0315522d0c59b8204838706fc3958617023f13c40de811f1311070618d9268837f070c0e081be838713c411381c10385089e0b6822709e213f423c84bb0a3e1e8c30c89da83872c2457e8aeb0c6a11e43d941bf863213c40b681bf15fa11e425d81db161906fe0e18b37037d0c6614e84f116c206f408f429d89e20a720e1c31903862c94761831b882a201a0e1c31909e211e40e184bb03b62d7a18cc9350386249a0dfc4fd0a26141c471831912120cd466d8801037e24dc37485e119e6491c66143198632144c4718151063e11fc2f08ab2863313f428988e3155a2b7c66d88070eda2c8c81384bb0a3d070e25d81c2862b17845bd41a1874620ec0d087ce80d301a42524303860e0faa17fc7cf00090bf60268447023231242ab902a85e711ac27b8c5885cf17641f041c388f2191427e81c2839f25e44c38307076e073c4ba418f820e063a16dc5491c410b0e1098eec8567170c69142a586520a920cbc5c1032d0aa67878d6c853f0a7c298428b8c4e3a42126c5cd04990a162e087c684fb15146eb4271899e1a5c29985370fe23a546ef8fd11752462211bcdb31d4a116489991cf064e008462a811511720fe4041417d822613c40be4225939209f44e6897b1346) (ReplayFast.packedGroup 6 0x49ec3ef872b0a8212a40f686d3004e022c109888d10fa205418c8ed68117150425481fd004e07b412b927b0fbe1cac38180b5000e49ec3ef872b0da637f40dc8856804f195404583290216150425481fd04ae49ec3ef872b03da1b4c32987e50d6e06e40138703016a02440fe8703045a0fac0ab855f04fa38a41898e0f036a06b48a4919c816b1504329861f04b618c2048d27b0fca1adc32a82a10572182c11d819f06260f1495e92bf016a4d4c8148e6c804f21ec43e802708ea4722045c1a30426095c93d87df0e56150425481ed0caa068c1d1914b1582096c048802f0906086c1d185d50ca6452c5b2808b0a82109c2518627041a446c4138c5d08b6122414d824c83470c6412b927b0fbe1cac2a084a903da1b4c32a81a30696224c16786151db60ac418990371165068e93d87df0e56095c2a084a903da1b4c51287e104ce120c56081a284cf18cc1938acd23162b4212dc62f057631ac25142599bfa215a12bc98924f61f748688d8f130213fc4bf424f89fe1eda126cc1f074620ec18980911ba5004e009839e848f004c355423f80264692008c013002108ee56c89aa845318941148bed003908de1d285e484570aac00e42278fa6031c095421d8bae001c55042118a1a169201ec03d20a1083e6ef866b1bc5080686c848083f32fbc54741f78cb21f7c39582cf1e6219643ef872b0da6245457b8eb515bd02d605a80b7191907c677b896883df2db41338b5083cb083c6d841d788f207145dc850b0eaa19dc44c41cf800a024455784a8838f319c3c682471fe106de192869918da1efc85941ad836e38fc34d8535069e3bac157801d249e17741ac92e1035906de34d849b0a6d06b69068e6e833f1a6c6318199843a0d820a4c095229d030e087803e80e7081409d81451a9d01c600c804b088e0c4c10087af000e10047248be504761b62037c34f229501b68b592d1047e340401491810609004e009806d0cb218ec009406d80da01bc036898880df1f7c39e841d111501b6009807300e21d8c93d401381861f0c3a2801300de01c403688950642220a036c06d01861f043b581490e9201bc03984ed09ca183c2e087ee818701cc03880c30b76052603780731192139c45e40c38f361d14009806f00e20f8c061406d80da01cc038814882fb18d43bd414990420664036801300de01c44098321102d01b6036888f00da06b40be406d802601b441c806f00e220d419083310e7a1d3c89788448187222c190889680db004c34b819f01861f6403684cf038d01b634b80c30fb201b40e78d5480db133c34b853300da01cc0db8d5d0652030c45c825904aa3944120851302da075c73281491c6d075e28e82971766194466641b7865206dc0c641cf9dd63b7462c40c380e601b403880c3039e2f540db8bde839f030c87b8095039e43fc11f801d01922f720e7c0c322d601cc0388c0d19261e7422f8c96833f004c0cf41c78d2e47342118da0833f01bc0368071033e21ac4288867049a1c6c39d8320833f067c037807310be215420e87430ed6139c431419f906a01b4038841d0e8211a412688388027004c0cf81bd899e00da0dbc8d10c7906b63a0876100e201cc2dd88d482fb107443b4013836e004c466806f00e61ae427d88d500e61b42009c013035a13a4127807300de1ae4037879b0de61d140be841d10fe01cc0eb88790d32204c18190e8835b00dc25c807310e606b4437401390ea1a640378071113a220c20e81e50e7e1d043a181ed224a1d6c3b086f124fa05f4087881b002602b44648ac9118d004e039806d114e12cc2398013049e0e4c5c490e8836f230c45b806f00e6260c4d5841d0e861dac273419f80e601c443b88d5111e10740cccb990e81053e2a5865501a5051e27e863b0f4904f63e5898324f61f7486887e50d6e262403c8bd6802b005468b41218676382a07cc3b104cd0196032822481e3089c4c140e786fe312206dc38f0f21035e6ed824481ab30dc10340d199d60892067c02f1842046205dc983120a06f447f4053824204f402940818aa6285a03fc175037a0282033c6a50b5e12ac3454063a2261b2c21b4055816a4b9a01bc0bb00ae00dc05d86992266015419283c3021e4a24223806700fe12343138c4d08020c6c0408063019e265c4c98211133d033e8a18794810325d418e8e1a80c7018c18d83c300aa1a641928067021e02ec8998081132626640de852280ff0f0c02a8699064a019c0878063017644cc03f8081133225d44cb899309f2027e31b8354810302042d68c4113de1ca43c38c8e8103048c4c08983037a3aec373814680ff1a9434c8055064a019c01b837480cf1a9486c4055a2660ef4031803706e202ec34c91330696043c9448019088e1dfc03f80810c9a048c794822500aa35242b68067019e256c415896d057a16b462086cd03e6027a067c699069644cc1b880bb00c64a2401b8019088e1dfc03f808102463ca4087822500aa3524033856d0c9a3c6c0de80cf02ea261442382bd188207bc04fc09f05b9033e0318f1b037a08940339133069607d40f8882f1306027c79982950daa3cdc0fc8f3c813f0dc4112806301761a6478d8423036e441c0cf83b30e8e0ed41438f3d06b23d3a040d13312ea043c01b86990176018c9448019088e1dfc03f814f059e1cbc3a5899b2276267a03fc10f003e))))) (q (q (q (ReplayFast.packedGroup 6 0x4940118405044a141c01f8a5b130629e4717812308e6043201fc0f913de278c011803f044a11cc27781ad065a18dc20286990036025c07d90e90b7e1eca086c4811ed103e60de803e804700fc01b84cf0045019e00782248047019c01f8097003603e401b802315e20fac33581568047006c0868c7d026207e431a8022821b04345b640238046296a098c01b0e5e1ca43a590d122762b0c57b83bf19b5043600d8af3157e2ff45b140f98d3200dc193810b021219ac510406780362ab456f8b4f17fa2d1200dc225007e025c03383270d3231b41838505060603e42b681310a1a043424090e9069e156c00783c7172a0f2400d80b70136101c4eb410d864e1a642868d6d06c2319408640f9812e00fc033830318da0c1c34c8505064e04c428685a116a62a042e5863701f22dbc6b68bd306c231942dc4131812e00fc0338303060e1a64282832706ce0db4150813115e20934521413180ce00fc0988a7f0c6e0c1c2e781ee8263025c01f806706060c1c34c832702620d9c152836c8263080c63e813100ce00fc18380970d3214140af8d6d06c20436071810c82bf00fc0338307044a120466a8ffc826331f401f8067060e318404b86990a0a0c9c12680bf174502461e3914d0711019e4dd800b80162602011ca151312298416082388017019c0058091007e133c01181f50a9609041a5820303e20ac41648ff50e9e0d4c0a28d848123008c0fa82a30ea226aa033c1c500cd01e6264822480cf278c41f89a8804725a403382250016025c4fa850f0bc2028c01189d680cf152c005c07912d200fc4f880910d2e025c6328627099e2f1c24e801f00160d0c02f806706fa17845b3409180f2024409889ef012e042c112902713ae172c277863717f104c61128a4b069607c40eb409196da024409885c116e504c631b87ef21a22dcc6c98b6281232db433b8b6316e617846c98225100a1adc42d407980f227c4112815f02620cb4781809108da3352098c15f054609041a582b1026241120afc03f0b4208940488131866226a2048c5cd05463c0c22e847917c501e601f89f100f216844f986430bce09c44d44079807e0d2c0cb403f82e2073c4f889f70c7600fc93d87e50d6e1f7c8ba8079026202445384131807e262203cc9f70c7600fc0b8927b0fbe45d43d6809704e6262201fc9f724f61f7c319813113ea01e44fb803f15a219dc0f482a713e205c404b89f703d20a8431d927b0fba43445cf87e50d6e0d8c2358d8f02be069c22282410fbe45d465681f301221c3445284d4807f27dc31d8079012e05c4194927b0fca1adc3ef91750e7a1cac369927d04d207b40878b15162e00fc0488b0682e301e4069817113ee49ec3ef872b04861b4c57b81e900f207c20b8c9f702e2025a121c9f700f2299c4c48a15054607a211fc331048622820f7c3ff03dd073e4fb927b0fbe1cac04b810b000a07b44c086d3135101e64fb8079039e25a43e58980839f27dc03c809713ea49ec3ef87ad2276028c41e407993e226a44fb8097064e01e434d82e913e901e64fb809700f23cbc0b8c1ed039d01e64c489f724f61f7486887e50d6e08fc4f7896900f205c211fc9f7012e042c00281ed04923cbc11f424993ee49ec3ee90d10fca1adc31d8097131229c470c81e9173e387c4c1423f93ee025c11f83270d360ba457b423f93ee49ec3f286b7012e042c11f8b4f16aa17048138362847f27dc93d87e50d6e08fc14a8b70847f27dc93d87e50d6e13bc23b8e19077e0c642454209849206720ddc475044905fe26783a308221f3c25284930032082204bc8e71302025c0dd81130f7a26a204bc097137500ee01d817e83ef0bfc27180ac83af13240eb41318c322cbc5b94097930207dc04b89f1130207dc09889f718fa1a9a0fbc23f026227dc93d87e112a20a1c00381f71206118453841f7826227dc11f8007043207b431d81f6850f0a1c09889f714fe2bcc7088946850f08fc09889f724f61f9435b87df0f5a186414385d907c2321c4c4894b15ee2e9c32d423f8532090414b813113ee49ec3f286b70fbe1cac3f08951069625144608461169e0a740d3868f135603c419b810f05862db434f823f0dad0a7693d87dd21a218ec5cf8b70853327d4098879713ed025e09889f70c7607dc0f6809704310a5e09889f724f61f7c4a882970dea0a742e08b66852f04c44fb927b0fba434449d8d93129504c64738225052e06f44f7811302621e8c395927d13510a5e0de890314c2260c0df8a78852b39d4112428f82263472143c2191b9239e2121c63b0d5e200c79786b50bd60104121871485070f64112427d8bc22bea13bc5e70c861b7c8a3861918363a9c3bb87c9034e15f43048287047d09c6151916484df39644c1426986620d42123c5a702110876003869b069e383c15c821c81bb037412342679e1208920e3cc67038e357c726425ba176431426d8f92812f17543c784a9025e0e8c04b425994722f14485424d864e1d9c891423b84be010a0dac175036908d62e58856846734645e28d76841b195470e41c191a637820dcc49b1d8d06d60e08982835b12ec16541a3930e1b4c4d74197863e19d205ac233046902465ec853d032d022e9928b3e800f001c3d7402784ae150493d87df0e5612a40f6802701160b3c087883b24f61f7c39581ed0da6289412c408b84ae) (ReplayFast.packedGroup 6 0x8b60028b4c84430014587421d800a2d6210cc005115d083600288f08413001449c4207800a25520fec00514c507e60028a5c83ef00144ff41f5800a213a0f8c005109507be0028a5283d3001456241d7800a2b9a0eac0051451073e0028a96834f001449241a3800a24620cfc005136505b600289e0828f0014524413d800a27b2098c005142d04be0028972820700144c540c3800a271204ac0051285001e002808f000e1c7a047c005230500fe1ed8224805b0014505402786f20892007c885094500160078225005a00144f381470015001612b800524f61f7c395803f03da0b3c087809511ba1f84319883b08c22692002c257001e144c098800503da2cac32e87df0e561b4c4d284ef0469003e061808f24f61f7c3958655025e043c09e800f059e040c0f6832e801f030c007927b004e1f943ae897f130e0b4c112412f8186003c013808f24f61f8432a86330b4e047409788d908c225f2097c0c3001e49ec3ef872b004e04bc0f686550b4e047404786d30206237209ec19f11b1040e047821903da49ec3ef872b19c5030e047802d130a23ac70889ac811f49ec3ef873d0e5600b432a808f130a030c4df80d3065209a44d640c3805a023c06183270d360ba4501408f8186003c047800b00da17b434d832724f61f84319918b05d2040c4ef408f811e042c00281ed24f61f840168633001604f471385c112fa26dc11f89a4811f003c0138131000a07b493d87df0e56068c0479032827b49ec3ef872b0fc218cc0058949231639f436989a48263003c081c6550261030e01689f9130649ec3ef872b1356025636981ed03ee0012047d27b0fba43443f286b70f0a179c659895e805b18cc016927b0fc2360c00540439d260892016c08f24f61f7c3d6802d008607b489d89de811f1724016808f0b9200b493d80c30eea144c3ef91750f5a04f4194816d0632025464185e1020620347d3844506e60c5a061c7dd21a21f7c8ba802d0632030c2f0880d1f4e270c269800a8187030c586414f901618c2061cb4b16ae20a45724095a4f61f7c39e872b15ca26241348b0c805b2b2c0a7927b0fbe1cac016873d027a030c33b809524f61f7c3d6854f0726053c3ee863b1175025600584ed0a7a23ba016c14f027a49ec3ef802d012a270c4d84095801613b446e402d865202540c8809506521eb42ec810f1fe607b474f802d16ca0e4c64189b0833f49f446e417798161e2a0a7d27b0fbe262409e87e50d6e0b9a09ec14f02ee49ec3ee90d10fbe45d4168834b0c6604f40cf853d0c7617843cb870d173e3e9c0d381d50d5a135c005419f827a25c20ccc62709e904f609e927b0fbe0b24229413da4f61f7486887e50d6e393c27b869f08d6053c8cc813c82430e5c11240ad892a37a41874093a32e02b4208866b0441022609985ae80db02243d7810b033e08742da8f0b00da097c6b6822d0552467419d8092816300dc054c66b07d501b604487af0c4a175c2b4810b0d36067c10e832706ee0fac1ac80b1055209b462a833b00da126c0c54093815244348cc4089837a0c9c0cc81cf011208940498c2d0d360c3c0eb8e0f016204842118f230faa16a40218a6f140a278424d8ce883af0664132835a839f35b41f58265190d066619380930d3606640c641c9a1ca17bc75341ad805238320cec6370fdd065e836906709b63e020b8c465058d057e1b5822482930e0c6244015802a0bf423e85368263009c12340c38da649f40f680c28247080c15880a7028205d440e87b709d212fc5ed410d81360c1207dc62f1b32372a065ca7d0226250a04dc7170256124c2514097844a33ac75c802388ae0cf2007c0fb0136025c0078a3f03da0c6431d82591801003e32a830f07d60c4407d809b012e008c112871103fa1f9c24080cb0abe169c007810d024618bc26884a08247162c1c59104821b07f400a86cf0e064412065c481044a371484283df019503ee04d809700461954188883b034200643bf800709a103e627984571b35032e04b81ed04de2f1431d890d04ba30ba04dc0cb012e008c32a82250622026c3f3831909020c3c26888410abe422204dc0cb147e0894188809b1312133432e87e50d6e2b741b187ab0542385c137409b8196025c18881ed0caa1c9408781c909a20c9c731869b229e026c15c83488197008c2ea809703da19541128311019639c414d40cb84260e8c076810b0196260c42689aa8197032c2638e2d09d2002a065c233098e032a04bc023007f00143c78ed90e99008e1888225099a025c0058177007e008c32e87df0fba1cac39e878701f22fbc07d8c8f148a082457640fb812e00fc0bb865d0fbe03e43ee8787001618cc19c80fb191e24fa07dc023007e025c0bb865d0fbe03e416b810f00161f743c3873d064e062c0a5925d191e2bb207cc69b02ee18cc2e886e91d0a0c9c1748ac6807f00fc04bc1770caa2ce42d484d1041900fe01f80930d360c9404b810f0322258411d8e0f065a395c8ae84f7090a14d204bc03f24f61f7c3958093004605dc4018a91107a0b32049c69b064a17640a487d9012a385404990f7040e3a7a01fc023007e0a3c011803f001613b474c8774807f05dc4878957057a49ec3ef87dd21a21cf431d8633122e002c61f8cdb066a06742d884d8804705dc4c2401b8ca219ba005c00b1376025c193801b01f2)) (q (ReplayFast.packedGroup 6 0x444c22387eb033a02be074800a802f168405880370cd61a6405780b3016e005c24d806722260cf419390e901ae012421b85da802f02cc2d080b1006e19ac0a18017025610fa0acc47b01d5005e05781bd002e06b41868af102de3ff403f8fb6828700dc335814302b200ac14b80b70fa600dc33581bd22d634ec0058c8b049105be1938e8882b3050c059812b052d050e05b8b9d00cd03a605680b5832e00fc3fd40b181620fac313866b093a02d4889822b0fa502d633586a50c4a193c34582cd0d1a0fec00e91a12292167a00ac4050b42193c57880ef220a15fc31880eb0d060ca406a80b50cd6127c07e8309060a28dc00a826b085e097c0398141115218140ac814301570b047e7401586120b4433583290d060904327856d04c64af41488889002a029c45480ab0286085438492070a5a03a471d414390ba35e41668d74816b193c3418671093602d466240ef873a0e9457885d90c9e1a1c60986670cca050c24f816f005e03f4077416f8052079c0ee81851b4e32420a1c5d90d0e19943338af10bb2304c11b8499092618bc327841325d2050a083d11301f210d205ac6830c9e19c4267867f016a18ac65d8199092a2cfc2c782310b6e05ba05ac67f0946140405a802918be4ba205ac6830c9e19c48b583290a8e0c9426785a102ee19fc120802f020e44142bf80eb007202d48e991cf018e4af42db800b191602b44548c22816b133c327856d05a210244548d6f1f7e3ecc7d082c9016a305c2d984211f69097e217853684b302b4124c7fb059241dc7c184db20e103e607c8480846308c46dc82c920c908c616b803f1b7508a60dd816c841318b4311859908ca0ad20f8c5c1005907262e381c883df0acc0f741c38566260a0e0cf912182136c85c419d81fe05a20c5c2ad1b7503a60748d09055a39a2074c2cd0582342a001c0e908160ab4001416fa0d236fc165907282c3214c43686e110d104b61ce812d1b96061410d913704fe444c11441358b96075a099c23b1372051c151856e8237103c016410586260a32071c16b0059037e29984230a21028e051802c8197096402f848104d215b42d390c2815b0ba483e40898b4e02042eb825900be33dc64340818102168c04483f104b2017c67b408984de0014000810304da0c02040c00504be020403681f10536090431a826f069609da040c001000a09bc29d825f000a04bc623810280930fac02440259ff6361c1648ffc800302240de810f0002009406580570536191408183eb198a0fc408d8081001608c424780ad0ed212da044c10f000200940de80cb02060c44089820880930db434380e304ca02fa012c327031645ac66240018d36000429a810f037a0be41878025011212549548a6f0b52169c024855f170e156c3298161145644342cf82e505c200741d340898d3614d40de810f09461884313862f001638cc04480ad229e0c9c874843103163a540e940ad89fe032a044c1c10112352c0998d7c8113043c165813f0385009634d80010a6a043c0de830f031e45ac90d82ef05d6002c01286270526128a012c10f22d6002c34d8535037a0be425c8025013602cc0638105268a383c14d80cb0102335c2e6819d02050096005849507f618c40248013027e04f427f8fe2802737e46838d6680031a6c08781bd05f20d2c289852700024b948b5921b239e06c4014802500560bbc175809b0fd6022409f80ad0026378a056c5a90b4e08a430f4013827e0bac0878df11ace08bc6ce80df088605bc0ca80130fa102262da87e9009201d67ed8fd5059235fa024c5570b51000634d810f05f2149c00084a30c42189c317872701b601240e1803f05ae35d2024c13f0266350416b8d428003043c3f6869b05f2149c06d8a6f0002012404485b4809306f434d852921d100060de810f14de1a6c17c80cb037600042da8049026a35d4154826f0b5212542a08b870752092405640499a6a0b2478b4001837a043c0658a6f0d360be409f81330002350c2d78cfb055201d4024826f062e15040564317837a16a2056cfeb01590be629b853305f20082188c1bd005a0c0e0b5800a8497397481e824b1ff90bfe77a8ecf0c0a3bf2174d08309b63e12173c07f129e02ec2fb892285270fec3c14205897e0a4a039c073040a3dc409c8df685bb13a4275821c844b0ebc11242d7879a0892169c47104490b361e9822485970f4411242c987aa0892160c3d704490af61ee822485730e5411242b388f20892157c3cf04490ab61ef822485530edc11240fb80ea03ea041c685010508a630e8228851b0a3411242a78c521e7a0b5c3ed09fe05aa142c285005909c60858004811b09c4198860d0c2a0232152c4d1022d0a8627781f6853f21c4016429d89da002a038c225074617542b5811d00e23ae214dc00b09da083214ccfb30cd63f420ffc1ff0449077e4c189ab02ea077a07bc0f704490a5e24d8cc4852b077406a41cf857e0af40e7428f8f660892002c005140909f6002827c850f001466540cb800a032a040c00501010576002815c82ab00140aa4273800a1542137c005141101ae002806a84db001464c4269800a2ca212fc00516b909760028c3c84b300145364257800a295a126c0051929092600288b0848f001455d4243800a2bba11fc00516d508ee0028a7c8473001456b4235800a2ad2119c0051481) (q (ReplayFast.packedGroup 6 0x2e0c1a785a480930004193803700922e8c0548001064e01240ab8ba28093000401b804918da0c9c0928051893629ba024c001002e1c3a022cdb720be0b0415e9059229a415a01dd00305964002012cfd51fc6129c7ef402185623fdc127900c801342b485e82c11bdd000e0008007006e1884313862b0016124c00486f90e061bdc2a28481093200848b592e5167e02cc95e81af0132000a004c0010926002c31586270c42001c01b803b008a32ec8b592e5167e031405980c70b6e4af40d7815f0932000c54d82370bf61c82001c003004a015c00488e8808b124c0108499023201140af848117862a2a01dc62b0c4e188400385a501ee16dc59f8052804b000428380371372006403c84fb212100664d589831a0a24f2004c4f90ebe3f7409f8df2800f000426781bd0d2e001c8e6853309ee0744004800b01be014406281b100321294034849d021e012c022848d0c422a2c33883e519a609ac98387cd028201cc012803b11fe0cc447e403b89da137c3cd86f312ee00b60a883230349009631b802509da180c872402591be0cc446e401980021a5c26780090032126417c401980020e8c5e3801901aa00045e38019099e06f48e6869701be184c0628332801300042678004800f000434b84cf000e127486d8004800f0004267800703420012003c001099e1a5c0038627178e0d9400c825f152a3a82003c0010d2e133c86c800580021a5c8e68e9501bd000600381030c6e0004002854b005a0024202810b05860a6c0878b2f0b8217842578b85097a228c39687c9100218240e68239034618545cf834d007500260008009137200b4181822080130024012822d09d6002a012c02d001605ac0b64009811e040c31b86e90f9200240eb827d0376181a004c08f020618dc374880100d5001e00380010472012401640078016095c00380250012090c0fe864509fe18dc13e8ea6801300041988133170218dc0044025800e051c0ea81310c6e2e02003c001000a0a6c2758007028e08cc0ea815d0262191427f87710d2a0afc0f68ce4800f13ac0028001000e090c0eb84ff0baa0e8c012846b02090096121864504fa445a003c4eb05360014004806d03da1dc4003822c801308ec27f8bcc800f0a8c0204005833e040c0038009000a0cc4038822d04321914020807d05720a1419882d30c0a0094349407d800a002419884cb005901c6002812103760a7a004c0010185001e081800b000e001414d861910021724038817d0012046c416824280e3001431a80011372069c2708238800f001c051800480db1b4c39490d100d70cc409e8645006a1a52020cbc9006b13fc005402590022024395873d0eae1b4c93e87e32356438c0f98041022209e40ca80dc801302540d1864506620212003c0d30003002c012813d0002040c03680070c6e00b414d864509fe3aaa000c071006a00b4081800103da1e3c0354001804a04f400082cf00121ca201ac16d01c604f2012c035001601f4040823b047e091c143863709d2166c01285cd0b9209c40a3408180fa002c12680351466022431b8081015e07a419a8cdb1ab62004103873d03e24974374814b1c2a0b72057c4bf09d20acc0ed802c8113260c0fc81c3097e13a44554081806a002c0fb81cf0c6e123c1268a33097e13a404081c90059020613981ef04b901f600589ab04860acc274827d040900961348025026a172c1168235097e207a01ac0350b7e01f42ea802d0162040c31b86e9100204f46c981f680fb00d433e8071011202bc01a80b115121a142df816d020604f40fb819f09fa228c040810f00f902be057826881630a840b640af806a19f403880898112317c04081f505490226005824d0a0e02242ec85a900d6080c8064089801609342468a8902da439c0164035806a1204134800b049a141c28b403581120e8c08380348143370483582cb20e900d61d184d11662057c00585b71222093401a90a3059637ca044c5a909a22cc409e81f71aca014c27e92ed0a550206106813d03ee06fc0cf40718102028404485d704de169c32b80710195028604085a7015e1d340508521229a159a057c5a70102452c1e38071014309bc2d385e702aa08a485b8387215d01c60848b9b00e21342040c081000a09bc09e81f702aa05ca046c0c5225902165cf802c80a317a406f4049818604bc2f0808c806b093428390b0804b172c10e4017837a005c058803709022bc478e86990cd61684101836d064e059c2db8025093610bc1059187038e021446b4025806e19ac0de8017016212045788f1d0d3209141b68327004a039421d80b70a8e322a012c5b7013615e46558cc4802f00dc33586990092126c00b832702dd005e01b80490936005c2d080b10cd6193c0288325006a00942c081430fa50096101829722d60214050802480a300dc02484950936005c2d080b10cd61a6432783671746056405f90d90ffa014450381b880a333e46624049802e02c401b866b0d32193c03385812226035c192836700a2125c8158049220a05dc22388430fd602ba0bbc32523020632028c64f016200dc34c866b002e019c2c080d7064a01440b7c0490321014634c80370cd6193c058801700ce163c2c080d7064a3694251833d1746012431780bd04c2095402881ea81af019c05f90e901ae0cf40a1c0c702572cfc66240d780ce) (ReplayFast.packedGroup 6 0xc2a037c00b009601dc034868d02ca021404a849b092e01f4055802902fe317c3168101010e33f4104833d00de34942ee84b900fa444c283806d0296497c8a280c5016602c407a406f80de035207ac04b0d1a05948038e77199a05d40bb80f48157444c5de87530c621fac05e80c70016315c5d0806c810f0b842ca4085810a0614034804b02ca00a40bf808501d21a3404385a4812735e40558fd6810f03a424c819100ee01342ad855701260e843438631010e0ca415d8dcb05be028c40788650e5a0582042c04b00d2025404287f1078e2e54015837f0792002c063914500d902160258095010a126c8504029807600a20c8c55f00b90616048815e82ff012c072807f217e01e402b89e482fb27940e28050827742f409d8f68801f003c7574021801e008200ac00f05cd000600a800081df03bc000417b853200020b0c00f02c103ce00780f28127024c000401b803600020bbc00f103905ce0bf80008247003c0914171801e0b620b7c1e5000105b600782aa82d7003c0d54167801e1eda01ec03d0001007e00f80008177003c05d4165801e208a0aec00f0e69055600783c482a7003c8674151801e1e820a7c00f2579051e2e78000828b19cc0004143801e2e2a0a0c77d000104f62b28000826b003c4914133801e22a2098c00f102104be88c80008257003c48e4129801e2a72092cd51000104865dd8000823f0d1c000411b990a0002082c00f2269040e87c800081fb003c19540e98cda0002072c6670001038e34b800081bb197c00040db8ca2000206bc64f0001034e00789be8197003c58440c3801e0d1205fc00f068102de0078b188163003c15b40af801e0cfa056c00f12f102a60078a68814b168400040a3801e0ac204cc00f1379025e00789c0812b19ac000408f8ce20002044c665000101fe334800080f7003c4d04077801e0c22034c0011dea085c0348ee3058234a2034c0011dea01a402586670cd6002c3f68ef30a5e13fc27d89e480d3000477a82171dbe0af4694405384820292028c00f137100de01b88d880973edc6df8145027e38d48408ed1093603f403392e5222645ac056800a8093000425c81ff0cd60a6442e82cb1f61011e8058d8b0582400a01dc4cf000100de4bf829d00ae00dc229864500022624267804700be33bc01d4047800226242678697003e0c6c01dc0010b82344c1798ea6806f25fc08f89828053473400040239ff63fe41658d86802f0d7c2188480801f00040118037002e19ac3318307001e00ec97491d300520314063821f0fa6167201dc001001e00dc01d80168047000401b8017060e008c19286990cd6003c0ab90d9189a1ff497480508047008c9a28001006e003c00b80230cd645340628047018e126c2fe80751a6e04fc17f4047800206f42db403b8cd60142011c001002e0c1c01b800f0cd6126c8e98a6e802f003c0118049008e31e41d186130076005c2d24047808e0002011c0010046011e192800f07d62e8c00b870f036d008e01180178002005c63740238002003c0118049037a396c2d282031f7a01fc7ff4023800200dc007849507d600ec3308017229a16942ab83a1075218c40118dcb00ee01ec005850904b1008e000800f006e00ec00b85a50abe0e8c24d81bd008e008c4ec896b0376092a023c001006e003c1f5803b0cc2005c2d2855709364d14095403b8002003c637914d0085008e00084b90566421410b843f239e305c09f851a801f00040058023002e00dc3358049037a141c007806722260f241e380c70056058c074400f800200dc011866b001e005c01d80470326128a023c001006e008c33583eb037a003c00b8699009500ee0008037004619ac1f58047002e003c0de86990076012e2d284811dc21432023c001037a0dea01dc0010046005c01b839b0cd601240de80471e3a059c8ab8578801f000401b8023002e012422383c70cd606f434c8067001e169424082531e3a3bea007c001006e008c33580170092111c1e38067000200dc24b8023002e01240de86990b4a12040498253001d008e00080370092008c3318096804700040de804918da014c19280690046120401d842702f60474315800f8096003a01dc1ff040601fc01d40719b461202034c0890102031c88984630016461c036403b8076362a029c001037a31b40ab869900a601a472b836904023c72034c0010092014c0638c6d025201a42518ba10102444c231806b80da002a034c001006e06f402480c70016125c0b2850700da444c03580da80a700046368089000231b400081bd0d32122469581528093000401b81bd0092014c63680690cc601c406385b70113055c163808180d601f604290a080d701ac6ec82d71bc501c6000803700d2198c0298c6d009212e46168071010201f404282d7007e083a042d0af059637c203ec00100e230b401b80690cc6014c636804900f902066ec90a10592426403ed11302ae05c451a82c70fd60f1c064800b00da0a9c0e9814e80e3014c0ab80010d3243a40de8481064e10c495c8c6280db004c6cf803f038101ae01f82c9213101a6000805318da0c9c34c823d00020124029806918de031c1e4806680d300040298699064e31b40de85b70479014e0008327006e06f434c866b002e0fac02982110901014e0008037064e1a6433583eb002e012403383c906da)))) (q (q (ReplayFast.packedGroup 6 0xf40084053810e0042027c22f002101360c7801080970394008404581ba0042021c095002100ee03f8010807313fc004403784b6004c160804480671a9434682830bfd00c60348d2f05923ba2011c08300e1007e3da81de803701dc00840158022057c04a8080802300c40a3803b00620fac01980db002200543158b3f018e16dc02f4015807600c400882f507d600cc07580428023007c02a804300620fac0198c5f00720164011801b0ada036c16884b9026600dc02d8d6f0a8e019414a8f95039608548bb804b0946140475480150222044c0bd8011044a2392025c5470062007c24d84c1009203ec0314043803604cc7de4023806602942a0803b07d6008c029403b803600c401d82fb02da021201dc01b006642cc2c7801f198a126c03e4023818e006c2db833d0085006e01d803107d600cc0268023009616dc02780530b06006c3418558809700c406d804b00ba031c09381a90362002c02f815b0b3e444c11380b480bf007c01883eb01b60bd43a9804300ce1254075405d87d6013c02985830b22010a029c03101b62cfa027c03101b6013a011c033007600c41fa82fb003e331424d90b300620fac06d801f011202942c7805d00ce012401184810fb205da026cd39006200ec06d804d02b60bec1f5808a809b00cc2c4804c809f056c59f404d8b26010a01dc04f00620fac019804d0036010c34181e300a6017c0468bf31a4a08240b5803a811b06bc2ac405f85e21652029c031009a010c1f580db0c5e05b43a9404d8066007c02680550b1e1254033404d8066014c01880db07d605640b680a5020a128c3e9804d22d605ac8d4812080a700cc00f849b00ce163c0298055833200c2029c01f014a126c03385810112012c01883eb0fea014c3ec826680a70acc046404f80aa16dc061404180a204ac32040338066152c020804f0b4a0342027d14d008200cc2a585a50085010600f80330a9600c406d814d090201542fc83eb0082126c21784950b4a033400d8ed502f234b472388ec808300c41f580550b6e026c061813c8067013c02980330566012c1f5814d090216dc02a85f91cb6026c48883e70082017c2f3817080bf084c01880db01da1dc40858bf12296064c2818af91b9501067d98fbb09623c42019c053009e017c01980990082003c2eb805b13f61a74154907a808301044d5405393ca27a402881c50566179c02580550bf23efa027c0d30a0e013c4f384fd13f1013e7dd81c513f1013602582310312002c1ae8258808b42a485a84db1f1d00ee88987d300d500c601891d3003e011401d85b6808b00c4974802b23a6031c88391cf176a322c12c800a8063013c018805b00a6013c02289831332016c04c804d003e1e9c6088f4b01121f644d58175001e1f6a046c20302ea0302022c04f0566012c02a85b70286016c022804d003e0fac0e28fa5054642cc04487d9015e3b6c3eb895c808b007c026803101ae013c02d815100a6304466290b3092e022414a87d902620302018c04f00b6013c0268045130626644fd80990bce094404e88ad006225aa022c04f009a0fac00f82b30096050c777814d00aa088c2fc8039216602243ec815320c6011481c404d803e013c6628447093622d40998049009a35ba042ccc5003e111c24d910700fb04cc02440538a820294213404f8076007a026c6cb007e012a022c96f0546025a019c5e70629007e00f8141009a00ca00fc045017e007a022c0d7011e038c022804d82aa050c025805301261f4c03e404581ae023c0718033808a00cc055804a806700cc0a68481009a0e8c2d2907905823712022c0d7011e1a040818033009e161c07c804b008a0ab4206404f81ae023c3418103028a0fac019804d009e00cc03e804b0b6e244402686830d02016c2178275010a0b046e180cf1b55021681d80cf20ed016e13384810095013e1ab804f075603bc1014033996a023406b8103011e1a04341803300b640fc6a2804b0b6e120407c89110142421c07780ce80b705540a1804b00a702143ac809280670234081858720ea00cc9438085009500ce04681030b0e41d402d8589007240fc13d8dc10142021406c804b0b6e12041fd8911080a10bc7dc907f210e397c0cd8449019e00cc029408d996a03248438d3b011a02cc058908b1f8e34ec04680b10f32244414481b1209604f411182d50251032606489e909fa27ea064c05f0191033e0b384fd001d03262f3908a816702345cb40ab812602148a6818b20e9024e0498283055a36e2049d06b007e3702042c2cd05923702026c04d1b760af4832404d855e0b046dc404580960ab46d5403d808a013401e816e80fb0ab41668dba807b0b2c01e406f800a1202026c2af057a36ba022cdad208e0b048244009801201146f082cd1be5011615682c92161007e0a98044800300a4283804b00d201bc0b2802902fe03a400083b900ee021403e84990d1a15fc049800b05c605f427f813a8003012c034868d010a01dc0b2802902fe01bc074807d09320bb462f804d003e02ac7d48001002b16043e980bd1c790006037804b00d21a340b2808500ee00a40bf801f00fa02ac7d4849918be01341c980e90126048431680b30232000400a40b3822a315c0678685087102ae0a480e70c5a0b84090407d80960594074815f0b1e161c24e828b0192031c03b80e10186) (q (ReplayFast.packedGroup 5 0x12e4247864501b60eb43e9914d00a612d423285990dba1e22004d0c1214e00fc6fc40018a26002425c80430016141c00084fb1fc60acc2748513008202ec2478637040a0a3c46785ab0269000600480430a26006c000801507f6444c02480131dba115406d8109084a38540c6820302ee19fc1c6804d1e55004e1fd801d0026128a00ed16b22260fec0248043004212445f0803521da007a00ac0010012144c021801522d629bc009c1150025005628980010b6e00842898001001600242838783002e0ca43428015008600740c487b90092026c251862b0ac6007e10181771e55007601085130002002c00485070f06005c24d81870039005e00b8686803b144c000835f0876120200ac0010a264aa422b86cb0056008c009c5b72289000600485130016141c021802f0026043c24d800100d611dc8b5925f086e00f46604013802600bc00d80090a26002c28384e9008612e48ad8b8f078e441c67a8d8d018e05b400e800d08ce01b430f8a55063613ec159801e801b45ac8a2800d058a15d2009c0090086005424d8075005e144c0058031004e141c09f8012805f00240219113002a126c013802e806b010c0848400805f0e0424d818908521002013d16b14dd0026004846b00f2002c289850709d213ec28f8df31fba1e8c09f81c50e5601ec93e80ac801301e400d80db004e031c00586a5004203a4289850709f600246f98fdd0122160409c8b3f1ed9009e289800b0a0e13ec0048df3217a1f4c01f8be8804b03fc0c181688043006c010804b01c600ec4f2817d00f23f7a010c02f006a1a04025803b1736038c012849d020e002c01381ff0a0e080c0bb8020804b00bc07180350d02302401d8fa90cf601141d284991b9618c4012818118ae03fc0238507006e002a023c04b01c61a043e98cf501f205540794037809600ec01c83fb006d0096022804b007600d45cd867b005e126414a86810d06038c8a680f7028616dc2178911008e009413a8176805f038c01a8681181200ec7d4804b0016129424f8507046e18ac249802f229a03dc2db83fb085e1ffc0b18036805f012c0228cfe8043012c010402781c600d43408c0900763ea40258b9b0d06011431584930932009c0838cfd0b2e0b6c0af82f7194638e4017403581c6141c02a803500ae012c01d90c480ab038c4f2805100aa18d40e289d500f2148a02ac05500b2279a02ac67b0096038c340803b22b2120402a8cf501ee0b6c0af87790c3d016602b80e300b202dc05480cb09fa027a02cc98501c627e431b81c50502148c57040558cf6012c07186810076456424080f71b1a07ec08f83f30c3d00f627d8b468023) (ReplayFast.packedGroup 4 0x10b43434003801e006c06d80090c4e18bc719849300860084001850708b214449728005017203140a7800701fa05cc3438203085a4434008815d014e01cc2f085708007003c00d80db0012189c3178e330086008429984810032176460480028033002402180210a6616dc315801b0c4e036c59f8001130618dc240800f001603f4343850d0b7e048a007c01b01b60024313862f1c6618ac021800b0002008400c8533001a050c2db848109fe2cfc876800f026d006624980210a0e116428881b325ca001405c830b022e086c0ec87cf0235005602180090042005428e81d30a6616da00ac0430042127424f81e1004a497c07f8acf00c24514343842d1d290026004800a801b00044f24009800200a4006800909fe004e00c8050801300a400681330a0e3f6400980091f96010c141803f1af5004e014800d0266141c7ec80131afa010c1568fdc801b00a428380010036036c4f284ff001a0024021849d02be00cc31780910ea6163c063816d02190036014801b0002279427f850701b6004c02180390d5202442c087d306fe163c05e80c702da003459f830b22da37a2009c01b000200a44d580db004203a4092849b002613fc0288331009d004e4c1863713560afc28386a9002a1f4c009816d00a20cc48494015a18237e416490b48027))) (q (ReplayFast.packedGroup 3 0x6d4087811d0901001e06d812f040605d40998f98800b002c00d80db000604bc28380010012001400381331fc613fc4f2400797621202002c01b01b6000c01080e90012126c00280010036036c001812f021e03c43948787004203a425c800b075a12d4006400583fe055c01080db025e14940994003801600240008043002a000c24e849f03c2043c002800f2222001c4d580f10e621bc401688e8801f00841948e151d2a037c4888293002d00160218003093a002424f83fb002a006c01080a30f721eec89b8005022a0d7c051804300de010c24e87bb03c2036c0108411023604b405c80df1811001606d82fd01fa) (q (ReplayFast.packedGroup 1 0x3c10181752019003e0848480800f006c000800900060014007872901b604bc4c189ab0016004c24786451d6614e400384270901003e06d812f01e2) (ReplayFast.packedGroup 0 0x1c00d80010012000c00280db001604bc283800d09fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36634 : (runProg 6 (evenMask 217) (s36634,get4 s36634 0) p36634).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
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
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h30 h52 h56 h63 h64 h68 h76 h80 h84 h90 h93 h100 h106 h107 h109 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36634 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,(R Z7544 u52 52),(R u1 Z5 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5178 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6160,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u56 Z2881 56),(R Z6886 u80 80),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z268,(R (R Z4390 u93 93) u109 109),(R Z7759 u28 28),Z268⟩,⟨(R u7 Z1141 7),(R (R Z5392 u90 90) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2077 u100 100) u120 120),Z6436,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u126 Z3201 126),Z7046,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4941 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1391,(R Z5593 u100 100),Z1391,Z1391⟩,⟨(R u63 Z2415 63),(R Z6717 u68 68),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3489,Z7179,Z3489,Z3489⟩⟩,⟨⟨Z683,(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),Z683,Z683⟩,⟨(R u65 Z1692 65),(R Z5874 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2642,(R (R Z6792 u68 68) u80 80),Z2642,Z2642⟩,⟨Z3689,(R Z7354 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4107 u117 117),(R (R Z7595 u28 28) u52 52),(R u65 Z26 65)⟩,⟨(R Z966 u84 84),(R Z5222 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1951,Z6232,Z1951,Z1951⟩,⟨(R u121 Z2956 121),Z6906,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4499 u100 100) u117 117),(R Z7810 u52 52),(R u7 Z304 7)⟩,⟨Z1182,(R Z5443 u100 100),Z1182,Z1182⟩,⟨(R (R u106 Z2186 106) u122 122),Z6508,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3318,(R Z7066 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u12 Z500 12),Z4986,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5654 u100 100) u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2477 u64 64),(R Z6739 u68 68),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3545,(R Z7201 u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u106 Z1746 106),(R Z5964 u68 68),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2694,(R (R Z6819 u28 28) u68 68),Z2694,Z2694⟩,⟨Z3758,(R (R Z7424 u28 28) u80 80),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4154 u20 20) u84 84) u107 107),(R (R Z7695 u28 28) u52 52),(R u1 Z43 1)⟩,⟨Z1076,Z5266,Z1076,Z1076⟩,⟨(R u7 Z1981 7),(R Z6300 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),(R Z6957 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4621 u109 109),(R Z7846 u52 52),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),(R Z5483 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2250,Z6584,Z2250,Z2250⟩,⟨Z3353,(R Z7097 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z5025 u107 107) u117 117),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5698 u100 100) u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u121 Z2535 121),(R Z6756 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3594,(R Z7248 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z774,(R (R Z5122 u20 20) u84 84),Z774,Z774⟩,⟨Z1791,(R (R Z6021 u52 52) u68 68),Z1791,Z1791⟩,⟨(R u62 (R u56 Z2774 56) 62),(R (R Z6844 u28 28) u68 68),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3808,(R Z7457 u80 80),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4221 u109 109),(R Z7738 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1115,(R (R (R Z5332 u90 90) u93 93) u109 109),Z1115,Z1115⟩,⟨(R u71 Z2019 71),(R Z6364 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3105,(R (R Z6999 u28 28) u52 52),Z3105,Z3105⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4909 u20 20) u84 84) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1369,(R Z5536 u93 93),Z1369,Z1369⟩,⟨(R Z2318 u61 61),Z6664,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3430,Z7152,Z3430,Z3430⟩⟩,⟨⟨Z626,(R (R Z5060 u20 20) u84 84),Z626,Z626⟩,⟨Z1650,(R Z5748 u117 117),Z1650,Z1650⟩,⟨Z2605,(R Z6774 u68 68),Z2605,Z2605⟩,⟨Z3641,Z7275,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5146 u20 20) u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1839 u52 52),Z6084,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u63 (R u56 Z2827 56) 63),(R Z6866 u68 68),(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3860,(R Z7485 u80 80),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3886,Z7561,(R u1 Z13 1)⟩,⟨(R Z915 u90 90),(R (R Z5185 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1926,Z6180,Z1926,Z1926⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z6891 u28 28),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨Z287,(R (R Z4405 u93 93) u117 117),(R (R Z7764 u28 28) u52 52),Z287⟩,⟨(R u7 Z1148 7),(R Z5406 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6452,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u63 Z3228 63),Z7050,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u65 Z428 65),Z4955,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5602,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z6724 u68 68),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3500,Z7185,Z3500,Z3500⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u65 Z1700 65),Z5898,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,(R Z6802 u68 68),Z2646,Z2646⟩,⟨Z3718,Z7367,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4122 u20 20) u84 84),Z7627,(R u65 Z31 65)⟩,⟨Z1025,(R Z5233 u93 93),Z1025,Z1025⟩,⟨Z1957,Z6248,Z1957,Z1957⟩,⟨(R u121 Z2960 121),Z6923,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4524 u109 109),(R Z7821 u52 52),(R u7 Z315 7)⟩,⟨(R Z1203 u20 20),(R (R Z5450 u100 100) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2196,(R Z6528 u52 52),Z2196,Z2196⟩,⟨Z3322,(R (R Z7072 u28 28) u80 80),Z3322,Z3322⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4993 u100 100) u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 Z1546 126),(R Z5661 u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2486,(R Z6743 u68 68),Z2486,Z2486⟩,⟨Z3563,Z7211,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z5107 u20 20) u84 84) u93 93) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u106 Z1758 106),(R Z5980 u68 68),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R Z6827 u52 52) u68 68),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3763,(R Z7437 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4171 u20 20) u84 84),Z7708,(R u65 Z68 65)⟩,⟨Z1083,(R Z5283 u107 107),Z1083,Z1083⟩,⟨(R u7 Z1990 7),(R Z6316 u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),Z6976,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4635 u109 109) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5499 u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u12 Z2260 12),Z6600,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3376,Z7112,Z3376,Z3376⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z5031 u109 109),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5720 u107 107),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 Z2548 121),(R Z6760 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3610,(R Z7253 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z811,(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),Z811,Z811⟩,⟨(R (R Z1816 u100 100) u107 107),Z6032,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6850 u68 68),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3827,(R Z7464 u80 80),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4260 u90 90) u93 93),(R Z7743 u28 28),(R Z164 u20 20)⟩,⟨Z1121,(R Z5346 u90 90),Z1121,Z1121⟩,⟨Z2024,Z6384,Z2024,Z2024⟩,⟨Z3116,Z7017,Z3116,Z3116⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R (R Z4914 u20 20) u84 84),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨Z1374,(R (R (R Z5551 u93 93) u107 107) u109 109),Z1374,Z1374⟩,⟨(R u62 Z2351 62),Z6680,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3443,(R Z7156 u52 52),Z3443,Z3443⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z5065 u20 20) u84 84) u109 109),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R Z1656 u80 80),(R (R Z5798 u107 107) u117 117),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2611 u122 122),(R (R Z6779 u68 68) u80 80),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3649,Z7284,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1874,Z6108,Z1874,Z1874⟩,⟨(R u63 (R u56 Z2833 56) 63),(R Z6871 u68 68),(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,⟨Z3864,(R Z7502 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4056,(R Z7578 u28 28),(R u1 Z18 1)⟩,⟨(R Z938 u20 20),(R (R Z5196 u90 90) u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1933,(R Z6196 u28 28),Z1933,Z1933⟩,⟨(R u57 Z2939 57),Z6896,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z291,Z4426,Z7791,Z291⟩,⟨(R u71 Z1163 71),(R Z5425 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6468,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7056,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z443 12),(R Z4962 u117 117),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5617 u107 107) u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z6731 u68 68),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3506,(R (R Z7192 u28 28) u80 80),Z3506,Z3506⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R (R Z5090 u20 20) u84 84) u100 100),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1706,Z5918,Z1706,Z1706⟩,⟨Z2655,(R (R Z6808 u28 28) u68 68),Z2655,Z2655⟩,⟨Z3733,(R Z7390 u52 52),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4129 u20 20) u84 84),(R Z7641 u52 52),Z35⟩,⟨Z1044,(R (R Z5249 u100 100) u107 107),Z1044,Z1044⟩,⟨Z1966,Z6264,Z1966,Z1966⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z6936 u28 28) u80 80),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z319 71),Z4548,Z7827,(R u71 Z319 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5458,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2207,(R Z6548 u28 28),Z2207,Z2207⟩,⟨Z3328,(R Z7077 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z545 u107 107),(R Z5003 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u63 Z1557 63),(R (R Z5678 u100 100) u107 107),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2502 u80 80) u110 110),(R Z6747 u68 68),(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,⟨Z3569,Z7220,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1768,(R Z5996 u68 68),Z1768,Z1768⟩,⟨Z2732,(R Z6835 u68 68),Z2732,Z2732⟩,⟨Z3780,(R (R Z7445 u28 28) u80 80),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4191 u90 90),(R Z7716 u52 52),(R Z87 u68 68)⟩,⟨Z1103,(R Z5294 u117 117),Z1103,Z1103⟩,⟨(R u7 Z1996 7),(R Z6329 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3048 121),Z6986,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4679 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1341,(R (R Z5513 u93 93) u109 109),Z1341,Z1341⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6628,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3384,(R Z7132 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z609,Z5037,Z609,Z609⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5726 u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2582 u52 52),(R (R Z6764 u68 68) u80 80),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3616,Z7262,Z3616,Z3616⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R (R Z5134 u20 20) u84 84) u100 100) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1822,Z6048,Z1822,Z1822⟩,⟨(R u62 Z2790 62),(R Z6856 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3832,(R Z7470 u80 80),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4278 u90 90) u107 107),(R Z7748 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1126,(R (R Z5365 u90 90) u109 109),Z1126,Z1126⟩,⟨(R u56 Z2036 56),Z6408,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R Z3120 u122 122),Z7037,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4919 u20 20) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1378,(R (R Z5559 u93 93) u109 109),Z1378,Z1378⟩,⟨(R u62 Z2364 62),Z6700,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3456,Z7163,Z3456,Z3456⟩⟩,⟨⟨Z654,(R (R (R Z5069 u20 20) u84 84) u117 117),Z654,Z654⟩,⟨(R u1 Z1663 1),(R (R Z5819 u109 109) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2629,(R (R Z6784 u68 68) u80 80),Z2629,Z2629⟩,⟨Z3661,Z7289,Z3661,Z3661⟩⟩,⟨⟨Z871,(R (R (R Z5166 u20 20) u84 84) u109 109),Z871,Z871⟩,⟨Z1888,Z6128,Z1888,Z1888⟩,⟨(R u63 Z2839 63),(R (R Z6876 u52 52) u68 68),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3874,(R Z7512 u28 28),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4086 u107 107),(R Z7591 u28 28),(R u65 Z22 65)⟩,⟨Z943,Z5211,Z943,Z943⟩,⟨Z1945,Z6212,Z1945,Z1945⟩,⟨(R u57 Z2947 57),Z6900,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z295,(R (R Z4478 u100 100) u107 107),(R Z7801 u52 52),Z295⟩,⟨(R u71 Z1171 71),(R Z5431 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u106 Z2171 106),(R Z6488 u52 52),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u126 Z3303 126),Z7061,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4977 u93 93),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1461,Z5632,Z1461,Z1461⟩,⟨Z2461,(R Z6735 u68 68),Z2461,Z2461⟩,⟨Z3524,(R Z7197 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5095 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1734 u42 42),Z5950,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2661,(R Z6814 u68 68),Z2661,Z2661⟩,⟨Z3739,(R (R Z7409 u52 52) u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4139 u20 20) u84 84),(R Z7688 u28 28),(R u1 Z39 1)⟩,⟨(R Z1072 u117 117),(R Z5260 u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1974 u110 110),Z6284,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3018,(R Z6941 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z324 71),(R Z4598 u107 107),(R Z7835 u52 52),(R u71 Z324 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5477 u107 107) u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2242,(R Z6568 u28 28),Z2242,Z2242⟩,⟨Z3337,Z7084,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z551 12),Z5010,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1574,(R Z5687 u100 100),Z1574,Z1574⟩,⟨Z2507,(R Z6751 u68 68),Z2507,Z2507⟩,⟨Z3575,Z7240,Z3575,Z3575⟩⟩,⟨⟨Z762,(R (R (R Z5118 u20 20) u84 84) u107 107),Z762,Z762⟩,⟨Z1779,(R Z6012 u68 68),Z1779,Z1779⟩,⟨(R Z2741 u61 61),(R (R Z6840 u28 28) u68 68),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3801,(R (R Z7449 u28 28) u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4204,(R Z7734 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1109,(R Z5316 u90 90),Z1109,Z1109⟩,⟨(R u71 Z2012 71),(R Z6348 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6994 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1363 u28 28),(R (R Z5521 u93 93) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2308,Z6644,Z2308,Z2308⟩,⟨Z3390,Z7142,Z3390,Z3390⟩⟩,⟨⟨Z620,(R Z5047 u117 117),Z620,Z620⟩,⟨Z1637,Z5736,Z1637,Z1637⟩,⟨Z2592,(R (R Z6769 u28 28) u68 68),Z2592,Z2592⟩,⟨Z3620,Z7269,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5141 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1829,Z6068,Z1829,Z1829⟩,⟨(R u126 Z2818 126),(R (R Z6861 u52 52) u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3840,(R Z7480 u80 80),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4315 u93 93),(R (R Z7752 u28 28) u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2047 56),Z6420,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z7042,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4933 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1386,(R (R Z5577 u93 93) u117 117),Z1386,Z1386⟩,⟨Z2402,(R Z6713 u68 68),Z2402,Z2402⟩,⟨Z3471,(R Z7168 u52 52),Z3471,Z3471⟩⟩,⟨⟨Z663,(R (R (R Z5075 u20 20) u84 84) u90 90),Z663,Z663⟩,⟨(R u1 Z1675 1),(R (R Z5833 u109 109) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2633,(R (R Z6788 u68 68) u80 80),Z2633,Z2633⟩,⟨Z3670,(R Z7302 u80 80),Z3670,Z3670⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5172 u20 20) u84 84),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1897,Z6144,Z1897,Z1897⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R Z6881 u52 52) u68 68),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z3878,(R Z7523 u28 28),Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3883,(R Z7550 u52 52),(R u1 Z6 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5179 u20 20) u84 84) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6168,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u56 Z2882 56),Z6888,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z269,(R (R Z4391 u93 93) u109 109),(R Z7760 u28 28),Z269⟩,⟨(R u7 Z1143 7),(R (R Z5395 u90 90) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2078 u100 100),Z6440,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 Z3203 126),Z7047,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4944 u90 90) u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1392,(R (R Z5594 u100 100) u117 117),Z1392,Z1392⟩,⟨(R u63 Z2417 63),(R Z6719 u68 68),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3491,Z7180,Z3491,Z3491⟩⟩,⟨⟨Z684,(R (R (R Z5081 u20 20) u84 84) u90 90),Z684,Z684⟩,⟨(R u65 Z1694 65),Z5878,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2643,(R Z6794 u68 68),Z2643,Z2643⟩,⟨Z3690,(R Z7355 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4108 u117 117),(R Z7596 u28 28),(R u65 Z27 65)⟩,⟨(R Z968 u84 84),(R (R Z5223 u93 93) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1953,(R Z6236 u80 80),Z1953,Z1953⟩,⟨(R u121 Z2957 121),Z6909,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4518 u107 107),Z7812,(R u7 Z305 7)⟩,⟨(R u56 Z1197 56),(R (R Z5445 u100 100) u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6512,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3319,(R Z7068 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u12 Z503 12),(R Z4987 u117 117),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5655 u100 100) u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2479 u64 64),(R Z6740 u68 68),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3546,Z7203,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z5103 u20 20) u84 84) u93 93) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u106 Z1755 106),(R Z5968 u68 68),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6822 u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3759,(R Z7427 u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4162 u20 20) u84 84),(R Z7696 u28 28),(R u1 Z45 1)⟩,⟨Z1077,(R Z5278 u107 107),Z1077,Z1077⟩,⟨(R u7 Z1984 7),(R Z6304 u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6961 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4623 u109 109),(R Z7848 u52 52),(R u71 Z329 71)⟩,⟨(R u121 Z1276 121),(R (R Z5484 u109 109) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2251 12),Z6589,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3372,Z7102,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z561 12),(R Z5027 u107 107),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5703 u100 100) u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u121 Z2541 121),(R Z6757 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3595,(R Z7249 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u12 Z775 12),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z6024 u52 52) u68 68),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u62 Z2777 62),(R (R Z6845 u28 28) u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3809,(R (R Z7459 u52 52) u80 80),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4223 u109 109),(R Z7740 u28 28),(R u12 Z152 12)⟩,⟨Z1116,(R (R Z5338 u90 90) u93 93),Z1116,Z1116⟩,⟨(R u71 Z2021 71),Z6368,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3107,(R Z7000 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4910 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1370,(R Z5537 u93 93),Z1370,Z1370⟩,⟨(R Z2319 u61 61),(R Z6668 u52 52),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3433,Z7153,Z3433,Z3433⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5061 u20 20) u84 84) u100 100),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1653 u80 80),(R (R Z5790 u107 107) u109 109),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2607 u122 122),(R Z6775 u68 68),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3642,(R Z7276 u52 52),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1844 u52 52),Z6092,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u56 Z2828 56),(R (R Z6867 u52 52) u68 68),(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3861,(R (R Z7486 u52 52) u80 80),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3903 u20 20) u84 84),(R Z7562 u52 52),(R u1 Z15 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5188 u20 20) u84 84) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1927,Z6184,Z1927,Z1927⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),Z6892,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨Z288,(R (R Z4407 u93 93) u117 117),(R Z7765 u28 28),Z288⟩,⟨(R u7 Z1149 7),(R Z5418 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z6456 u28 28),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u63 Z3229 63),(R Z7051 u52 52),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4958 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5603,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z6726 u68 68),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3501,(R Z7188 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R (R Z5086 u20 20) u84 84) u90 90),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u65 Z1701 65),Z5902,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2647,(R (R Z6804 u52 52) u68 68),Z2647,Z2647⟩,⟨Z3719,(R Z7375 u52 52),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4123 u20 20) u84 84),(R Z7628 u52 52),(R u65 Z32 65)⟩,⟨Z1032,(R Z5239 u109 109),Z1032,Z1032⟩,⟨Z1960,Z6252,Z1960,Z1960⟩,⟨(R u121 Z2961 121),Z6926,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4528,Z7823,(R u7 Z316 7)⟩,⟨Z1210,(R Z5455 u107 107),Z1210,Z1210⟩,⟨Z2198,Z6532,Z2198,Z2198⟩,⟨Z3324,(R Z7073 u80 80),Z3324,Z3324⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4994 u100 100) u109 109),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5673 u100 100) u107 107),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2488,(R Z6744 u68 68),Z2488,Z2488⟩,⟨Z3564,(R Z7213 u52 52),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1761 u100 100),(R Z5984 u68 68),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2722,(R (R Z6829 u28 28) u68 68),Z2722,Z2722⟩,⟨Z3775,(R Z7440 u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4181 u20 20) u84 84),Z7713,(R u65 Z69 65)⟩,⟨Z1088,(R Z5285 u109 109),Z1088,Z1088⟩,⟨(R u7 Z1992 7),(R Z6320 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),(R Z6980 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4636 u109 109) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5509 u93 93) u100 100),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u12 Z2261 12),Z6604,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3378,Z7113,Z3378,Z3378⟩⟩,⟨⟨Z599,(R (R Z5032 u109 109) u117 117),Z599,Z599⟩,⟨Z1606,(R (R Z5721 u107 107) u117 117),Z1606,Z1606⟩,⟨Z2560,(R Z6761 u68 68),Z2560,Z2560⟩,⟨Z3611,(R (R Z7255 u28 28) u52 52),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z5130 u20 20) u84 84) u100 100) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1817 u107 107),Z6036,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6851 u68 68),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3828,(R Z7465 u80 80),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z194,(R Z4263 u90 90),(R Z7744 u28 28),Z194⟩,⟨Z1123,(R (R Z5352 u90 90) u100 100),Z1123,Z1123⟩,⟨Z2030,Z6392,Z2030,Z2030⟩,⟨Z3117,Z7018,Z3117,Z3117⟩⟩,⟨⟨Z387,(R (R Z4915 u20 20) u84 84),Z387,Z387⟩,⟨Z1375,(R (R Z5552 u93 93) u107 107),Z1375,Z1375⟩,⟨(R u62 Z2356 62),(R Z6684 u52 52),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3446,Z7158,Z3446,Z3446⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z5066 u20 20) u84 84),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R Z1657 u80 80),(R Z5800 u107 107),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2612 u122 122),(R (R Z6780 u68 68) u80 80),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3651,(R Z7285 u52 52),Z3651,Z3651⟩⟩,⟨⟨Z859,(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),Z859,Z859⟩,⟨Z1876,(R Z6112 u80 80),Z1876,Z1876⟩,⟨(R u63 (R u56 Z2834 56) 63),(R (R Z6872 u52 52) u68 68),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,⟨Z3866,Z7503,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4067 u93 93),(R Z7588 u28 28),(R u65 Z19 65)⟩,⟨(R Z940 u20 20),(R Z5197 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1935,Z6200,Z1935,Z1935⟩,⟨(R u57 Z2940 57),Z6897,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z292,(R Z4434 u107 107),(R Z7794 u52 52),Z292⟩,⟨(R u71 Z1165 71),(R Z5426 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6472,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7057,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4968 u93 93),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5620 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2454,(R Z6732 u68 68),Z2454,Z2454⟩,⟨Z3519,(R Z7193 u80 80),Z3519,Z3519⟩⟩,⟨⟨Z705,(R (R Z5091 u20 20) u84 84),Z705,Z705⟩,⟨Z1712,Z5926,Z1712,Z1712⟩,⟨Z2658,(R Z6810 u68 68),Z2658,Z2658⟩,⟨Z3735,(R Z7393 u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4131 u20 20) u84 84),(R Z7645 u28 28),(R u1 Z36 1)⟩,⟨Z1046,(R Z5251 u100 100),Z1046,Z1046⟩,⟨Z1969,Z6268,Z1969,Z1969⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6937 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4590 u107 107) u109 109),(R Z7828 u52 52),(R u71 Z320 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5460 u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2209,(R Z6552 u28 28),Z2209,Z2209⟩,⟨Z3331,(R Z7078 u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u12 Z547 12),Z5006,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u63 Z1560 63),(R (R Z5682 u100 100) u109 109),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z6748 u68 68),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3570,Z7223,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1770,(R Z6000 u68 68),Z1770,Z1770⟩,⟨Z2735,(R Z6836 u68 68),Z2735,Z2735⟩,⟨Z3784,(R (R Z7446 u28 28) u80 80),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z88,(R Z4192 u90 90),Z7723,Z88⟩,⟨Z1105,Z5296,Z1105,Z1105⟩,⟨(R u7 Z1997 7),(R Z6332 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),(R Z6990 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4686,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1355,(R Z5514 u93 93),Z1355,Z1355⟩,⟨Z2297,Z6632,Z2297,Z2297⟩,⟨Z3385,(R Z7133 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z612,(R Z5038 u117 117),Z612,Z612⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5727 u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2584 u52 52),(R Z6766 u68 68),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3617,Z7265,Z3617,Z3617⟩⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1823,Z6052,Z1823,Z1823⟩,⟨(R u62 Z2792 62),(R Z6858 u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3833,(R Z7471 u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4279 u90 90) u107 107),(R Z7749 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1127,(R Z5366 u90 90),Z1127,Z1127⟩,⟨Z2041,(R Z6409 u28 28),Z2041,Z2041⟩,⟨(R Z3121 u122 122),(R Z7038 u80 80),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4925 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1379,(R (R Z5560 u93 93) u109 109),Z1379,Z1379⟩,⟨(R u62 Z2368 62),Z6705,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3458,Z7164,Z3458,Z3458⟩⟩,⟨⟨Z656,(R (R Z5071 u20 20) u84 84),Z656,Z656⟩,⟨(R u1 Z1666 1),(R (R Z5824 u109 109) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2630,(R (R Z6785 u68 68) u80 80),Z2630,Z2630⟩,⟨Z3663,(R Z7290 u52 52),Z3663,Z3663⟩⟩,⟨⟨Z873,(R (R (R Z5167 u20 20) u84 84) u109 109),Z873,Z873⟩,⟨Z1893,(R Z6132 u28 28),Z1893,Z1893⟩,⟨(R u63 Z2840 63),(R Z6878 u68 68),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3875,Z7513,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4091 u109 109),(R Z7592 u28 28),(R u65 Z23 65)⟩,⟨Z958,Z5216,Z958,Z958⟩,⟨Z1946,Z6216,Z1946,Z1946⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6902 u80 80),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z296,(R (R Z4480 u100 100) u107 107),Z7804,Z296⟩,⟨(R u71 Z1172 71),(R Z5435 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u106 Z2177 106),Z6492,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u126 Z3306 126),Z7063,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z493,(R Z4979 u100 100),Z493,Z493⟩,⟨Z1464,Z5633,Z1464,Z1464⟩,⟨Z2463,(R Z6736 u68 68),Z2463,Z2463⟩,⟨Z3527,(R Z7198 u80 80),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5096 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1736 u42 42),(R Z5956 u68 68),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2663,(R Z6815 u68 68),Z2663,Z2663⟩,⟨Z3741,(R (R Z7413 u28 28) u80 80),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4142 u20 20) u84 84) u100 100),(R Z7690 u28 28),(R u1 Z40 1)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5262,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1975 u110 110),(R Z6288 u52 52),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6942 u80 80),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4603 u107 107),(R Z7838 u52 52),(R u71 Z325 71)⟩,⟨Z1235,(R Z5479 u107 107),Z1235,Z1235⟩,⟨Z2247,Z6572,Z2247,Z2247⟩,⟨Z3341,Z7090,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z5021 u107 107) u109 109),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1584,(R (R Z5689 u100 100) u117 117),Z1584,Z1584⟩,⟨(R u57 Z2509 57),(R Z6753 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3589,Z7241,Z3589,Z3589⟩⟩,⟨⟨(R u12 Z770 12),(R (R (R Z5119 u20 20) u84 84) u109 109),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1787,(R Z6013 u68 68),Z1787,Z1787⟩,⟨(R Z2743 u61 61),(R (R Z6841 u28 28) u68 68),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3803,(R (R Z7450 u28 28) u80 80),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4210,(R Z7735 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1112,(R (R Z5319 u90 90) u109 109),Z1112,Z1112⟩,⟨(R u71 Z2013 71),Z6352,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6995 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4906 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1364 u28 28),(R (R (R Z5524 u93 93) u100 100) u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2310,(R Z6648 u52 52),Z2310,Z2310⟩,⟨Z3425,(R Z7143 u52 52),Z3425,Z3425⟩⟩,⟨⟨Z621,(R (R (R Z5057 u20 20) u84 84) u90 90),Z621,Z621⟩,⟨Z1639,(R Z5739 u117 117),Z1639,Z1639⟩,⟨Z2598,(R Z6770 u68 68),Z2598,Z2598⟩,⟨Z3632,(R Z7270 u52 52),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5142 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1831,Z6072,Z1831,Z1831⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6863 u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3854,(R (R Z7481 u52 52) u80 80),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4376 u93 93) u100 100),(R Z7753 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5383 u90 90) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2052,Z6424,Z2052,Z2052⟩,⟨(R u126 Z3195 126),(R Z7043 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4935,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1388,(R (R Z5582 u93 93) u117 117),Z1388,Z1388⟩,⟨(R u63 Z2404 63),(R Z6714 u68 68),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3472,(R Z7170 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z667,(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100),Z667,Z667⟩,⟨(R u1 Z1677 1),(R Z5843 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2634 u52 52),(R (R Z6789 u68 68) u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3674,(R Z7303 u80 80),Z3674,Z3674⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5173 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1919 u109 109),Z6148,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z6883 u52 52) u68 68),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z3879,(R Z7524 u28 28),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3884,Z7557,(R u1 Z7 1)⟩,⟨(R Z913 u84 84),(R (R Z5181 u20 20) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1924,Z6172,Z1924,Z1924⟩,⟨(R u56 Z2888 56),Z6889,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z270,(R (R Z4392 u93 93) u109 109),(R (R Z7761 u28 28) u52 52),Z270⟩,⟨(R u7 Z1145 7),(R Z5397 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6444 u52 52),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u126 Z3208 126),Z7048,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4945 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1393,(R Z5599 u107 107),Z1393,Z1393⟩,⟨(R u63 Z2418 63),(R Z6720 u68 68),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3495,Z7181,Z3495,Z3495⟩⟩,⟨⟨Z686,(R (R (R Z5082 u20 20) u84 84) u90 90),Z686,Z686⟩,⟨(R u65 Z1695 65),Z5886,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2644,(R Z6795 u68 68),Z2644,Z2644⟩,⟨Z3696,(R Z7357 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4113,Z7608,(R u65 Z28 65)⟩,⟨Z1023,(R Z5224 u93 93),Z1023,Z1023⟩,⟨Z1954,Z6240,Z1954,Z1954⟩,⟨(R u121 Z2958 121),Z6913,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4521 u109 109),(R Z7813 u52 52),(R u7 Z311 7)⟩,⟨(R u56 Z1198 56),(R (R Z5446 u100 100) u109 109),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6516,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3320,(R Z7069 u80 80),Z3320,Z3320⟩⟩,⟨⟨Z519,Z4989,Z519,Z519⟩,⟨(R u126 Z1541 126),(R Z5658 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2480 u64 64),(R Z6741 u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3548,Z7204,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5104 u20 20) u84 84) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u106 Z1756 106),(R (R Z5972 u68 68) u80 80),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z6823 u68 68),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3760,(R (R Z7434 u28 28) u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4163 u20 20) u84 84),(R Z7703 u52 52),(R u65 Z66 65)⟩,⟨Z1079,(R Z5279 u107 107),Z1079,Z1079⟩,⟨(R u7 Z1986 7),(R Z6308 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6972 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4624 u109 109),(R Z7849 u52 52),(R u71 Z330 71)⟩,⟨(R u121 Z1277 121),Z5492,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u12 Z2252 12),Z6592,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3373,Z7103,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z564 12),(R Z5029 u109 109),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5717 u107 107) u109 109),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u121 Z2542 121),(R Z6758 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3596,(R Z7250 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z5125 u20 20) u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1814 u100 100),(R Z6028 u68 68),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u62 Z2780 62),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3823,(R Z7461 u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4240 u117 117),(R Z7741 u28 28),(R u12 Z156 12)⟩,⟨Z1118,(R Z5341 u90 90),Z1118,Z1118⟩,⟨(R u71 Z2022 71),Z6376,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3114,Z7003,Z3114,Z3114⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1372,(R (R Z5538 u93 93) u117 117),Z1372,Z1372⟩,⟨(R Z2320 u61 61),Z6672,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3437,Z7154,Z3437,Z3437⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z5062 u20 20) u84 84),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1654,(R (R Z5791 u107 107) u109 109),Z1654,Z1654⟩,⟨(R Z2608 u122 122),(R Z6776 u68 68),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3644,Z7279,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,Z6100,Z1871,Z1871⟩,⟨(R u56 Z2829 56),(R Z6869 u68 68),(R u56 Z2829 56),(R u56 Z2829 56)⟩,⟨Z3862,(R (R Z7488 u52 52) u80 80),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3939 u107 107),(R Z7564 u52 52),(R u1 Z16 1)⟩,⟨Z917,(R Z5193 u90 90),Z917,Z917⟩,⟨Z1928,Z6188,Z1928,Z1928⟩,⟨(R u57 Z2933 57),Z6894,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z289,(R (R Z4408 u93 93) u117 117),(R Z7767 u28 28),Z289⟩,⟨(R u71 Z1158 71),(R (R Z5419 u93 93) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,Z6460,Z2083,Z2083⟩,⟨(R u63 Z3230 63),Z7054,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4959,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5604 u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6728 u68 68),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3503,(R Z7189 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R (R Z5088 u20 20) u84 84) u93 93),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u65 Z1703 65),Z5906,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2648,(R Z6806 u68 68),Z2648,Z2648⟩,⟨Z3722,Z7379,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4125 u20 20) u84 84) u90 90),(R Z7633 u28 28),(R u65 Z33 65)⟩,⟨Z1034,(R Z5243 u117 117),Z1034,Z1034⟩,⟨Z1962,(R Z6256 u28 28),Z1962,Z1962⟩,⟨(R u121 Z2962 121),Z6927,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4539 u117 117),Z7824,(R u7 Z317 7)⟩,⟨Z1222,(R Z5456 u109 109),Z1222,Z1222⟩,⟨Z2200,(R Z6536 u28 28),Z2200,Z2200⟩,⟨Z3325,(R Z7074 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4997 u100 100),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1553,(R (R Z5675 u100 100) u107 107),Z1553,Z1553⟩,⟨Z2497,(R Z6745 u68 68),Z2497,Z2497⟩,⟨Z3566,(R Z7217 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,(R Z5988 u68 68),Z1765,Z1765⟩,⟨Z2729,(R Z6831 u68 68),Z2729,Z2729⟩,⟨Z3776,(R (R Z7442 u52 52) u80 80),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4182 u20 20) u84 84),Z7714,(R u65 Z70 65)⟩,⟨(R Z1100 u30 30),(R (R Z5288 u109 109) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1993 7),(R Z6324 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),(R Z6982 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z334,(R Z4643 u109 109),Z334,Z334⟩,⟨(R Z1312 u28 28),(R Z5510 u93 93),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u12 Z2262 12),Z6612,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3380,Z7123,Z3380,Z3380⟩⟩,⟨⟨Z605,(R Z5034 u109 109),Z605,Z605⟩,⟨Z1614,(R Z5723 u107 107),Z1614,Z1614⟩,⟨Z2570,(R (R Z6762 u52 52) u68 68),Z2570,Z2570⟩,⟨Z3613,(R Z7256 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5131 u20 20) u84 84) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1819,Z6040,Z1819,Z1819⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6852 u68 68),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3829,(R (R Z7466 u52 52) u80 80),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4264 u90 90),(R Z7745 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1124,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1124,Z1124⟩,⟨Z2031,Z6400,Z2031,Z2031⟩,⟨(R Z3118 u122 122),Z7027,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4916 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1376,(R (R Z5553 u93 93) u107 107),Z1376,Z1376⟩,⟨(R u62 Z2358 62),Z6688,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3447,Z7160,Z3447,Z3447⟩⟩,⟨⟨Z652,(R (R Z5067 u20 20) u84 84),Z652,Z652⟩,⟨(R Z1658 u80 80),(R Z5817 u109 109),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2613,(R (R Z6782 u68 68) u80 80),Z2613,Z2613⟩,⟨Z3656,Z7287,Z3656,Z3656⟩⟩,⟨⟨Z864,(R (R (R Z5163 u20 20) u84 84) u107 107),Z864,Z864⟩,⟨Z1879,Z6120,Z1879,Z1879⟩,⟨(R u63 Z2836 63),(R Z6874 u68 68),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3868,Z7508,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4068 u93 93),(R Z7589 u28 28),(R u65 Z20 65)⟩,⟨(R Z941 u20 20),(R (R Z5200 u90 90) u109 109),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1936,Z6204,Z1936,Z1936⟩,⟨(R u57 Z2941 57),Z6898,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z293,(R Z4439 u109 109),Z7798,Z293⟩,⟨(R u71 Z1167 71),(R (R Z5427 u93 93) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u106 Z2164 106),Z6476,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7058 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z4971 u93 93) u109 109),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1458,(R Z5626 u109 109),Z1458,Z1458⟩,⟨Z2456,(R (R Z6733 u68 68) u80 80),Z2456,Z2456⟩,⟨Z3521,(R Z7194 u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1715,Z5934,Z1715,Z1715⟩,⟨Z2659,(R Z6811 u68 68),Z2659,Z2659⟩,⟨Z3737,(R (R Z7401 u28 28) u80 80),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4135 u20 20) u84 84) u93 93),(R Z7651 u28 28),(R u1 Z37 1)⟩,⟨Z1047,(R Z5252 u100 100),Z1047,Z1047⟩,⟨(R Z1971 u110 110),Z6272,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6939 u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4594 u107 107),(R Z7830 u52 52),(R u71 Z321 71)⟩,⟨(R Z1232 u120 120),Z5462,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2210,(R Z6556 u28 28),Z2210,Z2210⟩,⟨Z3333,(R Z7079 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u12 Z548 12),Z5007,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u63 Z1566 63),(R (R (R Z5683 u100 100) u109 109) u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2504 u80 80) u110 110),(R (R Z6749 u68 68) u80 80),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3572,Z7227,Z3572,Z3572⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z5115 u20 20) u84 84) u100 100),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1771,(R Z6004 u68 68),Z1771,Z1771⟩,⟨Z2738,(R (R Z6837 u52 52) u68 68),Z2738,Z2738⟩,⟨Z3787,(R (R Z7447 u28 28) u80 80),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4199 u93 93),Z7727,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1106,(R Z5299 u117 117),Z1106,Z1106⟩,⟨(R u71 Z2007 71),(R Z6336 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3071,(R Z6992 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z338 7),(R Z4715 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1358,(R (R Z5517 u93 93) u117 117),Z1358,Z1358⟩,⟨Z2304,Z6636,Z2304,Z2304⟩,⟨Z3386,(R (R Z7135 u28 28) u52 52),Z3386,Z3386⟩⟩,⟨⟨Z615,Z5040,Z615,Z615⟩,⟨Z1633,(R (R Z5728 u109 109) u117 117),Z1633,Z1633⟩,⟨Z2585,(R Z6767 u68 68),Z2585,Z2585⟩,⟨Z3618,Z7267,Z3618,Z3618⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5139 u20 20) u84 84) u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1825,Z6056,Z1825,Z1825⟩,⟨(R u126 Z2815 126),(R Z6859 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3835,(R (R Z7472 u52 52) u80 80),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4283 u90 90) u109 109),(R Z7750 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1128,(R Z5367 u90 90),Z1128,Z1128⟩,⟨(R u56 Z2042 56),(R Z6412 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z3123 u122 122),Z7039,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u1 Z401 1),Z4926,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1381,(R (R Z5561 u93 93) u109 109),Z1381,Z1381⟩,⟨(R Z2370 u42 42),Z6708,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3469,(R Z7165 u52 52),Z3469,Z3469⟩⟩,⟨⟨Z657,(R (R (R Z5073 u20 20) u84 84) u90 90),Z657,Z657⟩,⟨(R u1 Z1672 1),(R Z5826 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2631,(R (R Z6786 u68 68) u80 80),Z2631,Z2631⟩,⟨Z3665,(R (R Z7297 u28 28) u80 80),Z3665,Z3665⟩⟩,⟨⟨Z882,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),Z882,Z882⟩,⟨Z1894,Z6136,Z1894,Z1894⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z6879 u52 52) u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z3876,Z7518,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4092 u109 109),(R Z7593 u28 28),(R u65 Z24 65)⟩,⟨Z961,(R Z5218 u117 117),Z961,Z961⟩,⟨Z1948,Z6220,Z1948,Z1948⟩,⟨(R u121 Z2954 121),Z6903,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z297,(R (R Z4483 u100 100) u109 109),(R Z7806 u52 52),Z297⟩,⟨(R u71 Z1174 71),Z5438,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6500,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7064,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4982 u107 107),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5634 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2472,(R Z6737 u68 68),Z2472,Z2472⟩,⟨Z3531,(R Z7199 u80 80),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5097 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u106 Z1743 106),(R Z5957 u68 68),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2664,(R (R Z6816 u52 52) u68 68),Z2664,Z2664⟩,⟨Z3742,(R Z7416 u80 80),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4145 u20 20) u84 84),(R Z7692 u28 28),(R u1 Z41 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5263,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1976 u110 110),Z6292,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3020 57),(R Z6949 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4607 u107 107) u117 117),Z7843,(R u71 Z326 71)⟩,⟨(R u57 Z1239 57),(R Z5481 u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2248,Z6576,Z2248,Z2248⟩,⟨Z3351,Z7091,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z555 12),(R Z5022 u107 107),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1585,(R Z5691 u100 100),Z1585,Z1585⟩,⟨(R u57 Z2512 57),(R (R Z6754 u28 28) u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3591,Z7244,Z3591,Z3591⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5120 u20 20) u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1788,(R Z6016 u68 68),Z1788,Z1788⟩,⟨(R Z2744 u61 61),(R (R Z6842 u28 28) u68 68),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3805,(R (R (R Z7451 u28 28) u52 52) u80 80),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4218 u107 107),(R Z7736 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1113,(R Z5325 u90 90),Z1113,Z1113⟩,⟨(R u71 Z2016 71),Z6356,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6996 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4907 u20 20) u84 84) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1365 u28 28),(R (R Z5530 u93 93) u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2313,Z6652,Z2313,Z2313⟩,⟨Z3427,Z7145,Z3427,Z3427⟩⟩,⟨⟨Z623,(R (R Z5058 u20 20) u84 84),Z623,Z623⟩,⟨Z1641,Z5741,Z1641,Z1641⟩,⟨Z2599,(R Z6772 u68 68),Z2599,Z2599⟩,⟨Z3633,Z7273,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5143 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1833,Z6076,Z1833,Z1833⟩,⟨Z2825,(R Z6864 u68 68),Z2825,Z2825⟩,⟨Z3858,(R Z7483 u80 80),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z247,(R Z4380 u93 93),(R Z7754 u28 28),Z247⟩,⟨(R u7 Z1137 7),(R (R Z5388 u90 90) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2058,Z6428,Z2058,Z2058⟩,⟨(R u126 Z3197 126),Z7044,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4938 u90 90) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1389,(R Z5587 u100 100),Z1389,Z1389⟩,⟨(R u63 Z2407 63),(R Z6715 u68 68),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3473,(R Z7172 u52 52),Z3473,Z3473⟩⟩,⟨⟨(R Z675 u30 30),(R (R (R Z5077 u20 20) u84 84) u90 90),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u1 Z1678 1),(R Z5858 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2635 u52 52),(R (R Z6790 u68 68) u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3675,(R Z7322 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z897,(R (R (R Z5174 u20 20) u84 84) u117 117),Z897,Z897⟩,⟨(R Z1920 u117 117),Z6149,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6884,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3880,(R Z7526 u28 28),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3885,(R Z7559 u52 52),(R u1 Z11 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5183 u20 20) u84 84) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1925,(R Z6176 u80 80),Z1925,Z1925⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z6890,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨Z271,(R Z4402 u93 93),(R Z7763 u28 28),Z271⟩,⟨(R u7 Z1146 7),(R (R Z5404 u90 90) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2080 u120 120),Z6448,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z7049,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4946 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1427,(R Z5600 u109 109),Z1427,Z1427⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R Z6721 u28 28) u68 68),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3498,Z7184,Z3498,Z3498⟩⟩,⟨⟨Z695,(R (R (R Z5083 u20 20) u84 84) u90 90),Z695,Z695⟩,⟨(R u65 Z1698 65),(R Z5894 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,(R (R Z6796 u28 28) u68 68),Z2645,Z2645⟩,⟨Z3716,(R Z7358 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4121 u20 20) u84 84),Z7623,(R u65 Z29 65)⟩,⟨Z1024,(R (R Z5231 u93 93) u117 117),Z1024,Z1024⟩,⟨Z1956,Z6244,Z1956,Z1956⟩,⟨(R u121 Z2959 121),(R Z6922 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4523 u109 109),(R Z7815 u52 52),(R u7 Z314 7)⟩,⟨(R u56 Z1202 56),(R Z5447 u100 100),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2194,Z6524,Z2194,Z2194⟩,⟨Z3321,(R Z7071 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z531,(R Z4991 u100 100),Z531,Z531⟩,⟨(R u126 Z1542 126),(R (R Z5659 u100 100) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2485,(R Z6742 u68 68),Z2485,Z2485⟩,⟨Z3550,(R Z7205 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1757,(R Z5976 u68 68),Z1757,Z1757⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6826 u68 68),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3762,(R Z7436 u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4167 u20 20) u84 84),Z7705,(R u65 Z67 65)⟩,⟨Z1082,(R (R Z5281 u107 107) u117 117),Z1082,Z1082⟩,⟨(R u7 Z1987 7),(R (R Z6312 u28 28) u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6973,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4627 u109 109),(R Z7851 u52 52),(R u71 Z331 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5495 u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2259,(R Z6596 u52 52),Z2259,Z2259⟩,⟨Z3375,Z7107,Z3375,Z3375⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5030 u109 109),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1604 u127 127),(R Z5718 u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2547 121),(R Z6759 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3609,(R Z7252 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z782,(R (R (R Z5127 u20 20) u84 84) u100 100),Z782,Z782⟩,⟨(R (R Z1815 u100 100) u107 107),Z6029,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u62 Z2781 62),(R (R Z6847 u28 28) u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3826,(R Z7463 u80 80),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4259 u90 90) u93 93),(R Z7742 u28 28),(R u12 Z159 12)⟩,⟨Z1119,(R (R Z5344 u90 90) u109 109),Z1119,Z1119⟩,⟨(R u71 Z2023 71),Z6380,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3115,Z7012,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4913 u20 20) u84 84) u109 109),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1373,(R Z5540 u93 93),Z1373,Z1373⟩,⟨(R Z2321 u61 61),Z6677,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3439,Z7155,Z3439,Z3439⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R (R Z5064 u20 20) u84 84) u107 107),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R Z1655 u80 80),(R (R (R Z5792 u107 107) u109 109) u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2610 u122 122),(R (R Z6777 u52 52) u68 68),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3645,Z7283,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1873,Z6104,Z1873,Z1873⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6870 u68 68),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨Z3863,(R Z7491 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4054,(R Z7568 u28 28),(R u1 Z17 1)⟩,⟨Z932,(R (R Z5194 u90 90) u93 93),Z932,Z932⟩,⟨Z1931,Z6192,Z1931,Z1931⟩,⟨(R u57 Z2936 57),Z6895,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z290,(R Z4415 u93 93),(R (R Z7768 u28 28) u52 52),Z290⟩,⟨(R u71 Z1161 71),(R (R Z5423 u93 93) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),Z6464,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 Z3231 63),Z7055,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z440,Z4960,Z440,Z440⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5606,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z6729 u52 52) u68 68),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3505,(R Z7191 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5089 u20 20) u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1704 65),Z5910,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2649,(R Z6807 u68 68),Z2649,Z2649⟩,⟨Z3724,(R Z7381 u52 52),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4127 u20 20) u84 84) u90 90),Z7634,(R u65 Z34 65)⟩,⟨Z1038,Z5245,Z1038,Z1038⟩,⟨Z1963,Z6260,Z1963,Z1963⟩,⟨(R u121 Z2963 121),Z6928,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4545,(R Z7825 u52 52),(R u71 Z318 71)⟩,⟨(R Z1229 u84 84),Z5457,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2204,(R Z6544 u28 28),Z2204,Z2204⟩,⟨Z3326,(R Z7075 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4998 u100 100) u117 117),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1554,(R (R (R Z5676 u100 100) u107 107) u117 117),Z1554,Z1554⟩,⟨(R Z2501 u110 110),(R (R Z6746 u52 52) u68 68),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3568,Z7219,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1767,(R (R Z5992 u28 28) u68 68),Z1767,Z1767⟩,⟨Z2731,(R Z6832 u68 68),Z2731,Z2731⟩,⟨Z3778,(R (R Z7444 u28 28) u80 80),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4184 u20 20) u84 84),Z7715,(R u65 Z71 65)⟩,⟨(R Z1101 u30 30),(R Z5290 u109 109),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1995 7),(R Z6328 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),Z6983,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4659 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5512 u93 93) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u106 Z2280 106),Z6620,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3382,(R Z7126 u52 52),Z3382,Z3382⟩⟩,⟨⟨Z606,Z5036,Z606,Z606⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5725 u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2581 u52 52),(R Z6763 u68 68),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3615,Z7261,Z3615,Z3615⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5132 u20 20) u84 84) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1820,(R Z6044 u80 80),Z1820,Z1820⟩,⟨(R u62 Z2789 62),(R (R Z6854 u52 52) u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3830,(R Z7469 u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4267 u90 90) u100 100),(R (R Z7746 u28 28) u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1125,(R (R Z5361 u90 90) u100 100),Z1125,Z1125⟩,⟨(R u56 Z2033 56),Z6404,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R Z3119 u122 122),Z7031,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1377,(R (R Z5557 u93 93) u107 107),Z1377,Z1377⟩,⟨(R u62 Z2362 62),Z6697,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3449,(R Z7161 u52 52),Z3449,Z3449⟩⟩,⟨⟨Z653,(R (R Z5068 u20 20) u84 84),Z653,Z653⟩,⟨Z1659,(R Z5818 u109 109),Z1659,Z1659⟩,⟨Z2626,(R (R (R Z6783 u28 28) u68 68) u80 80),Z2626,Z2626⟩,⟨Z3658,(R Z7288 u52 52),Z3658,Z3658⟩⟩,⟨⟨Z869,(R (R (R Z5165 u20 20) u84 84) u109 109),Z869,Z869⟩,⟨Z1885,Z6124,Z1885,Z1885⟩,⟨Z2837,(R Z6875 u68 68),Z2837,Z2837⟩,⟨Z3873,(R Z7510 u52 52),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4071,(R Z7590 u28 28),(R u65 Z21 65)⟩,⟨(R Z942 u20 20),(R Z5206 u90 90),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1937,Z6208,Z1937,Z1937⟩,⟨(R u57 Z2946 57),(R Z6899 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z294,(R Z4455 u117 117),Z7799,Z294⟩,⟨(R u71 Z1169 71),(R Z5429 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u106 Z2166 106),Z6484,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u126 Z3302 126),Z7059,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4973 u93 93),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1459,(R (R Z5628 u109 109) u117 117),Z1459,Z1459⟩,⟨Z2459,(R Z6734 u68 68),Z2459,Z2459⟩,⟨Z3522,(R Z7195 u80 80),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5094 u20 20) u84 84) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1724,Z5942,Z1724,Z1724⟩,⟨Z2660,(R Z6813 u68 68),Z2660,Z2660⟩,⟨Z3738,(R Z7407 u80 80),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4138 u20 20) u84 84),Z7663,(R u1 Z38 1)⟩,⟨Z1049,(R Z5256 u100 100),Z1049,Z1049⟩,⟨(R Z1972 u110 110),Z6276,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6940 u80 80),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4595 u107 107),(R Z7832 u52 52),(R u71 Z322 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5474 u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2212,(R Z6560 u28 28),Z2212,Z2212⟩,⟨Z3335,(R (R Z7080 u52 52) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u12 Z550 12),(R Z5008 u117 117),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u63 Z1568 63),(R (R Z5685 u100 100) u109 109),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z6750 u68 68),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,⟨Z3574,Z7234,Z3574,Z3574⟩⟩,⟨⟨(R u12 Z759 12),(R (R Z5116 u20 20) u84 84),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1773,(R Z6008 u68 68),Z1773,Z1773⟩,⟨(R Z2740 u61 61),(R (R Z6839 u28 28) u68 68),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3789,(R (R Z7448 u28 28) u80 80),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4200 u93 93),(R Z7733 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,(R Z5308 u117 117),Z1108,Z1108⟩,⟨(R u71 Z2010 71),(R Z6340 u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6993 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4904 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1361,(R Z5519 u93 93),Z1361,Z1361⟩,⟨Z2306,Z6640,Z2306,Z2306⟩,⟨Z3388,Z7139,Z3388,Z3388⟩⟩,⟨⟨Z618,(R Z5043 u117 117),Z618,Z618⟩,⟨Z1634,(R Z5734 u117 117),Z1634,Z1634⟩,⟨Z2589,(R Z6768 u68 68),Z2589,Z2589⟩,⟨Z3619,Z7268,Z3619,Z3619⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1827,Z6060,Z1827,Z1827⟩,⟨(R u126 Z2816 126),(R Z6860 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3839,(R Z7479 u80 80),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4307 u90 90),(R Z7751 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,(R Z5368 u90 90),Z1129,Z1129⟩,⟨(R u56 Z2044 56),Z6416,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 Z3191 62),Z7040,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4929 u109 109),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1384,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1384,Z1384⟩,⟨Z2401,(R Z6712 u52 52),Z2401,Z2401⟩,⟨Z3470,Z7167,Z3470,Z3470⟩⟩,⟨⟨Z659,(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),Z659,Z659⟩,⟨(R u1 Z1674 1),(R (R Z5828 u109 109) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2632,(R (R Z6787 u68 68) u80 80),Z2632,Z2632⟩,⟨Z3666,(R Z7298 u80 80),Z3666,Z3666⟩⟩,⟨⟨Z884,(R (R (R Z5170 u20 20) u84 84) u109 109),Z884,Z884⟩,⟨Z1895,Z6140,Z1895,Z1895⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6880 u68 68),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z3877,(R Z7520 u52 52),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4105 u117 117),(R Z7594 u28 28),(R u65 Z25 65)⟩,⟨(R Z964 u84 84),Z5220,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1950,Z6224,Z1950,Z1950⟩,⟨(R u121 Z2955 121),Z6905,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z298,(R Z4486 u100 100),Z7808,Z298⟩,⟨(R u71 Z1175 71),(R Z5439 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6504,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3317,Z7065,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z499 12),Z4985,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5639 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2475 u64 64),(R (R Z6738 u28 28) u68 68),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3534,(R (R Z7200 u52 52) u80 80),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,(R Z5960 u68 68),Z1744,Z1744⟩,⟨Z2665,(R Z6818 u68 68),Z2665,Z2665⟩,⟨Z3756,(R Z7419 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4147 u20 20) u84 84),(R Z7693 u28 28),(R u1 Z42 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5264 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1977,(R Z6296 u80 80),Z1977,Z1977⟩,⟨(R u57 Z3021 57),Z6950,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4614 u107 107),(R Z7844 u52 52),(R u71 Z327 71)⟩,⟨(R u57 Z1242 57),(R Z5482 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u12 Z2249 12),Z6580,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3352,Z7096,Z3352,Z3352⟩⟩,⟨⟨(R u12 Z557 12),(R Z5023 u107 107),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1600 u93 93),(R Z5696 u100 100),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u57 Z2518 57),(R Z6755 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3593,Z7245,Z3593,Z3593⟩⟩,⟨⟨Z773,(R (R Z5121 u20 20) u84 84),Z773,Z773⟩,⟨Z1790,(R Z6020 u68 68),Z1790,Z1790⟩,⟨Z2772,(R (R Z6843 u28 28) u68 68),Z2772,Z2772⟩,⟨Z3806,(R (R Z7452 u28 28) u80 80),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4219 u107 107),(R Z7737 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,(R (R Z5329 u90 90) u93 93),Z1114,Z1114⟩,⟨(R u71 Z2018 71),Z6360,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3104,(R Z6997 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4908 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1368,(R (R Z5534 u93 93) u109 109),Z1368,Z1368⟩,⟨(R Z2316 u61 61),Z6656,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3428,Z7147,Z3428,Z3428⟩⟩,⟨⟨Z625,(R (R (R Z5059 u20 20) u84 84) u93 93),Z625,Z625⟩,⟨Z1643,(R Z5743 u117 117),Z1643,Z1643⟩,⟨Z2602,(R Z6773 u68 68),Z2602,Z2602⟩,⟨Z3635,Z7274,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1836,Z6080,Z1836,Z1836⟩,⟨(R u56 Z2826 56),(R Z6865 u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3859,(R (R Z7484 u52 52) u80 80),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z267,(R (R Z4387 u93 93) u107 107),(R Z7755 u28 28),Z267⟩,⟨(R u7 Z1139 7),(R (R Z5391 u90 90) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2071,Z6432,Z2071,Z2071⟩,⟨(R u126 Z3199 126),Z7045,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4939 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1390,(R (R Z5589 u100 100) u107 107),Z1390,Z1390⟩,⟨(R u63 Z2413 63),(R (R Z6716 u68 68) u80 80),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3488,(R Z7173 u80 80),Z3488,Z3488⟩⟩,⟨⟨(R Z678 u30 30),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u65 Z1689 65),(R Z5864 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2640,(R (R (R Z6791 u52 52) u68 68) u80 80),Z2640,Z2640⟩,⟨Z3677,(R Z7353 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z909,(R (R Z5176 u20 20) u84 84),Z909,Z909⟩,⟨(R (R Z1921 u109 109) u117 117),Z6152,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6885,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3881,(R (R Z7529 u28 28) u52 52),Z3881,Z3881⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36634 ok36634)
