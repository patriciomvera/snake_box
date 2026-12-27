import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s10445 : Store4 := (node (node (node (node (node (lf 548883) (lf 5973401625) (lf 9150620974244193681436) (lf 548883)) (node (lf 6375596055) (lf 66528037642343) (lf 1053962166686400576) (lf 6375596055)) (node (lf 12550840499) (lf 8121139288) (lf 108864402407432) (lf 12550840499)) (node (lf 1663051) (lf 136347495432203) (lf 104464342908960) (lf 1663051))) (node (node (lf 1695889) (lf 51683154018330) (lf 9150638997438796218412) (lf 1695889)) (node (lf 15503646887) (lf 130857655943338) (lf 8855473093253559795784) (lf 15503646887)) (node (lf 136351858475188) (lf 3244303) (lf 891803990382395404) (lf 136351858475188)) (node (lf 5302214727) (lf 1026920777309929496) (lf 111063426596938) (lf 5302214727))) (node (node (lf 46732801155093) (lf 6376071201) (lf 1080962874132316212) (lf 46732801155093)) (node (lf 128655344107691) (lf 1974385) (lf 9150621005030519259220) (lf 128655344107691)) (node (lf 5033746499) (lf 3285391) (lf 999887084514967572) (lf 5033746499)) (node (lf 5436448841) (lf 1026932871938015256) (lf 1071975470918910040) (lf 5436448841))) (node (node (lf 120409073885339) (lf 57181383442468) (lf 9150611981338590085174) (lf 120409073885339)) (node (lf 16040452267) (lf 1859763) (lf 8855491117547673960538) (lf 16040452267)) (node (lf 15436726471) (lf 1053928081825431563) (lf 12348882966) (lf 15436726471)) (node (lf 14698586323) (lf 1053968763756265496) (lf 8191327260602071187536) (lf 14698586323)))) (node (node (node (lf 581639) (lf 5973385241) (lf 94563771875372) (lf 581639)) (node (lf 2214830105) (lf 62129454227529) (lf 1117019159478976576) (lf 2214830105)) (node (lf 12349513906) (lf 966766) (lf 972886377069330440) (lf 12349513906)) (node (lf 129207314784459) (lf 810733698323546136) (lf 828755801064947750) (lf 129207314784459))) (node (node (lf 5435957261) (lf 122060489179290) (lf 8633895980591412068404) (lf 5435957261)) (node (lf 1507494) (lf 7584211047) (lf 9150539935839179931724) (lf 1507494)) (node (lf 32438948806682) (lf 3162391) (lf 891806189405683724) (lf 32438948806682)) (node (lf 7449862223) (lf 1116994970222805016) (lf 12752191592) (lf 7449862223))) (node (node (lf 84022336846697872777953286) (lf 6308954144) (lf 100061330014262) (lf 84022336846697872777953286)) (node (lf 1417386) (lf 62129789599792) (lf 1035947767908483158) (lf 1417386)) (node (lf 1745097) (lf 3219847) (lf 12752191508) (lf 1745097)) (node (lf 132505178579145) (lf 1117009263874179096) (lf 936857586895552582) (lf 132505178579145))) (node (node (lf 15944730714125) (lf 1892455) (lf 1116994970223034426) (lf 15944730714125)) (node (lf 62126769446957) (lf 991351) (lf 9150666049822886068324) (lf 62126769446957)) (node (lf 44535120453641) (lf 1080958476085461003) (lf 122058542137366) (lf 44535120453641)) (node (lf 5906276372) (lf 1117021358502264856) (lf 5906276372) (lf 5906276372)))) (node (node (node (lf 106507) (lf 66526426767385) (lf 9150539918246993887276) (lf 106507)) (node (lf 1319068) (lf 61030076604459) (lf 1026930672914841672) (lf 1319068)) (node (lf 64874877435942) (lf 2031856) (lf 999913472794427400) (lf 64874877435942)) (node (lf 1679437) (lf 94563771711512) (lf 891813892429758502) (lf 1679437))) (node (node (lf 11879587985) (lf 778331) (lf 1116991671687970868) (lf 11879587985)) (node (lf 58827831877675) (lf 7449927727) (lf 8486484170782192386124) (lf 58827831877675)) (node (lf 104466155389082) (lf 3277083) (lf 909835981346619404) (lf 104466155389082)) (node (lf 16040730831) (lf 128649974513688) (lf 999907981276201030) (lf 16040730831))) (node (node (lf 18143619768329) (lf 6913040483) (lf 9150485880549023481910) (lf 18143619768329)) (node (lf 3288719399) (lf 811091) (lf 1053967664244621398) (lf 3288719399)) (node (lf 1876181) (lf 136347495104519) (lf 118760007204884) (lf 1876181)) (node (lf 941365585509941392) (lf 128649974693912) (lf 999913479236993104) (lf 941365585509941392))) (node (node (lf 10738704538) (lf 61029808136231) (lf 116554004594752) (lf 10738704538)) (node (lf 16174686381) (lf 974935) (lf 101165807435784) (lf 16174686381)) (node (lf 57730333810761) (lf 102260353220619) (lf 104465953980448) (lf 57730333810761)) (node (lf 48934106488855) (lf 85767678853148) (lf 48934106488855) (lf 48934106488855)))) (node (node (node (lf 42334217805837) (lf 136354006204616) (lf 1116987273641639980) (lf 42334217805837)) (node (lf 55528894341157) (lf 131407411765419) (lf 1117002666804428872) (lf 55528894341157)) (node (lf 1107989974287311014) (lf 3227913) (lf 101165404733452) (lf 1107989974287311014)) (node (lf 14027432139) (lf 98961818288152) (lf 999900283486847014) (lf 14027432139))) (node (node (lf 1812111379) (lf 14967062734) (lf 9150485879449511854132) (lf 1812111379)) (node (lf 129205167055019) (lf 132507192090799) (lf 1117009263874195540) (lf 129205167055019)) (node (lf 12819284142) (lf 3162439) (lf 130849266532364) (lf 12819284142)) (node (lf 14966972615) (lf 109956934729752) (lf 999913478834339920) (lf 14966972615))) (node (node (lf 48930482233365) (lf 15772459235) (lf 8634031089679745056822) (lf 48930482233365)) (node (lf 11879702695) (lf 2023651) (lf 1117024657037197398) (lf 11879702695)) (node (lf 98531217821735768226848774) (lf 85766202163211) (lf 12752191510) (lf 98531217821735768226848774)) (node (lf 1728595) (lf 1080983764853276696) (lf 8191291226307494019142) (lf 1728595))) (node (node (lf 2214846491) (lf 1108016365720617126) (lf 128649974693952) (lf 2214846491)) (node (lf 3691421747) (lf 16712130743) (lf 114361557975048) (lf 3691421747)) (node (lf 14027399367) (lf 5771886603) (lf 1071957877122252832) (lf 14027399367)) (node (lf 5973401685) (lf 9150503880653881835548) (lf 5973401685) (lf 5973401685))))) (node (node (node (node (lf 73735) (lf 66526426882073) (lf 810742496698466348) (lf 73735)) (node (lf 1318945) (lf 62129454243913) (lf 1080983764853276736) (lf 1318945)) (node (lf 12550856883) (lf 16711884985) (lf 114361960628232) (lf 12550856883)) (node (lf 58829979623499) (lf 1080976068271767563) (lf 936836690403262496) (lf 58829979623499))) (node (node (lf 1695919) (lf 122610245001371) (lf 819754092523339828) (lf 1695919)) (node (lf 126456052433063) (lf 129207784521898) (lf 9150620998433449492552) (lf 126456052433063)) (node (lf 3959832618) (lf 3260687) (lf 909818389160312844) (lf 3959832618)) (node (lf 6375989323) (lf 1035927976698888216) (lf 114361961480272) (lf 6375989323))) (node (node (lf 46732801187861) (lf 6376005665) (lf 1116991671688151092) (lf 46732801187861)) (node (lf 26941055131685) (lf 62129856913489) (lf 8855491114249139077204) (lf 26941055131685)) (node (lf 14295867593) (lf 3309935) (lf 87967909806100) (lf 14295867593)) (node (lf 62127843418185) (lf 1080976068271767576) (lf 122058139566174) (lf 62127843418185))) (node (node (lf 12483526811) (lf 6778798116) (lf 9150620988537844842550) (lf 12483526811)) (node (lf 12819226791) (lf 1728691) (lf 8855473108646722584676) (lf 12819226791)) (node (lf 1646665) (lf 1080949679992307723) (lf 130854232637462) (lf 1646665)) (node (lf 5906276434) (lf 1080990361923141656) (lf 972891875701358672) (lf 5906276434)))) (node (node (node (lf 1188963496839159814) (lf 8120901705) (lf 981879282807078956) (lf 1188963496839159814)) (node (lf 4362346525) (lf 66527500738633) (lf 1117021358502264896) (lf 4362346525)) (node (lf 1482930) (lf 966750) (lf 999907975236206600) (lf 1482930)) (node (lf 129207314800843) (lf 1026906483658555416) (lf 828759099599880230) (lf 129207314800843))) (node (node (lf 2214731785) (lf 120410617757850) (lf 8855256909476329340980) (lf 2214731785)) (node (lf 12349472934) (lf 7449960551) (lf 1026932871938097228) (lf 12349472934)) (node (lf 105015911211163) (lf 3227927) (lf 999892582073188364) (lf 105015911211163)) (node (lf 14027448523) (lf 5771886616) (lf 130854635896942) (lf 14027448523))) (node (node (lf 84023517438318590189256710) (lf 6308888608) (lf 1026920777310011446) (lf 84023517438318590189256710)) (node (lf 1441965) (lf 62129386946608) (lf 1080983764853276758) (lf 1441965)) (node (lf 15369674957) (lf 102258473893899) (lf 114361557975060) (lf 15369674957)) (node (lf 132505178579089) (lf 119852807929880) (lf 972886383914582086) (lf 132505178579089))) (node (node (lf 18143888187405) (lf 61029942616135) (lf 112155958018112) (lf 18143888187405)) (node (lf 62126769446929) (lf 8121147479) (lf 9150666050922397696102) (lf 62126769446929)) (node (lf 57730333745223) (lf 98960341893131) (lf 12751536150) (lf 57730333745223)) (node (lf 14497259730) (lf 810733699129049116) (lf 14497259730) (lf 14497259730)))) (node (node (node (lf 221195) (lf 136903762026697) (lf 981879282807259180) (lf 221195)) (node (lf 1319056) (lf 60480320979018) (lf 1035937872303800392) (lf 1319056)) (node (lf 64874877435926) (lf 3318163) (lf 114356189265928) (lf 64874877435926)) (node (lf 44535388921869) (lf 981879282806915096) (lf 909828290939273254) (lf 44535388921869))) (node (node (lf 14027071633) (lf 778327) (lf 7527172400960118521908) (lf 14027071633)) (node (lf 90068884478223274941366282) (lf 110620845065368920025317422) (lf 8634058123372137234508) (lf 90068884478223274941366282)) (node (lf 102816283967642) (lf 3309863) (lf 108858631045132) (lf 102816283967642)) (node (lf 13893198023) (lf 131948912050200) (lf 108864000032838) (lf 13893198023))) (node (node (lf 48930482233367) (lf 7181475939) (lf 8486421108292781178934) (lf 48930482233367)) (node (lf 7449485359) (lf 811059) (lf 1117018059967332438) (lf 7449485359)) (node (lf 56630687899719) (lf 136347495104523) (lf 12751536148) (lf 56630687899719)) (node (lf 1080978823360118928) (lf 131948912230424) (lf 999917877283504216) (lf 1080978823360118928))) (node (node (lf 10738704538) (lf 1108016365720846534) (lf 119852807929920) (lf 10738704538)) (node (lf 16174686353) (lf 974903) (lf 101166210138120) (lf 16174686353)) (node (lf 48933703852041) (lf 1035930175722176523) (lf 936849888300892192) (lf 48933703852041)) (node (lf 52232641470487) (lf 1026906483658850332) (lf 52232641470487) (lf 52232641470487)))) (node (node (node (lf 9887797112474236461066) (lf 1794139) (lf 8486484153190006341676) (lf 9887797112474236461066)) (node (lf 1368103) (lf 129207851638955) (lf 8486529204579442917448) (lf 1368103)) (node (lf 12416639157) (lf 3195149) (lf 104464342319116) (lf 12416639157)) (node (lf 13960323274) (lf 900819985864507416) (lf 101166210678822) (lf 13960323274))) (node (node (lf 5570207763) (lf 1827022) (lf 8855355988668131672116) (lf 5570207763)) (node (lf 102266259734699) (lf 1080995317913600174) (lf 8634058127770183745620) (lf 102266259734699)) (node (lf 532528) (lf 3293511) (lf 87963077885972) (lf 532528)) (node (lf 16040714439) (lf 1026930672914726936) (lf 114361558171728) (lf 16040714439))) (node (node (lf 48930482233353) (lf 15772475619) (lf 1035927976699150390) (lf 48930482233353)) (node (lf 12819243183) (lf 2023635) (lf 9150612001129799385178) (lf 12819243183)) (node (lf 13826064583) (lf 918820090991050763) (lf 114361557975062) (lf 13826064583)) (node (lf 5839167571) (lf 1035953265466703896) (lf 936857581124190278) (lf 5839167571))) (node (node (lf 2214846487) (lf 62129454243941) (lf 131948912230464) (lf 2214846487)) (node (lf 3959857203) (lf 16577781943) (lf 118759604551688) (lf 3959857203)) (node (lf 14564270279) (lf 119852807749643) (lf 936853186835775520) (lf 14564270279)) (node (lf 48934106603545) (lf 954848888681562140) (lf 48934106603545) (lf 48934106603545))))) (node (node (node (node (lf 188423) (lf 5973385289) (lf 819749695953223724) (lf 188423)) (node (lf 4362346527) (lf 66527500755017) (lf 1117018059967332416) (lf 4362346527)) (node (lf 3557179428) (lf 136905708208312) (lf 118760007204872) (lf 3557179428)) (node (lf 99740291233317385788735498) (lf 119852807929867) (lf 972865487422292000) (lf 99740291233317385788735498))) (node (node (lf 13825851536) (lf 122060489244874) (lf 7822239241346715402292) (lf 13825851536)) (node (lf 12349472934) (lf 1957999) (lf 9150666034429723279432) (lf 12349472934)) (node (lf 3959832602) (lf 3293455) (lf 91266444738572) (lf 3959832602)) (node (lf 6375989319) (lf 1080963973643681816) (lf 118760007991384) (lf 6375989319))) (node (node (lf 10182981046451145187346) (lf 5973352481) (lf 9150620987438333214772) (lf 10182981046451145187346)) (node (lf 26391299309580) (lf 62129856913457) (lf 9150639019429028773972) (lf 26391299309580)) (node (lf 1679561) (lf 3252619) (lf 1071944679626637332) (lf 1679561)) (node (lf 7583965261) (lf 116554004594712) (lf 1071978769453793374) (lf 7583965261))) (node (node (lf 1286173) (lf 6980149284) (lf 102260353269818) (lf 1286173)) (node (lf 16040583343) (lf 135255098540210) (lf 9150621013826612281444) (lf 16040583343)) (node (lf 48933703852103) (lf 918828887084204043) (lf 108864402407446) (lf 48933703852103)) (node (lf 48384216547348) (lf 1117019159478976536) (lf 999913473465630800) (lf 48384216547348)))) (node (node (node (lf 1188989885655097350) (lf 5973286937) (lf 1116987273641459756) (lf 1188989885655097350)) (node (lf 4362346521) (lf 66528037642313) (lf 9150539933640156676168) (lf 4362346521)) (node (lf 1507509) (lf 901214) (lf 108858631045128) (lf 1507509)) (node (lf 119860593524939) (lf 1035913683047514136) (lf 8781442903887011250214) (lf 119860593524939))) (node (node (lf 3288604689) (lf 1826911) (lf 98961818386484) (lf 3288604689)) (node (lf 1507504) (lf 61030076833839) (lf 1035940071327055948) (lf 1507504)) (node (lf 104466155454634) (lf 3277079) (lf 93465468026892) (lf 104466155454634)) (node (lf 14027448519) (lf 125351036977176) (lf 936857586492899398) (lf 14027448519))) (node (node (lf 18143619768341) (lf 5906235424) (lf 1116992771199598646) (lf 18143619768341)) (node (lf 1433647) (lf 132507124760752) (lf 1117012562409111638) (lf 1433647)) (node (lf 1745101) (lf 4295163915) (lf 118759604551700) (lf 1745101)) (node (lf 132505178546321) (lf 125351037157400) (lf 999907981678854214) (lf 132505178546321))) (node (node (lf 17594132414476) (lf 61029942616103) (lf 1080976068271767616) (lf 17594132414476)) (node (lf 11216124826914795126800) (lf 8121147447) (lf 12348194824) (lf 11216124826914795126800)) (node (lf 48933166964745) (lf 1080963973643681803) (lf 828753601236353050) (lf 48933166964745)) (node (lf 52232775721031) (lf 7822230220953321111580) (lf 52232775721031) (lf 52232775721031)))) (node (node (node (lf 352267) (lf 14564360392) (lf 1053936877918928940) (lf 352267)) (node (lf 2617548835) (lf 60480320978986) (lf 1053952271081717832) (lf 2617548835)) (node (lf 855785096552530086) (lf 3178761) (lf 999917870841004040) (lf 855785096552530086)) (node (lf 5369339978) (lf 1026915279751708696) (lf 936849888703545382) (lf 5369339978))) (node (node (lf 14027202705) (lf 6376087639) (lf 900818887292551220) (lf 14027202705)) (node (lf 102816082665643) (lf 132507192090855) (lf 981901273039814740) (lf 102816082665643)) (node (lf 12819316918) (lf 3195179) (lf 1071965570347876364) (lf 12819316918)) (node (lf 14966972619) (lf 136347495432216) (lf 1071965575314260038) (lf 14966972619))) (node (node (lf 48929945346057) (lf 7181492323) (lf 8855355989767643299894) (lf 48929945346057)) (node (lf 3154468903) (lf 679987) (lf 1117019159478976598) (lf 3154468903)) (node (lf 98530627489893313900199942) (lf 774704900767711243) (lf 101165807435798) (lf 98530627489893313900199942)) (node (lf 1080978823360086160) (lf 136347495612440) (lf 118760007336024) (lf 1080978823360086160))) (node (node (lf 1286298) (lf 1108016365720846502) (lf 125351037157440) (lf 1286298)) (node (lf 1080961229026328720) (lf 7986798647) (lf 12752191496) (lf 1080961229026328720)) (node (lf 57729796874249) (lf 1080966172666970123) (lf 972878685319921696) (lf 57729796874249)) (node (lf 52232641372183) (lf 1035913683047809052) (lf 52232641372183) (lf 52232641372183)))) (node (node (node (lf 81605370723245044590002182) (lf 51683154083914) (lf 8634058105779951190060) (lf 81605370723245044590002182)) (node (lf 10847144907794593103878) (lf 130857656139978) (lf 8855464086054305038408) (lf 10847144907794593103878)) (node (lf 16711622839) (lf 3244301) (lf 765703198936973324) (lf 16711622839)) (node (lf 5436465227) (lf 954863182198259736) (lf 1071957877524906022) (lf 5436465227))) (node (node (lf 1812127763) (lf 14967062734) (lf 8634031088580233429044) (lf 1812127763)) (node (lf 128654538801323) (lf 1080995317645164718) (lf 9150566961834990714964) (lf 128654538801323)) (node (lf 532512) (lf 3162443) (lf 12348211220) (lf 532512)) (node (lf 16040845519) (lf 1080973869248479256) (lf 999917876880851032) (lf 16040845519))) (node (node (lf 1269787) (lf 1876069) (lf 1116992771199778870) (lf 1269787)) (node (lf 11745452199) (lf 2023603) (lf 8634112174264247173210) (lf 11745452199)) (node (lf 15436677319) (lf 981870486713761803) (lf 118759604551702) (lf 15436677319)) (node (lf 6107603027) (lf 1080989262411497496) (lf 8191327255104513048646) (lf 6107603027))) (node (node (lf 6375612447) (lf 66527500755045) (lf 136347495612480) (lf 6375612447)) (node (lf 3959873587) (lf 2039929) (lf 122058139484168) (lf 3959873587)) (node (lf 14564335817) (lf 128649974513675) (lf 972881983854805024) (lf 14564335817)) (node (lf 5973401673) (lf 9150539909450900865052) (lf 5973401673) (lf 5973401673))))) (node (node (node (node (lf 319495) (lf 8120901717) (lf 8633895976193365557292) (lf 319495)) (node (lf 35736342732825) (lf 66528037642341) (lf 1080990361923141696) (lf 35736342732825)) (node (lf 3557179412) (lf 7919747166) (lf 936857579513495560) (lf 3557179412)) (node (lf 129206509478091) (lf 1035947767908483083) (lf 999887085186564128) (lf 129206509478091))) (node (node (lf 2214731789) (lf 122060489244826) (lf 819754093999734836) (lf 2214731789)) (node (lf 1441958) (lf 7584211051) (lf 8486457149184428113996) (lf 1441958)) (node (lf 3959767066) (lf 3195157) (lf 1071947978161569804) (lf 3959767066)) (node (lf 7449731143) (lf 1116992771199516696) (lf 122058542874718) (lf 7449731143))) (node (node (lf 47832447000599) (lf 6308954192) (lf 9150639001836842729524) (lf 47832447000599)) (node (lf 11812577450) (lf 62129789796432) (lf 1026940568519524438) (lf 11812577450)) (node (lf 15369674953) (lf 3187075) (lf 101166210138132) (lf 15369674953)) (node (lf 7583965257) (lf 981901273039798296) (lf 130854232637544) (lf 7583965257))) (node (node (lf 18143888236565) (lf 1876194) (lf 1116994970222854202) (lf 18143888236565)) (node (lf 1450033) (lf 2023543) (lf 9150639028225121796196) (lf 1450033)) (node (lf 57729796874311) (lf 94563771711499) (lf 118760007204886) (lf 57729796874311)) (node (lf 5704925204) (lf 1080992560946429976) (lf 999917871512141912) (lf 5704925204)))) (node (node (node (lf 9740205143287027277830) (lf 8120901657) (lf 8634031084182186917932) (lf 9740205143287027277830)) (node (lf 4362346513) (lf 1925227) (lf 981894675970048072) (lf 4362346513)) (node (lf 1499191) (lf 2040049) (lf 972891874627551240) (lf 1499191)) (node (lf 128656686547147) (lf 1116978477548142616) (lf 104465954029606) (lf 128656686547147))) (node (node (lf 5436088337) (lf 6376087639) (lf 1080962874132135988) (lf 5436088337)) (node (lf 1400875) (lf 7449927759) (lf 1117004865827684428) (lf 1400875)) (node (lf 104466155454618) (lf 3162395) (lf 111063425695756) (lf 104466155454618)) (node (lf 14966989007) (lf 126450682822680) (lf 972886383511928902) (lf 14966989007))) (node (node (lf 13745439023113) (lf 1859683) (lf 900819986804178998) (lf 13745439023113)) (node (lf 3288719403) (lf 974931) (lf 1035953265466703958) (lf 3288719403)) (node (lf 1876173) (lf 126450682494987) (lf 122058139484180) (lf 1876173)) (node (lf 1080978823360118984) (lf 126450683002904) (lf 972891881472720976) (lf 1080978823360118984))) (node (node (lf 15944663597068) (lf 57731273252903) (lf 1117004865827602496) (lf 15944663597068)) (node (lf 16174686383) (lf 974951) (lf 12348211208) (lf 16174686383)) (node (lf 57729259986953) (lf 102258876825611) (lf 828753601639006240) (lf 57729259986953)) (node (lf 52232775720983) (lf 9150422815860589019164) (lf 52232775720983) (lf 52232775720983)))) (node (node (node (lf 614411) (lf 16644776136) (lf 1080958476085805100) (lf 614411)) (node (lf 2885984291) (lf 60480320782378) (lf 1080973869248593992) (lf 2885984291)) (node (lf 1107986675685277862) (lf 3211529) (lf 118754235842568) (lf 1107986675685277862)) (node (lf 43985633099788) (lf 1116987273641295896) (lf 972878685722574886) (lf 43985633099788))) (node (node (lf 1543675923) (lf 1827034) (lf 8855337974269622157364) (lf 1543675923)) (node (lf 129205167038635) (lf 132507192090831) (lf 1035944469373567060) (lf 129205167038635)) (node (lf 12819316910) (lf 3211569) (lf 111057654333452) (lf 12819316910)) (node (lf 16040714443) (lf 918844280247222296) (lf 972891881070067792) (lf 16040714443))) (node (node (lf 18143619751945) (lf 15504023779) (lf 954863182332723254) (lf 18143619751945)) (node (lf 7449468971) (lf 64877763379250) (lf 1117021358502264918) (lf 7449468971)) (node (lf 98531217785703672605851654) (lf 837755296490422283) (lf 101166210138134) (lf 98531217785703672605851654)) (node (lf 1080978823225868432) (lf 1053962166686400536) (lf 7969930297422576746566) (lf 1080978823225868432))) (node (node (lf 1310877) (lf 1071983720075411622) (lf 126450683002944) (lf 1310877)) (node (lf 1466419) (lf 16712130791) (lf 108863999754248) (lf 1466419)) (node (lf 57730333745161) (lf 112155286831115) (lf 101165808025632) (lf 57730333745161)) (node (lf 1777753) (lf 1116978477548437532) (lf 1777753) (lf 1777753)))) (node (node (node (lf 1433745) (lf 51683154083866) (lf 8855419034664868462636) (lf 1433745)) (node (lf 12282355879) (lf 130857656139946) (lf 9150611991234194735176) (lf 12282355879)) (node (lf 16711622837) (lf 3162383) (lf 101166210138124) (lf 16711622837)) (node (lf 7449747535) (lf 100061329932312) (lf 909828291207708714) (lf 7449747535))) (node (node (lf 29139004497941) (lf 6376071249) (lf 1035926877187522612) (lf 29139004497941)) (node (lf 1053944579064430763) (lf 1076488969238724782) (lf 8634112170965712289876) (lf 1053944579064430763)) (node (lf 4362469408) (lf 3318163) (lf 101165807435796) (lf 4362469408)) (node (lf 1712209) (lf 1117002666804314136) (lf 118759604682840) (lf 1712209))) (node (node (lf 85232590831888008332066826) (lf 6980149346) (lf 8486484158687564480566) (lf 85232590831888008332066826)) (node (lf 12819226795) (lf 1859795) (lf 8855473103149164445786) (lf 12819226795)) (node (lf 126457663258823) (lf 1035913683047514123) (lf 122058139484182) (lf 126457663258823)) (node (lf 6107619411) (lf 1117018059967332376) (lf 972886378143219782) (lf 6107619411))) (node (node (lf 2080595991) (lf 57731273498697) (lf 1035947767908483136) (lf 2080595991)) (node (lf 12282405043) (lf 8121139304) (lf 12348882952) (lf 12282405043)) (node (lf 118761216090310) (lf 131948912050187) (lf 999903581619077152) (lf 118761216090310)) (node (lf 8120901719) (lf 1116978477548617756) (lf 8120901719) (lf 8120901719))))))
set_option maxRecDepth 524288 in
private def p10445 : Prog := (q (q (ReplayFast.packedGroup 6 0x137c20d82a7038a0b220eec21d046207740c1812f094d076e18781da83c7076c13c830f02a2053c25d841d00ba078a20ec1dd0966138426e8481083a071425f44bd85de124a254c10301790eb6153830683b7076c19fc06103c7178c13341db829e0cfc1d68151097a076c0fc84cc83b7076c0f143ad8952179c1d681f90bda12ba2f3c11509530544254433f8212126c19f447f894211fa258c4a109610cfe0a8833e898b023409f44c380820efa254c4c50c8612a2163c2a7058d12ee25d84c28bc70b8405e45858bc6161412185e6840b08142bf83c9040212e2219c1c5038e10ca2e8c61d041e07fc1cc457f841e07fc10583b88af715ec2e882450afd15ee120823f0af5191e2be85cf0486174a11cc1e104720184322c22b036b06d411d46438306087206ec18301b91906106824c8c7f0a9c186463d841e0f2a31dc2fb0142095c13a44c9846611ca22fc18303cd037e26f845f09920a9c17980de8c7308cc12344bf85520b2607482c8897712ec25f823109f5136e15f82cc89af136c26b84608c6f08c418540bd817a04ca131c09904c504b6170812c8c6b17d413b43c783ee07aa169c09905a50b9608182f905c90cfe30e820f078d076e0ed84cc86770cfc19d42d385a60412097c2ab05de0c1a06fc233060d02f609780df017918ce17983408c63040c314c2fb022d17f607c850c8bbf0a940df80e705990ff615284e487f702640ca41e784aa0aac149410787fa0ba418081ff07f5010e021810703cd063e0d5818e8bb70d1421640f181e2031a11ac2f1046a0c2a2a7c2f9023a0c12084c23102110e261c483f28a7f082c28bc20f07750876118821d0a270b3c185450781e2032a272c2f30611126e103861c84e70bdc13941578936055a26bc2310bed07760ee8628878b0d1426943ad83f2135a1c4c08907590e1e0468388840b081410381f909310b560ff83c483cb0794083c2d5020d0b4607082ba81bb0a9c168404984fa0e1a002c005009102ee06e80ba89470184114422780c2089c17181328253004c00a812882b706e40ad423980c208e2146c28905060a34272449b8936141a0abc49b0a26055c28b449b8a9e14fa18fc27b05120a1c2514281893e0a0424d423983c2089a111c1b5044608e216bc0f905ad01ee03d802d063d009e04081f50095006e03580270035175e15485fc8a9f05b40b781690bc514fe29f817302ea177a29fc5d702ee176a13cc25704cd09de13c82d904ed02560c4829c800f02540034265813209920f4c04103d113ee17782a9060d13be27d805309dd14f602684ee89fb13f402880570a7913f629f804f0aa90d3e27e855f009e153a038c06100e10346020834e800f034400340218042024a168c21d05a20a4a10ec23104390a462c4859305221672058c0fd0161070e0e182c68c5f0714123462d81f2041a315c1db03f607922f6c1dd046217b2314c231043d128615585fc816302c4091449d806a074a189c01703460c4a1c3c28b050e1282140c281050a09f424e431d81d204ea0c9c1930035002e005831c86e7037c012431f800a0c7a1afc1a704d600221a7c1db03f20792036c37306be004c008834f00d90dce00b801306e608841c343738026005403a8061024e0dca15ec1bd05790d3e044834e85a70b4c131462783c207aa312c011002a0312311c0f902250a5e15382968c430624112461f80c2089a110c2310441187617483008c37037c09b424d811a0932175c2eb03fe0c0230cc1e10449185e1758300818b03a4062425984b2099a094c0fb0251185600b80110c2707140cb461180260044045806c82b705ec0ad40b384b60a7204bc0c3012e02ca307c1af0475086e10d8236847b086c11e460d8062024a190c1370272040c09940db81b60c8215bc2b70049182e0de80ec8be703942f9415f8372057a304c1b902b514de0d6815a8a6314c41378536868f06b40e840ed81ca0af2059c0cf01da02ca18cc0e5026d002e18c800a8687039409c419581f204120b8c03303a104660e18194822b07740f1409d822a0b7408c4007800e0272024c07b0091055e0b981708017000c005400d80060032059c0150165017e009805e801300240ab4155801205520acc00902b1012e002804a8037004400d4185802e0612189c34706250cf61a3833c867f0cfc1a1460781261816010823a8c0708cc209432f868e0cba024c037009a0122300c0fb05ad0c8e1788308803b0c8c00e4321806a06bc012431f803a0c840254313863e007204ec3130139003e001800e83bf077c117821e8bff036c09b434981f6041a1a2c2f1068308cc185433984fa0bfa092c0fd02490cde07d8124866b03ec0824319868a0c62195c033012503b619a832b01d90c6e1a4831a86570d2419b432186560d141904329868e0ca2198c34106610cce1a38338864f0ca41a38314864b0d2419343138666007418983248bfb0bbc18445fb85d20bfa084c2e9061503fe07f81088bf3008c11d45f785e60c2a287c08d0279075e045813c839f073c01081d68a1b0bcc088450983b6078a283c5070a1e059c284450782e2144c0b5850682e305c40b2850c865b0d0419645f58366056a2f9c1bd004917c617b83048bdf08c4125418d836606322f6c183043902fe07080be84070bac101830085db0bb418045eb81fa048a2f4c0dd0145) (q (ReplayFast.packedGroup 6 0x66c17682fa81df0e740a882bb056a07740c381c9039a03bc012419b833608441db43d7876a02241fb43d588c218cc269429584aa0a52043c489010e10021e5c04b027a12121e4c3ef0752021c23343c38aa615ac0268580873b043408f831080a716fc2bb80530ac104e61cf80a9843a0e72011c0230271028e05680a301510f0630e85f7074d0ef62fb846287470e942eb83a283bb046c15d82b503b90ede29f83de864f0aa4184409981320c2a0bac23702ea16f214fc29f0ab106e619381b886930ef40e283b686270d242794049809208361068312874307040e383c2841b15fc106439b838e0f5a1c5c38b04da09bc2da438b8b2209ac2ce43498b2205a42ca41db8462076a082c1050691083610681fd07a90d2627f85bb02d216ca19bc28307b5019e19b806706910e2605785ea81b318441b140a381b2028a1c3c08b070d012e1c5808b071100f601e804a87170fcc046838a840f081c0ff8456872b0b6409e432d8c4e106a142c2850bed041608284f902de16b217dc44b0a1e0e82175c2a706450b6604582fa80330e2c1e0801907290a1e1d683aa84c7098c30e82fd02920152101c4c30871072e0e5845105e60d0424c41cb83960c4c176412d8bf6080c143812c84070eec10184908217042c0f542a1808e15820e5c39b0406113a0cdc517093d04b6175849682570b64310818902560a842f981cb033502de05b812d05450a06140812b05b10a060c482810542096c30540638c42035416f81890502018c11440b38bea02ca189c32d06250d1e1a38568877f0d1c2b341f98b0e09142f2405583f201521a3c34703ea07bc2e543478b9a07c42e9429f853e13d2198c3310b0608fc2c243318482161205cc5c70172166a14ec2df05390cb62bf8201077d0c7e00a80110a51042e171810a862715fc1ea820d09310b760f681ef0ac90b5616e82e104e9099e1778636809301242df406780ce04f20dbc1b704cd00e6033803885730bdc13a428d82f20d1a0b0c16102fd040e08185a481c7038c0514285848204f205ec1810c310126024828d017a0a2c14284e2817b0a34274825d051a02f215bc2b9056d07e61078201041212e2027c55b0a96013c27c405580aa0f240fc83d480ab081c16a405180a20152151c0b705450a060c482a280930a04024831f094901be009806e857f05f40e841bb80fa0c4a0c7c1bd0475055612d829904e903860dd816080ff03840db8299057d017e0cc818e80ab15d427880550aa9012e03f832d0662012c117805e800300040aa43c785e212f2043c08702790eb6107861c853f013c2a440e581ca0a7a0acc24702b10e4e01880ca8723110c02083d484170f94020844481af058c2bf40d58312128a067c0d701aa033c2c6411b84b6082a07fc11b01fd0aee15a80b280b7039415d405189de016c028855c80c704ac031438d82f214da19dc1410342002217dc38d011a0fd2159c57b0c8d06ce0d98160848f0cec159419f8352067c12342d9831208aa168c0a105f6096c13a40b984e209b42d940b5817202d402e42cf834205040aa407982f2182201cc03900f2017a133c29905a105c60c0829c82430b8416c8116814f029c079c26705c2042a053c14f014d03be07782b90599029e09080f304b209e40538077013e05c2079c0ef01e60094010807682430b3c09080ac859f03bc13c80a3024202a2131c57f0c3905c6010817109b508e60e08638843f13f4278853d09d9082e15a829e83bb02ec31a41b9806e012a0bac231059d04261798622820b059c0ba84f68207168c122857081330ba404c41018876070421b40c9816e032207bc1b902fd037e030822a803f007c09c40bd84fe13aa04cc2f105e6117202ec09900ba037c05e84e7072607fc26840bd843e08e40ee809901be0bac26386430c3a12ac10581430921026605e82e307220f1c05e81090202098c08180f7020a02641e542638202042402e82d30841040608480bd0202017413184468723042405e8103020207741c98207087a11641fd840e84c7040c17684288213098c0ee8253017a040c0844263817a04042e881dc8213098c1c883ac817b077408480bc8723083c0ff839087970bb420343ad8c2e0bb420243938c3a077205ec0bd047207741c9861c817b077417480bd060207fc10384b4843f077424d821e872707fc31e421f83ba087c30e41dd80ba0d140ee850f07a90cfe1a2845c859f08cc26641cd81e60734166421f841e0b520f4c3450a1e0f2a0efc201048d01d610481e880bb01d402e830f067e087c1678393082e077c20f439388a60e4c0ef863f08290e4e229839308fe104a167c40903be102a10fc07500ba0cfc18782cf075a0f5c10f83d9099611fe046820104910f5e118823309950eb61d683d7043f144c10f43d781d213141e5847f07ad0eb607484c508390b3e1878483083612040ef821f08f20b3c1d6448188e611fc240448388f6077c241447f85e20eb2229c2310c05107611882330795106e11884c8867f0b2417180bc85930184322861e817b018405e421d83f214220f1c0410c5907761a2847c832f090c0cb40f5893a00d401180f483b708cc24741518202042a097c1c10c81037e19f827903b6078c0a78151025e128406f4183854e1392097c21d0462060c09785f708a505460a884a900ba0774258847f0942) (ReplayFast.packedGroup 6 0x440308518803700a400d811d002e00542cf861b0b4100a600d8017002204d4297401b803608b403b801900f200a403e407986de04a41b54029861e01e41ba80e9098a0d2a00dc015003600a4008852a80fb0c2c1788366805301e41198370803701dc0608077053600a405d82b9017606cc00d40778142024c03b407980260054093406d8026005c110401b80da004400a801b00fa1474290807f04d6149a00dc06d00f2004400a852d00fe006a03ec01104da09bc29a8299063d01e600b80110a62148a035c017002a0a5a034c0190859017e1fc808b08dd015e1c3808907d501560fe809a808b05740ab403984fe026a01bc08500a900d609d813d01d6001e07c84e50bee065428681a900fa001a017c25f049e023a013c307045a02f4149401b816e14e2005c38b017100261a283988007029c0fc85848003039c00480cb000213cc013859a800313cc00085930012068c02b8035000600ac007831506660cf40dd80cd004a06c40d6859d0b220504167833b045e0ab40c240098002164c2cc8009034206742c880790b2900262c78599006a002c0d783730b1200242cb80010b2601e42c881410b3605ac2f980db0b3a0a44067838b0b160d7c162824680170024055859680131664004815b0b2202cc27940098b3200242a38057006a13cc015800f062e0c6c00581af03a2064400d400b8a3e151c035800a8013058c000859302b616440a081a100ae00d40be859509e6166c017800f062a0ccc00480f3071500a614c80be800300dc2a380570a3e03fc2c880450b2a002c01480690ada13cc189800f062a155c0008038808b03f401bc1b50b32060401b40398446166201bc5970b2603dc2cb8035035606640e881d302c6017c14685910b3607b4078402782de0e342c8400b8a8e00dc2ca800b01aa165a005c5950052015c27980270b26002c0c9402789e607dc2ca80290a8e015c07f85910626009c18a8317065e0c94022803901fe16440fb8105049100e62ca8547048616641118115007215b201bc0370aad041602b80010aad03fe0bd85f481fb06640d58035057d006e00d851e81ef08fc2ca40f38be6163a06ac035048a0352078c2c1051e164401a8025056e03342ce838b034e0562073c56f006a024a02bc03500ae0356049856e80af13cc02b85468197090c2ca40ab848a165201ac605006a16542cc82430ade00c405540b382de166a01ac0350155029608e80d2810704f4041807681430e4c03b409f81ce032a04ec34509a9024604883be81370d14024c049078e0c2404d84910092124c15582590929026e02483c70926026c19c849881370c3c24b80490bae124a024c09d05fa09e404d844f00320474024409b87fa026a04ec279013e0c3c04e409b8136027204fc12d0931026e04d825b016609ca04dc09b013b098c24c409b892a006404d830f092e02740c1844e813b047402a409b85ee006421a82570c7609d4227809b0bf9009e0b4800e80030ca419981f5034a0004013409185ba0d1a02ac2630093034c024854f041a01540ba40498092085c06a809d02420b942ff80a48093098c024830f041a085c0ba80a100ab05742d7862700aa1534101820b02a60e42024c0a101e6024405080490a9e085404f80f103c20b2409b80ad039e183410f804b0b450246024854f03ee02440e7815d043e04140258639077103c60e7823701e2013c1a7839b03b503ce05080490a9e053410a4049842e0122078c237039e012c20e85b881df0bbc1a040978506025a06fc1fd0471035e19b83ba81ab0be4171811681a702843188629013a0c6416a409581a60b7c04a40d38312037a04ac095031e035205bc52504e214ca031c189054602dc16f806281630764300406382560a0403140a7845a0cc204bc2a90385023e0e18119054a05c2043c147014d0216109854e80cb03dc0b04055897213040a9848c80970e841a4403d85320b3200cc0ff01e6006200ec0550769006600e810d023e098c1ce803d003203c4057850f0bd60e9a00cc01d0a1e043408f801904c600f41f4839701620e9a01ec01d021a047c0a88263012d0076086811f02a20064131839d09161134233801d081a0e24078401d889a02c42334019821a047c0a8803d073a006407880af0096007404b85eb074e080422e401d810a019400e40858a1e01560eb838e809711342f58466807b187410781ff075607dc142810b040d0066086811f0096043408f805502a200640328087003b0cfc04b80fd05e604f4184830b027602340478085033e034c1a98351003a044c01e8124812f143c1d44087889a0bcc1a0847c80ab043408f861d009707dc085805480330a3c086811f02a204d41ce82c101ae00641e583c9067e03f409180af0236021c12882f50222012c09e813b005a025c184826d04c1012e04883d7061209b42c0401981de0ba409a861d00320bfc13e8395075a0eba00cc0910096146c107801881df0aec15a811b017609dc0c6815505ce0c040fb862700a9035e0a280ef02a204d4086811f0396035c0e4818907aa061c048819b0432186411683bd078209fc1e141c9821a047c1068151021a047c0e580d709ae03bc09a82170335021e04383e4833702442be85d507ae09fc16c418783ee189c10240d7821a047c0e5818701ae0a2c0a8810d023e04d410b85d4830f))) (q (q (ReplayFast.packedGroup 6 0x53410a8000801b00640e780170009000e15080268003000c01e82db002600040028021009e01640bc860f00a200c42de855f0b6207c4006403182f200a4118804d03560664033849d018e018a001c0130002001402c80bb0002001430780210b4a15c412085a68003016400981bf006e00ec010804f00060acc01180ed01c6000413680310af100ee00981bf002a0084081403780b2004c027803b006e005402285a9058616aa01bc059009e004c01d802d00a600dc07083430121014e010804f00b201a4161805280d306fc1f182c30005019e2f481b7001501162fc82bc803f007c04940218656013c022804f00420582032c5f502be0132031c0f5015900ee01d83e280bf018c02f80a101661402031c5030b9202bc2e7405f8a0a02c42e54025804a017c28580b30a29017e05080b10bb9017604682090039004e2a78012809f17c4009403f8426004a01ec305002500ae1818012801f017c1f6400d87a613ec0164005801a00143038572800b00f401f84f9009e00ac00783150652043c2a580050ab500fe00680150b45003601e803f0b5a13e402785b90a96156c04081f50372003201fc03d007e05ec00985f1060a05fc03282db0366013201ec03d0b6e01742d680a70b7501760ae80130be200f610a803f00ba00f42d6403f846200fa02ec60900b9018608e801280bf075c00e4059861e004a024c2ef05e200b201cc04907ba00e41f14049813a035a021c4410c6610aa01dc50f090d00de2b185c503de1702018c5c104821712014c233005900962ec85e1015e1442009c3110a0e00640098025005201240374029804a00ec0134025804a00a40218030805300c40a38012804b00a40308013006208c4012803700e20164045824b028e023a01bc0290026009403080310076017c0a380368077004c0188147007501860098049829600c2014c029046a01e2014c013006208d403b802900ce021c02c40138026143c024405d8bea00ca024c0bf003201a403682d300fd010e10b80b8807f086c2dc403380aa0132018c311003202140188033017e03ec19a803f009201aa01fc33501f608740248062806700cc0128088806700c4019810700fa022c1788233060e092c2ef813e8067010c0194031803201b4018801c807b00f4055809b09f100f605b84fe80670d1402c403180ea004a014c02700f60c740314025804a08c404c80bf00ba00a4012823105a20a9418640298052099c012c061017e01740188025012a00fc04b81bd053900c605a813302620b84072402580e60c44012823b007d00960128031006602fc02e80c3007a0c82061c03d0261030609e801c817f141c188403f80c200fa05ec14d039d02ee00f802303a902e602a81ea816f02c42dd400d82c60032007c163001d026e0b3809a8167059404d40b182d2026a057c16d013502ae0b7809a814f05ac04d40a5838e026a050c1730135027e0bb809a813b0a2404d403f845200fa04bc22b007d02560c5803e80c3018401f4087861e021a022c0450135023e0e0809a81130d1403c4085868a01da041c345004d01fe13183c48027098c009405f84c6017a03ec263097101ee13184d880f3098c234407784c6110a038c263095d01be131846e80db098c218406b84c61042034c2630819018e131841880b3098c1ff405583c200fa026c225007d00ee06f809a805f01c401f4027804e11ec1878054804f0064216803b08ea009c04d8289005e0994204402f804e026c0e3803b08ea0a2404f82ca804f009c2358143003a006402c842c804f01a401d8475004e11e4017809b009a007402cc075075501360e280550426021402684490c5a189c01f83ab00b217ba013c1c500aa094c15380dd058e00fc13d802d014a11241d582f303c6009a01dc14f08d60064216825900760fc413c8055061e11ec23c82a700c600b2013c0270039018e22f803f04aa0bbc14a8307015e08b40f3822703021194058822480770154187847b029e11ac00c842d04f200b404b809b028e00ea02ac28708f90136109832d0c5d012609d80c3024500fe0f4803e805f0a24017401b8036001a01fc34508e500ee021801c806f08cc02a824880370bbc12882d709ca18b408485f7027a04ec01d82b1055e01340f9801a806b175c008402d805a12dc00c843f00ea0f3a016c02d099e051c0248477006a12b409783ce806b00b40a784ce805b00a41e7802d096e006403a843e805b00b400c825d023a00da016c47708b6006421f8007827604f401680068053098c04e401d868a11c2008c0110069001e00880068037004403d40178866040200ac0230475004e1da8083003900461318015069a00641b58011002600fc03740158c22004e00d835900260d54014830f0c4a0d8a009c0150036004c00b806304420d72031c611002a004c00b822106f5005600a834506f10056308806b0036005c008801500c60d6c036861306c501b61878028802b006c0098015024e0d5a035c029002e0054187806b06fa0a5c1bf406b8052006c187806d00d618441b0406d81b2006e00d80298702143c1a9401b803601b41a283848037006c03b811d005101de00d807700ba025403c830f00fa0d9430a836880fb0c3c00b8011002a03141b6838305e60c2c0cb813c80f301dc00d805d00da0dec04a8377061e18541bf40298026) (ReplayFast.packedGroup 4 0x7c0098019001e082402b85430a8a14ec021801505860932005c005001604d4000c02100021542010c003041201740604017811a176a005c0c90015005600c80050846011c013400b8032000c005801d0c56009a005c0030026001400584270c561092005c015002618cc00540158032004c287842e8027143c0018027003a07ec0f240038292004c0a680030002005401282310171005600180050002005402f400380b217d4001804b0c12000401982310bca178404f85108027016405e401180920c1a000c02b000100361a2839e80170c74201400580c2000600280d3000100161a28049005a0164002832707a50016013808d027a009a000c00104f2028a000c0010007143c04140018002000c09c8059000a003400586330799003631983d280170064004827b055200d42e38027008a08cc2e140058032002400383ae8003016400280030746001402c8001007e000c01c85f70b5200a4118802301da015403280e30015001610f801f053d000e006850f001a0004002803f00b20064013801d04660c8c008800301a2108a001c0030586077a008c02701a2010a006c001000a00fc02c826903ee003401385090039003600c8009001a08cc2fb80a8801b0f4c008839e800b01641348013039e0034002808f014a11b400384548027)) (q (ReplayFast.packedGroup 2 0x9641f080ef07a1002e0018001076609641d882eb004d000e00c80010012000c0418005006a0032001c0010032002400180050749000e1ee801b0765000600c800300160004020850f0039002e28785da8003004c00c8017001600040028023003e04d4017823d04621502005c00300020014005802300b6) (ReplayFast.packedGroup 1 0x2c8005000200340058003003200241d2825907ce1284003400d80320004004800b000600341538035000a09e41cf823300210036001800104f2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10445 : (runProg 5 (evenMask 217) (s10445,get4 s10445 0) p10445).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h48 h54 h58 h61 h63 h64 h66 h76 h79 h84 h96 h98 h107 h112 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u98 (R u66 (R u65 Z65 65) 66) 98)
  have u70 := (R u98 (R u66 (R u65 Z68 65) 66) 98)
  have u74 := (R u98 (R u66 (R u65 Z70 65) 66) 98)
  have u82 := (R u98 (R u66 (R u65 Z71 65) 66) 98)
  have u7 := Z300
  have u71 := Z301
  have u75 := (R (R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79) u107 107)
  have u20 := (R u84 Z970 84)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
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
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s10445 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R u48 Z2249 48),Z5049,(R u1 Z16 1)⟩,⟨(R u7 Z723 7),Z2671,(R Z5628 u96 96),(R u7 Z723 7)⟩,⟨(R u121 Z1268 121),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z6849 u31 31) u68 68),(R u121 Z1268 121)⟩,⟨Z1871,(R Z4463 u96 96),(R (R Z7459 u31 31) u116 116),Z1871⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z2319 u46 46) u61 61) u173 173),Z5308,(R u71 Z322 71)⟩,⟨(R u84 Z952 84),(R (R Z2769 u118 118) u125 125),Z5699,(R u84 Z952 84)⟩,⟨(R (R Z1443 u76 76) u96 96),Z3385,(R Z6964 u70 70),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u7 Z1990 7),(R Z4807 u76 76),(R (R Z7735 u28 28) u31 31),(R u7 Z1990 7)⟩⟩,⟨⟨Z456,(R u48 Z2461 48),(R Z5387 u107 107),Z456⟩,⟨(R (R Z1074 u69 69) u81 81),Z2878,Z5781,(R (R Z1074 u69 69) u81 81)⟩,⟨(R u1 Z1672 1),Z3823,(R Z7079 u74 74),(R u1 Z1672 1)⟩,⟨(R u48 Z2041 48),(R Z4853 u76 76),(R Z7765 u28 28),(R u48 Z2041 48)⟩⟩,⟨⟨Z635,(R (R (R Z2582 u54 54) u58 58) u178 178),Z5497,Z635⟩,⟨(R u71 Z1171 71),(R u121 Z2962 121),Z5832,(R u71 Z1171 71)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u107 107),Z4107,(R (R (R Z7255 u28 28) u75 75) u116 116),(R (R (R Z1817 u67 67) u97 97) u107 107)⟩,⟨(R u121 Z2115 121),(R Z4894 u76 76),Z7843,(R u121 Z2115 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u48 Z2255 48),(R (R Z5238 u96 96) u107 107),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u48 Z771 48),Z2678,(R Z5645 u96 96),(R u48 Z771 48)⟩,⟨(R (R (R Z1337 u74 74) u94 94) u122 122),(R (R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64) u191 191),(R Z6865 u68 68),(R (R (R Z1337 u74 74) u94 94) u122 122)⟩,⟨Z1905,(R Z4735 u76 76),(R Z7568 u28 28),Z1905⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z2345 u110 110) u125 125),Z5323,(R u7 Z338 7)⟩,⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),(R u63 Z2830 63),Z5715,(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z3422,(R Z6975 u70 70),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u7 Z1997 7),(R Z4824 u76 76),(R (R (R Z7739 u28 28) u31 31) u116 116),(R u7 Z1997 7)⟩⟩,⟨⟨Z514,(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R Z5434 u96 96) u107 107),Z514⟩,⟨(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118),(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z5791 u107 107),(R (R (R (R Z1127 u70 70) u82 82) u94 94) u118 118)⟩,⟨(R u98 (R u66 Z1753 66) 98),Z3868,(R (R (R Z7128 u28 28) u31 31) u74 74),(R u98 (R u66 Z1753 66) 98)⟩,⟨Z2068,(R Z4866 u76 76),(R Z7777 u31 31),Z2068⟩⟩,⟨⟨Z657,Z2613,(R Z5557 u107 107),Z657⟩,⟨Z1197,(R u63 (R u57 Z3019 57) 63),Z5860,Z1197⟩,⟨Z1825,Z4243,(R (R Z7262 u31 31) u75 75),Z1825⟩,⟨(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),(R Z4899 u76 76),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z2262,Z5275,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),Z2735,(R Z5674 u107 107),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112)⟩,⟨(R (R (R Z1363 u28 28) u31 31) u155 155),(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128),(R Z6875 u68 68),(R (R (R Z1363 u28 28) u31 31) u155 155)⟩,⟨Z1924,(R (R Z4775 u76 76) u107 107),(R Z7590 u28 28),Z1924⟩⟩,⟨⟨(R u71 Z368 71),(R u63 (R u48 Z2404 48) 63),(R Z5350 u96 96),(R u71 Z368 71)⟩,⟨Z1032,(R u63 Z2843 63),Z5727,Z1032⟩,⟨(R (R Z1497 u94 94) u125 125),Z3446,(R Z7016 u70 70),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u71 Z2013 71),(R (R Z4834 u76 76) u96 96),(R Z7751 u28 28),(R u71 Z2013 71)⟩⟩,⟨⟨Z551,(R u57 Z2509 57),Z5452,Z551⟩,⟨(R u7 Z1135 7),(R u57 Z2945 57),(R Z5803 u107 107),(R u7 Z1135 7)⟩,⟨(R u98 (R u66 Z1758 66) 98),(R Z4041 u76 76),(R (R Z7141 u31 31) u74 74),(R u98 (R u66 Z1758 66) 98)⟩,⟨(R Z2078 u112 112),(R (R Z4872 u76 76) u107 107),(R Z7788 u31 31),(R Z2078 u112 112)⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z2632,(R (R Z5608 u96 96) u107 107),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R u84 Z1221 84),(R u63 (R u57 Z3030 57) 63),(R (R Z6783 u28 28) u68 68),(R u84 Z1221 84)⟩,⟨Z1835,(R Z4387 u107 107),(R (R Z7444 u28 28) u31 31),Z1835⟩,⟨Z2198,(R (R Z4982 u96 96) u107 107),Z2198,Z2198⟩⟩⟩,⟨⟨⟨Z267,(R (R Z2294 u76 76) u112 112),(R Z5283 u107 107),Z267⟩,⟨Z882,Z2761,(R Z5678 u107 107),Z882⟩,⟨(R Z1392 u75 75),Z3353,(R (R Z6922 u28 28) u70 70),(R Z1392 u75 75)⟩,⟨(R u98 Z1951 98),(R (R Z4790 u76 76) u107 107),(R Z7594 u28 28),(R u98 Z1951 98)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z2451 u79 79) u112 112) u127 127),Z5361,(R u1 Z392 1)⟩,⟨Z1064,Z2855,(R Z5759 u107 107),Z1064⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z3642,(R (R Z7036 u70 70) u116 116),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R u71 Z2021 71),(R (R Z4840 u76 76) u107 107),(R Z7760 u28 28),(R u71 Z2021 71)⟩⟩,⟨⟨Z559,(R u121 Z2538 121),Z5469,Z559⟩,⟨(R u71 Z1161 71),(R u121 Z2955 121),(R Z5814 u107 107),(R u71 Z1161 71)⟩,⟨Z1790,(R Z4071 u96 96),(R (R (R Z7248 u28 28) u31 31) u75 75),Z1790⟩,⟨Z2083,(R Z4880 u76 76),Z7824,Z2083⟩⟩,⟨⟨(R u7 Z707 7),(R Z2664 u116 116),(R (R Z5621 u96 96) u107 107),(R u7 Z707 7)⟩,⟨(R u57 Z1239 57),(R u121 Z3048 121),(R (R Z6843 u28 28) u68 68),(R u57 Z1239 57)⟩,⟨(R u98 Z1845 98),(R (R Z4435 u96 96) u107 107),(R Z7452 u28 28),(R u98 Z1845 98)⟩,⟨(R u48 Z2243 48),Z5010,(R u48 Z2243 48),(R u48 Z2243 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2252,(R Z5199 u107 107),(R u7 (R u1 Z89 1) 7)⟩,⟨Z758,Z2672,(R Z5629 u96 96),Z758⟩,⟨(R u121 Z1274 121),(R u128 Z3116 128),(R (R Z6851 u31 31) u68 68),(R u121 Z1274 121)⟩,⟨Z1879,Z4543,(R Z7481 u116 116),Z1879⟩⟩,⟨⟨(R u71 Z332 71),Z2336,(R Z5314 u96 96),(R u71 Z332 71)⟩,⟨(R (R Z969 u67 67) u81 81),(R (R Z2770 u118 118) u125 125),Z5700,(R (R Z969 u67 67) u81 81)⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),Z3386,(R Z6965 u70 70),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R u7 Z1992 7),(R Z4808 u76 76),(R (R Z7736 u28 28) u31 31),(R u7 Z1992 7)⟩⟩,⟨⟨Z459,(R u48 Z2463 48),(R Z5388 u107 107),Z459⟩,⟨Z1077,Z2884,Z5783,Z1077⟩,⟨(R u98 Z1749 98),Z3824,(R (R Z7080 u74 74) u116 116),(R u98 Z1749 98)⟩,⟨Z2042,(R Z4856 u76 76),(R (R Z7766 u28 28) u116 116),Z2042⟩⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),Z5501,(R (R (R Z646 u69 69) u73 73) u79 79)⟩,⟨(R u71 Z1172 71),(R u121 Z2963 121),Z5854,(R u71 Z1172 71)⟩,⟨Z1818,Z4111,(R (R Z7256 u28 28) u75 75),Z1818⟩,⟨(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),(R Z4895 u76 76),(R Z7844 u116 116),(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u20 20),(R u48 Z2259 48),(R Z5239 u96 96),(R (R Z162 u2 2) u20 20)⟩,⟨(R u48 Z774 48),Z2680,(R Z5648 u96 96),(R u48 Z774 48)⟩,⟨(R (R (R (R Z1339 u74 74) u82 82) u94 94) u122 122),(R (R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64) u191 191),(R Z6866 u68 68),(R (R (R (R Z1339 u74 74) u82 82) u94 94) u122 122)⟩,⟨Z1911,(R Z4745 u76 76),(R Z7578 u28 28),Z1911⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z2346 u110 110) u125 125),Z5324,(R u7 Z339 7)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),(R u63 Z2836 63),(R Z5719 u107 107),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨Z1487,Z3425,(R Z6979 u70 70),Z1487⟩,⟨(R u71 Z2007 71),(R (R (R Z4829 u76 76) u96 96) u107 107),(R (R Z7740 u28 28) u31 31),(R u71 Z2007 71)⟩⟩,⟨⟨Z515,(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R Z5437 u96 96),Z515⟩,⟨(R (R (R (R Z1128 u70 70) u82 82) u94 94) u118 118),(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z5793 u107 107),(R (R (R (R Z1128 u70 70) u82 82) u94 94) u118 118)⟩,⟨(R u98 Z1755 98),(R Z3995 u76 76),(R (R Z7132 u28 28) u74 74),(R u98 Z1755 98)⟩,⟨Z2072,(R (R Z4868 u76 76) u107 107),(R Z7778 u31 31),Z2072⟩⟩,⟨⟨Z663,Z2619,(R (R Z5599 u96 96) u107 107),Z663⟩,⟨Z1202,(R u57 Z3021 57),Z5866,Z1202⟩,⟨Z1826,(R Z4263 u96 96),(R (R (R Z7263 u31 31) u75 75) u116 116),Z1826⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),(R Z4939 u96 96),(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z2282,(R Z5277 u107 107),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z5675 u107 107),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨(R (R (R Z1364 u28 28) u31 31) u155 155),Z3326,(R (R Z6876 u68 68) u116 116),(R (R (R Z1364 u28 28) u31 31) u155 155)⟩,⟨Z1928,(R Z4776 u76 76),(R Z7591 u28 28),Z1928⟩⟩,⟨⟨(R u71 Z369 71),(R u63 (R u48 Z2407 48) 63),Z5352,(R u71 Z369 71)⟩,⟨Z1046,Z2848,Z5728,Z1046⟩,⟨(R (R Z1498 u94 94) u125 125),Z3505,(R (R Z7020 u70 70) u116 116),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u71 Z2016 71),(R (R Z4835 u76 76) u96 96),(R (R Z7752 u28 28) u116 116),(R u71 Z2016 71)⟩⟩,⟨⟨Z553,(R u57 Z2512 57),Z5459,Z553⟩,⟨(R u7 Z1139 7),(R u57 Z2946 57),(R Z5805 u107 107),(R u7 Z1139 7)⟩,⟨Z1773,(R Z4043 u76 76),(R (R (R Z7143 u31 31) u74 74) u116 116),Z1773⟩,⟨(R Z2080 u112 112),(R (R Z4873 u76 76) u107 107),(R Z7791 u31 31),(R Z2080 u112 112)⟩⟩,⟨⟨(R (R (R Z702 u70 70) u94 94) u110 110),(R Z2660 u116 116),(R (R Z5617 u96 96) u107 107),(R (R (R Z702 u70 70) u94 94) u110 110)⟩,⟨(R u84 Z1227 84),(R u63 (R u57 Z3031 57) 63),(R (R Z6808 u28 28) u68 68),(R u84 Z1227 84)⟩,⟨Z1836,Z4403,(R Z7448 u28 28),Z1836⟩,⟨Z2202,(R Z4985 u96 96),Z2202,Z2202⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z2295,Z5287,(R Z269 u2 2)⟩,⟨Z917,Z2764,Z5693,Z917⟩,⟨(R u84 Z1422 84),Z3373,(R (R Z6937 u31 31) u70 70),(R u84 Z1422 84)⟩,⟨(R (R (R Z1974 u70 70) u110 110) u118 118),(R Z4801 u76 76),(R (R Z7595 u28 28) u116 116),(R (R (R Z1974 u70 70) u110 110) u118 118)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R (R Z2452 u79 79) u107 107) u112 112) u127 127),Z5370,(R u1 Z396 1)⟩,⟨(R (R Z1070 u69 69) u81 81),(R Z2875 u127 127),Z5764,(R (R Z1070 u69 69) u81 81)⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),Z3649,(R (R Z7038 u74 74) u75 75),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R u71 Z2022 71),(R Z4843 u76 76),(R (R Z7761 u28 28) u116 116),(R u71 Z2022 71)⟩⟩,⟨⟨Z564,(R u121 Z2544 121),(R Z5476 u107 107),Z564⟩,⟨(R u71 Z1163 71),(R u121 Z2956 121),Z5826,(R u71 Z1163 71)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u107 107),Z4079,(R (R Z7252 u28 28) u75 75),(R (R (R Z1813 u67 67) u97 97) u107 107)⟩,⟨(R u57 Z2086 57),(R Z4889 u76 76),(R Z7825 u116 116),(R u57 Z2086 57)⟩⟩,⟨⟨(R u7 Z710 7),Z2667,(R (R Z5622 u96 96) u107 107),(R u7 Z710 7)⟩,⟨(R u57 Z1242 57),(R u121 Z3059 121),(R (R Z6844 u28 28) u68 68),(R u57 Z1242 57)⟩,⟨(R u98 Z1846 98),(R Z4439 u96 96),(R Z7456 u31 31),(R u98 Z1846 98)⟩,⟨Z2246,(R Z5012 u107 107),Z2246,Z2246⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u48 Z2253 48),(R Z5213 u107 107),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u48 Z768 48),Z2674,(R Z5641 u96 96),(R u48 Z768 48)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z3121 u116 116) u122 122),(R (R Z6852 u31 31) u68 68),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1897,(R Z4591 u107 107),(R Z7484 u116 116),Z1897⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R Z2342 u110 110) u125 125),Z5317,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨(R u84 (R (R Z1017 u68 68) u82 82) 84),Z2825,Z5705,(R u84 (R (R Z1017 u68 68) u82 82) 84)⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),Z3388,(R (R Z6969 u70 70) u116 116),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R u7 Z1995 7),(R Z4810 u76 76),(R (R Z7737 u28 28) u31 31),(R u7 Z1995 7)⟩⟩,⟨⟨(R Z462 u2 2),(R u48 Z2472 48),Z5410,(R Z462 u2 2)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z2885,Z5784,(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u98 (R u66 Z1751 66) 98),Z3854,(R Z7081 u74 74),(R u98 (R u66 Z1751 66) 98)⟩,⟨(R u48 Z2044 48),(R (R Z4859 u76 76) u107 107),(R Z7767 u28 28),(R u48 Z2044 48)⟩⟩,⟨⟨Z652,(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),(R (R Z5512 u96 96) u107 107),Z652⟩,⟨(R u71 Z1175 71),(R (R (R u121 Z2964 121) u122 122) u125 125),Z5855,(R u71 Z1175 71)⟩,⟨Z1823,Z4211,(R (R Z7258 u31 31) u75 75),Z1823⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z4896 u76 76),(R Z7846 u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u20 20),(R u48 Z2260 48),(R Z5245 u96 96),(R (R Z165 u2 2) u20 20)⟩,⟨(R u48 Z777 48),Z2683,Z5670,(R u48 Z777 48)⟩,⟨(R (R (R (R Z1340 u74 74) u82 82) u94 94) u122 122),(R (R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64) u191 191),(R (R Z6867 u68 68) u116 116),(R (R (R (R Z1340 u74 74) u82 82) u94 94) u122 122)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z4746 u76 76),Z7587,(R (R Z1919 u69 69) u97 97)⟩⟩,⟨⟨(R u7 Z342 7),Z2401,(R (R Z5343 u96 96) u107 107),(R u7 Z342 7)⟩,⟨(R (R u84 (R (R Z1022 u68 68) u82 82) 84) u116 116),Z2838,(R Z5720 u107 107),(R (R u84 (R (R Z1022 u68 68) u82 82) 84) u116 116)⟩,⟨(R (R Z1495 u94 94) u125 125),Z3427,(R (R Z6980 u70 70) u116 116),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u71 Z2010 71),(R (R Z4832 u76 76) u96 96),(R Z7749 u28 28),(R u71 Z2010 71)⟩⟩,⟨⟨Z547,(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R Z5441 u96 96),Z547⟩,⟨Z1129,(R (R Z2927 u116 116) u118 118),(R Z5794 u107 107),Z1129⟩,⟨(R u98 (R u66 Z1756 66) 98),(R (R Z3999 u76 76) u96 96),(R (R Z7133 u28 28) u74 74),(R u98 (R u66 Z1756 66) 98)⟩,⟨Z2075,(R (R Z4870 u76 76) u107 107),(R Z7779 u31 31),Z2075⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z2620,(R Z5605 u96 96),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R Z1205 u20 20),(R u57 Z3022 57),(R (R (R Z6738 u28 28) u68 68) u74 74),(R Z1205 u20 20)⟩,⟨Z1827,Z4359,(R Z7322 u28 28),Z1827⟩,⟨Z2194,Z4942,Z2194,Z2194⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z2290 u76 76) u107 107) u112 112),(R Z5281 u107 107),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u1 Z814 1),(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z5676 u107 107),(R u1 Z814 1)⟩,⟨(R Z1388 u75 75),Z3351,(R Z6878 u68 68),(R Z1388 u75 75)⟩,⟨(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R Z4778 u76 76),(R Z7592 u28 28),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166)⟩⟩,⟨⟨(R u71 Z370 71),(R u63 Z2413 63),(R Z5354 u107 107),(R u71 Z370 71)⟩,⟨Z1051,Z2852,(R Z5753 u107 107),Z1051⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z3519,(R Z7021 u70 70),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R u71 Z2018 71),(R (R Z4836 u76 76) u96 96),(R Z7753 u28 28),(R u71 Z2018 71)⟩⟩,⟨⟨Z555,(R u57 Z2518 57),Z5461,Z555⟩,⟨(R u7 Z1141 7),(R u57 Z2947 57),(R Z5809 u107 107),(R u7 Z1141 7)⟩,⟨Z1787,Z4055,(R (R Z7192 u28 28) u75 75),Z1787⟩,⟨(R Z2081 u112 112),(R (R Z4874 u76 76) u107 107),(R (R Z7792 u31 31) u116 116),(R Z2081 u112 112)⟩⟩,⟨⟨(R (R (R (R Z703 u70 70) u74 74) u94 94) u110 110),(R Z2661 u116 116),(R (R Z5619 u96 96) u107 107),(R (R (R (R Z703 u70 70) u74 74) u94 94) u110 110)⟩,⟨(R Z1232 u96 96),(R u57 Z3033 57),(R (R (R Z6839 u28 28) u31 31) u68 68),(R Z1232 u96 96)⟩,⟨Z1837,Z4411,(R Z7449 u28 28),Z1837⟩,⟨Z2207,(R Z4986 u96 96),Z2207,Z2207⟩⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R (R Z2316 u46 46) u61 61) u173 173),Z5288,(R u7 Z317 7)⟩,⟨(R Z940 u20 20),(R (R Z2766 u118 118) u125 125),Z5695,(R Z940 u20 20)⟩,⟨(R u84 Z1429 84),Z3375,(R Z6959 u70 70),(R u84 Z1429 84)⟩,⟨(R u7 Z1981 7),(R Z4803 u76 76),(R Z7596 u28 28),(R u7 Z1981 7)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z2453 u79 79) u107 107) u127 127),Z5378,(R u1 Z398 1)⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z2876 u127 127),Z5766,(R (R Z1072 u69 69) u81 81)⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),Z3661,(R (R (R Z7043 u28 28) u74 74) u75 75),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R u71 Z2023 71),(R Z4846 u76 76),(R Z7763 u28 28),(R u71 Z2023 71)⟩⟩,⟨⟨Z599,Z2560,(R Z5479 u107 107),Z599⟩,⟨(R u71 Z1167 71),(R u121 Z2957 121),Z5828,(R u71 Z1167 71)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u107 107),Z4091,(R (R Z7253 u28 28) u75 75),(R (R (R Z1815 u67 67) u97 97) u107 107)⟩,⟨(R u57 Z2089 57),(R Z4891 u76 76),Z7827,(R u57 Z2089 57)⟩⟩,⟨⟨(R u7 Z714 7),Z2668,(R (R Z5623 u96 96) u107 107),(R u7 Z714 7)⟩,⟨(R u57 Z1248 57),Z3071,(R (R Z6845 u28 28) u68 68),(R u57 Z1248 57)⟩,⟨(R u98 Z1855 98),(R Z4455 u96 96),(R Z7457 u31 31),(R u98 Z1855 98)⟩,⟨(R u48 Z2247 48),Z5019,(R u48 Z2247 48),(R u48 Z2247 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u48 Z2254 48),Z5218,(R u7 (R u1 Z100 1) 7)⟩,⟨Z770,Z2677,(R Z5644 u96 96),Z770⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z6864 u68 68),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z1900,Z4631,(R Z7486 u116 116),Z1900⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z2344 u110 110) u125 125),(R Z5318 u107 107),(R u7 Z336 7)⟩,⟨(R (R u84 (R (R Z1019 u68 68) u82 82) 84) u116 116),(R u63 Z2827 63),Z5712,(R (R u84 (R (R Z1019 u68 68) u82 82) 84) u116 116)⟩,⟨(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),Z3413,(R Z6970 u70 70),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R u7 Z1996 7),(R Z4811 u76 76),(R (R Z7738 u28 28) u31 31),(R u7 Z1996 7)⟩⟩,⟨⟨Z503,(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),Z5413,Z503⟩,⟨(R (R (R Z1126 u70 70) u94 94) u118 118),(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z5790 u107 107),(R (R (R Z1126 u70 70) u94 94) u118 118)⟩,⟨(R u98 Z1752 98),Z3866,(R (R Z7097 u28 28) u74 74),(R u98 Z1752 98)⟩,⟨(R u48 Z2047 48),(R Z4860 u76 76),(R (R Z7768 u28 28) u116 116),(R u48 Z2047 48)⟩⟩,⟨⟨Z653,(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),(R Z5519 u96 96),Z653⟩,⟨Z1182,Z3018,Z5858,Z1182⟩,⟨Z1824,(R Z4219 u107 107),(R (R Z7261 u31 31) u75 75),Z1824⟩,⟨(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),(R Z4898 u76 76),(R Z7849 u116 116),(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R u48 Z2261 48),Z5273,(R Z166 u20 20)⟩,⟨(R u48 Z778 48),Z2719,(R Z5672 u107 107),(R u48 Z778 48)⟩,⟨Z1341,(R u128 (R u126 Z3301 126) 128),(R Z6874 u68 68),Z1341⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z4749 u76 76),(R (R Z7588 u28 28) u31 31),(R (R Z1920 u69 69) u97 97)⟩⟩,⟨⟨(R u7 Z343 7),(R u48 Z2402 48),(R Z5349 u96 96),(R u7 Z343 7)⟩,⟨Z1023,(R u63 Z2842 63),(R Z5723 u107 107),Z1023⟩,⟨(R (R Z1496 u94 94) u125 125),Z3441,(R (R Z7003 u31 31) u70 70),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u71 Z2012 71),(R (R Z4833 u76 76) u96 96),(R Z7750 u28 28),(R u71 Z2012 71)⟩⟩,⟨⟨Z548,Z2507,(R Z5445 u107 107),Z548⟩,⟨(R u7 Z1132 7),(R u57 Z2940 57),(R Z5802 u107 107),(R u7 Z1132 7)⟩,⟨(R u98 (R u66 Z1757 66) 98),(R Z4031 u76 76),(R (R Z7134 u28 28) u74 74),(R u98 (R u66 Z1757 66) 98)⟩,⟨(R Z2077 u112 112),(R (R Z4871 u76 76) u107 107),(R Z7787 u31 31),(R Z2077 u112 112)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z2623,(R Z5606 u96 96),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1215 84),(R u63 (R u57 Z3029 57) 63),(R (R (R Z6754 u28 28) u68 68) u75 75),(R u84 Z1215 84)⟩,⟨Z1828,(R Z4371 u96 96),(R Z7413 u28 28),Z1828⟩,⟨Z2196,Z4977,Z2196,Z2196⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z2293 u76 76) u107 107) u112 112),(R Z5282 u107 107),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u1 Z817 1),(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z5677 u107 107),(R u1 Z817 1)⟩,⟨(R Z1391 u75 75),Z3352,(R (R Z6879 u68 68) u116 116),(R Z1391 u75 75)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z4782 u76 76),(R Z7593 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R (R Z2450 u79 79) u107 107) u112 112) u127 127),Z5360,(R u1 Z389 1)⟩,⟨Z1058,Z2854,(R Z5756 u107 107),Z1058⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z3546,(R (R Z7025 u70 70) u116 116),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨(R u71 Z2019 71),(R Z4838 u76 76),(R Z7759 u28 28),(R u71 Z2019 71)⟩⟩,⟨⟨Z557,(R u121 Z2535 121),(R Z5464 u107 107),Z557⟩,⟨(R u7 Z1145 7),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z5812 u107 107),(R u7 Z1145 7)⟩,⟨Z1788,Z4067,(R (R Z7217 u28 28) u75 75),Z1788⟩,⟨(R Z2082 u112 112),(R Z4879 u76 76),Z7823,(R Z2082 u112 112)⟩⟩,⟨⟨(R (R (R (R Z704 u70 70) u74 74) u94 94) u110 110),(R Z2662 u116 116),(R (R Z5620 u96 96) u107 107),(R (R (R (R Z704 u70 70) u74 74) u94 94) u110 110)⟩,⟨Z1235,(R u121 Z3046 121),(R (R Z6841 u28 28) u68 68),Z1235⟩,⟨Z1838,(R Z4427 u96 96),(R (R Z7451 u28 28) u116 116),Z1838⟩,⟨Z2242,(R Z4989 u96 96),Z2242,Z2242⟩⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R (R Z2318 u46 46) u61 61) u173 173),Z5289,(R u71 Z321 71)⟩,⟨(R u84 Z948 84),(R (R Z2767 u118 118) u125 125),Z5696,(R u84 Z948 84)⟩,⟨(R u84 Z1435 84),Z3382,(R (R Z6961 u28 28) u70 70),(R u84 Z1435 84)⟩,⟨(R u7 Z1987 7),(R (R Z4804 u76 76) u107 107),(R Z7646 u28 28),(R u7 Z1987 7)⟩⟩,⟨⟨Z452,(R u48 Z2459 48),(R Z5385 u107 107),Z452⟩,⟨(R Z1073 u69 69),(R Z2877 u127 127),Z5779,(R Z1073 u69 69)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3756,(R (R Z7072 u28 28) u74 74),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2030,(R Z4847 u76 76),(R (R Z7764 u28 28) u116 116),Z2030⟩⟩,⟨⟨Z621,(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),Z5483,Z621⟩,⟨(R u71 Z1169 71),(R u121 Z2961 121),Z5829,(R u71 Z1169 71)⟩,⟨(R (R Z1816 u67 67) u107 107),Z4103,(R (R Z7254 u28 28) u75 75),(R (R Z1816 u67 67) u107 107)⟩,⟨(R u57 Z2095 57),(R Z4892 u76 76),(R Z7828 u116 116),(R u57 Z2095 57)⟩⟩,⟨⟨(R u7 Z716 7),Z2669,(R Z5627 u96 96),(R u7 Z716 7)⟩,⟨(R u121 Z1265 121),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R Z6846 u28 28) u68 68) u116 116),(R u121 Z1265 121)⟩,⟨(R (R Z1869 u68 68) u116 116),(R Z4459 u96 96),(R Z7458 u31 31),(R (R Z1869 u68 68) u116 116)⟩,⟨(R u48 Z2248 48),(R Z5027 u107 107),(R u48 Z2248 48),(R u48 Z2248 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10445 ok10445)
