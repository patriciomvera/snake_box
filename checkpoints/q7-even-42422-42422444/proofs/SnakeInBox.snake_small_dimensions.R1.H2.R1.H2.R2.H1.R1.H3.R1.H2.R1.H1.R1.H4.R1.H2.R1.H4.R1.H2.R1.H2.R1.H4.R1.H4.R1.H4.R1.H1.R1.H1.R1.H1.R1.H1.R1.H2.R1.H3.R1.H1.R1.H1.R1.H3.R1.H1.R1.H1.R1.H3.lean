import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s29869 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 11543314476) (lf 155653) (lf 155653)) (node (lf 8707655931444491223180) (lf 100060390408244) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 50033349713947) (lf 137999849930790) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227925) (lf 1044925284241145888) (lf 3227925) (lf 3227925))) (node (node (lf 647185) (lf 16643981398) (lf 647185) (lf 647185)) (node (lf 34638576050203) (lf 981884780365398070) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181459491) (lf 936830091722391560) (lf 7181459491) (lf 7181459491)) (node (lf 3522881) (lf 1071957877524906022) (lf 3522881) (lf 3522881))) (node (node (lf 18143888236565) (lf 918820093004709916) (lf 18143888236565) (lf 18143888236565)) (node (lf 13758931077) (lf 1008926169741606984) (lf 13758931077) (lf 13758931077)) (node (lf 7315693645) (lf 130857453862920) (lf 7315693645) (lf 7315693645)) (node (lf 3359091) (lf 1044949475913236548) (lf 3359091) (lf 3359091))) (node (node (lf 1351717) (lf 1026940568519524392) (lf 1351717) (lf 1351717)) (node (lf 1062962225558880396) (lf 16846225416) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 206716307161204) (lf 909804095509413900) (lf 206716307161204) (lf 206716307161204)) (lf 123151745187851))) (node (node (node (lf 1597603) (lf 15435874356) (lf 1597603) (lf 1597603)) (node (lf 26941055115281) (lf 1026926274868150324) (lf 26941055115281) (lf 26941055115281)) (node (lf 6241869901) (lf 1130511270421233712) (lf 6241869901) (lf 6241869901)) (node (lf 3178785) (lf 8191327234213792120864) (lf 3178785) (lf 3178785))) (node (node (lf 1543675923) (lf 85765396955164) (lf 1543675923) (lf 1543675923)) (node (lf 12886466742) (lf 1035933474257109050) (lf 12886466742) (lf 12886466742)) (node (lf 128108474179749) (lf 792723697592205320) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244363) (lf 936849889374634032) (lf 3244363) (lf 3244363))) (node (node (lf 103914654638229) (lf 819749693805658152) (lf 103914654638229) (lf 103914654638229)) (node (lf 48933166964745) (lf 9150566957436944203852) (lf 48933166964745) (lf 48933166964745)) (node (lf 1958118) (lf 1044916486805815308) (lf 1958118) (lf 1958118)) (node (lf 3416479) (lf 1044957173300052048) (lf 3416479) (lf 3416479))) (node (node (lf 56628540153895) (lf 94565113954348) (lf 56628540153895) (lf 56628540153895)) (node (lf 6510223437) (lf 1130494775867523092) (lf 6510223437) (lf 6510223437)) (node (lf 893021) (lf 1044925283435839508) (lf 893021) (lf 893021)) (lf 1008911876090232843))) (node (node (node (lf 13221666949) (lf 15301640250) (lf 13221666949) (lf 13221666949)) (node (lf 12282388627) (lf 123151745466420) (lf 12282388627) (lf 12282388627)) (node (lf 15034212570) (lf 999903578733396030) (lf 15034212570) (lf 15034212570)) (node (lf 3309867) (lf 882806693040783396) (lf 3309867) (lf 3309867))) (node (node (lf 14161240211) (lf 85766739230748) (lf 14161240211) (lf 14161240211)) (node (lf 106115557171361) (lf 119853881704506) (lf 106115557171361) (lf 106115557171361)) (node (lf 135805726957799) (lf 96761721257992) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391835) (lf 936853188446388286) (lf 3391835) (lf 3391835))) (node (node (lf 6375596055) (lf 112155286732840) (lf 6375596055) (lf 6375596055)) (node (lf 119860459299010) (lf 1008926170412744794) (lf 119860459299010) (lf 119860459299010)) (node (lf 679987) (lf 8781343810401557757964) (lf 679987) (lf 679987)) (lf 475147)) (node (node (lf 1400875) (lf 7527136367765052981292) (lf 1400875) (lf 1400875)) (node (lf 14698569923) (lf 1130493676758532122) (lf 14698569923) (lf 14698569923)) (node (lf 17249018049) (lf 747680006213517334) (lf 17249018049) (lf 17249018049)) (lf 1117012562409111563))) (node (node (node (lf 614411) (lf 15033172040) (lf 614411) (lf 614411)) (node (lf 101717107859607) (lf 1026920777309962294) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025179297) (lf 1130534361910591562) (lf 123710025179297) (lf 123710025179297)) (node (lf 3359035) (lf 1044957170347261988) (lf 3359035) (lf 3359035))) (node (node (lf 12215050386) (lf 864776895194464284) (lf 12215050386) (lf 12215050386)) (node (lf 6644392003) (lf 981890278997311552) (lf 6644392003) (lf 6644392003)) (node (lf 59930564976683) (lf 107756837699592) (lf 59930564976683) (lf 59930564976683)) (node (lf 3408231) (lf 127557845844056) (lf 3408231) (lf 3408231))) (node (node (lf 1335331) (lf 981890277923356712) (lf 1335331) (lf 1335331)) (node (lf 100344827939109294114947140) (lf 137998641561608) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2023543) (lf 8191102043237306908684) (lf 2023543) (lf 2023543)) (lf 3489988619)) (node (node (lf 11068532859376786243596) (lf 918828889097732140) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1777753) (lf 1130507970812559392) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 7674566195271317061658) (lf 3293449) (lf 3293449)) (lf 136349911810076)))) (node (node (node (node (lf 155659) (lf 125355869110316) (lf 155659) (lf 155659)) (node (lf 1450155) (lf 1008906378532012084) (lf 1450155) (lf 1450155)) (node (lf 12765561280206010400794) (lf 1130525563401519142) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227927) (lf 882806692772347936) (lf 3227927) (lf 3227927))) (node (node (lf 9961593097067841011718) (lf 14630600794) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1414162721943142426) (lf 8265123229802647207990) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007363) (lf 792716001010696200) (lf 15504007363) (lf 15504007363)) (node (lf 3227973) (lf 936839987327451174) (lf 3227973) (lf 3227973))) (node (node (lf 51129237069837) (lf 1026906483659030556) (lf 51129237069837) (lf 51129237069837)) (node (lf 47833655337027) (lf 1026943867054456904) (lf 47833655337027) (lf 47833655337027)) (node (lf 15906676909) (lf 6051198665889813790732) (lf 15906676909) (lf 15906676909)) (node (lf 3252619) (lf 127556905418822) (lf 3252619) (lf 3252619))) (node (node (lf 55528357437477) (lf 1035951066443415592) (lf 55528357437477) (lf 55528357437477)) (node (lf 6376005711) (lf 1130493675819008012) (lf 6376005711) (lf 6376005711)) (node (lf 136905775456473) (lf 6051225691885624573972) (lf 136905775456473) (lf 136905775456473)) (lf 105557411708939))) (node (node (node (lf 1409359877) (lf 105565330604086) (lf 1409359877) (lf 1409359877)) (node (lf 4362477609) (lf 5771952180) (lf 4362477609) (lf 4362477609)) (node (lf 6241755165) (lf 1130525564072607792) (lf 6241755165) (lf 6241755165)) (node (lf 3326241) (lf 7674593222366639472676) (lf 3326241) (lf 3326241))) (node (node (lf 1812127763) (lf 918820090991149084) (lf 1812127763) (lf 1812127763)) (node (lf 175926223028256) (lf 7114129466) (lf 175926223028256) (lf 175926223028256)) (node (lf 1044961022799544484) (lf 936838887815544840) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3391821) (lf 7969876242132420296752) (lf 3391821) (lf 3391821))) (node (node (lf 846764701413228692) (lf 918828887084204072) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 48933703852041) (lf 9150593979034708475980) (lf 48933703852041) (lf 48933703852041)) (node (lf 202317522370608) (lf 6051225687487578062860) (lf 202317522370608) (lf 202317522370608)) (lf 3539325)) (node (node (lf 10847144912192639614982) (lf 7527091331768779194412) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 101553310987325458780586000) (lf 1130534358286712852) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056381) (lf 936830091722801172) (lf 2056381) (lf 2056381)) (lf 981896874993221639))) (node (node (node (lf 188423) (lf 12885491776) (lf 188423) (lf 188423)) (node (lf 1387172460461703188) (lf 1026940568519524404) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1827034) (lf 1130517868833275972) (lf 1827034) (lf 1827034)) (node (lf 3457325) (lf 999900283352629284) (lf 3457325) (lf 3457325))) (node (node (lf 10537312403) (lf 1026906483658752028) (lf 10537312403) (lf 10537312403)) (node (lf 141300197695649) (lf 125351439925306) (lf 141300197695649) (lf 141300197695649)) (node (lf 135805726941351) (lf 104465953177608) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539291) (lf 936856486981271620) (lf 3539291) (lf 3539291))) (node (node (lf 53328528777233) (lf 100060390408232) (lf 53328528777233) (lf 53328528777233)) (node (lf 14631395522) (lf 1035947768177016922) (lf 14631395522) (lf 14631395522)) (node (lf 2023635) (lf 720652910891106316) (lf 2023635) (lf 2023635)) (lf 704523)) (node (node (lf 10994736881380184383498) (lf 864785693569187884) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 14161584277) (lf 138001058578458) (lf 14161584277) (lf 14161584277)) (node (lf 3195139) (lf 8191147084731138834454) (lf 3195139) (lf 3195139)) (lf 10469310492))) (node (node (node (lf 81000833945388945089052676) (lf 16643981384) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135802505322647) (lf 8265006136212335362102) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622460577) (lf 1130534362850115672) (lf 123709622460577) (lf 123709622460577)) (node (lf 3506491) (lf 792724798580326438) (lf 3506491) (lf 3506491))) (node (node (lf 50031738740763) (lf 864776897476165660) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161633475) (lf 112155958018120) (lf 14161633475) (lf 14161633475)) (node (lf 13355938164705535475786) (lf 127556502716424) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3391851) (lf 972881979022819390) (lf 3391851) (lf 3391851))) (node (node (lf 6644097059) (lf 112155286896680) (lf 6644097059) (lf 6644097059)) (node (lf 100344827939109294114897932) (lf 137999715434504) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8121147447) (lf 765688907164893196) (lf 8121147447) (lf 8121147447)) (lf 112155286634503)) (node (node (lf 95119232770189) (lf 94565114232876) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769417) (lf 1130534359092019232) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244301) (lf 7969741122048971030554) (lf 3244301) (lf 3244301)) (lf 12885426216)))) (node (node (node (node (lf 548883) (lf 475188) (lf 548883) (lf 548883)) (node (lf 1400999) (lf 119852807700532) (lf 1400999) (lf 1400999)) (node (lf 122610245001371) (lf 1130511270018580522) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162395) (lf 936836688792567840) (lf 3162395) (lf 3162395))) (node (node (lf 5435957261) (lf 15033253984) (lf 5435957261) (lf 5435957261)) (node (lf 1564735) (lf 8486511180285328752694) (lf 1564735) (lf 1564735)) (node (lf 13134604257418382426148) (lf 101165404733448) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3227975) (lf 1044949473899970598) (lf 3227975) (lf 3227975))) (node (node (lf 10478164982626875817996) (lf 8486484144393913319452) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 98531217785703672605851654) (lf 981896874993303628) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960551) (lf 828743704692031500) (lf 7449960551) (lf 7449960551)) (node (lf 3449251) (lf 999917870841004102) (lf 3449251) (lf 3449251))) (node (node (lf 125905692565637) (lf 94561892728876) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449731147) (lf 1130507969470382092) (lf 7449731147) (lf 7449731147)) (node (lf 141303956185273) (lf 7674539170375017906196) (lf 141303956185273) (lf 141303956185273)) (lf 119852807700491))) (node (node (node (lf 4630618117) (lf 125356540198966) (lf 4630618117) (lf 4630618117)) (node (lf 12953460909) (lf 126450682888244) (lf 12953460909) (lf 12953460909)) (node (lf 53332690001999) (lf 114361558278224) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260711) (lf 7969759141945038684196) (lf 3260711) (lf 3260711))) (node (node (lf 10134659219) (lf 85769020833820) (lf 10134659219) (lf 10134659219)) (node (lf 106115691421857) (lf 1035940071326974010) (lf 106115691421857) (lf 106115691421857)) (node (lf 61029808365639) (lf 882796790993436680) (lf 61029808365639) (lf 61029808365639)) (node (lf 3244369) (lf 999895880608301104) (lf 3244369) (lf 3244369))) (node (node (lf 2214846491) (lf 1026915279751708712) (lf 2214846491) (lf 2214846491)) (node (lf 1663051) (lf 119853881704534) (lf 1663051) (lf 1663051)) (node (lf 974965) (lf 828747003226963980) (lf 974965) (lf 974965)) (lf 3441023)) (node (node (lf 126456052375714) (lf 819749697295401004) (lf 126456052375714) (lf 126456052375714)) (node (lf 15034097868) (lf 1130496975025029142) (lf 15034097868) (lf 15034097868)) (node (lf 140754267504828) (lf 7010456384819777716246) (lf 140754267504828) (lf 140754267504828)) (lf 126450683002891))) (node (node (node (lf 40134926016521) (lf 123158187999296) (lf 40134926016521) (lf 40134926016521)) (node (lf 34638307581975) (lf 1035951066443415604) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690018337) (lf 138002265882694) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260721) (lf 7969876235535350530084) (lf 3260721) (lf 3260721))) (node (node (lf 47832447049751) (lf 8412535038512355262492) (lf 47832447049751) (lf 47832447049751)) (node (lf 9445602264933595545760) (lf 981890277923422272) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1108013067185963174) (lf 114361557975048) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3440993) (lf 114361557975110) (lf 3440993) (lf 3440993))) (node (node (lf 87046201075363972919820304) (lf 100062672109608) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 44535388921869) (lf 1035951066711900256) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056371) (lf 6493992581253686394892) (lf 2056371) (lf 2056371)) (lf 868363)) (node (node (lf 26941055131685) (lf 1026915279751938092) (lf 26941055131685) (lf 26941055131685)) (node (lf 14094467220) (lf 1130514567479771162) (lf 14094467220) (lf 14094467220)) (node (lf 3318163) (lf 7969849206241004863510) (lf 3318163) (lf 3318163)) (lf 105563585773596))) (node (node (node (lf 112711552835717) (lf 125358016593996) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076626847213796245654) (lf 981884780365283382) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1153045214564843680) (lf 666609712007053320) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3244351) (lf 855785095410728998) (lf 3244351) (lf 3244351))) (node (node (lf 85232590957989897410068490) (lf 1008892084880998428) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530505150531) (lf 1035940071326974024) (lf 55530505150531) (lf 55530505150531)) (node (lf 1941613) (lf 15569829896) (lf 1941613) (lf 1941613)) (node (lf 3539307) (lf 8191327250706466537534) (lf 3539307) (lf 3539307))) (node (node (lf 11476967587) (lf 981896874993221672) (lf 11476967587) (lf 11476967587)) (node (lf 130305886871749) (lf 16845832200) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986798679) (lf 8781415867995595816972) (lf 7986798679) (lf 7986798679)) (lf 100059182432267)) (node (node (lf 97318390243469) (lf 981879283881033772) (lf 97318390243469) (lf 97318390243469)) (node (lf 12691900407449987498056) (lf 138001058660388) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3162383) (lf 7674611231267590848538) (lf 3162383) (lf 3162383)) (lf 14630469672)))) (node (node (node (node (lf 1335429) (lf 704564) (lf 1335429) (lf 1335429)) (node (lf 1958055) (lf 918839882200645684) (lf 1958055) (lf 1958055)) (node (lf 1126021967331803290) (lf 1130525563669954602) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293467) (lf 8191264183819008819232) (lf 3293467) (lf 3293467))) (node (node (lf 3288604689) (lf 15435907174) (lf 3288604689) (lf 3288604689)) (node (lf 4228341815) (lf 918839882200645690) (lf 4228341815) (lf 4228341815)) (node (lf 128108474425541) (lf 936836688792256520) (lf 128108474425541) (lf 128108474425541)) (node (lf 3457353) (lf 7969786166841337839658) (lf 3457353) (lf 3457353))) (node (node (lf 86322065875085) (lf 9150593952646429409308) (lf 86322065875085) (lf 86322065875085)) (node (lf 48933166964805) (lf 8265123241897275113548) (lf 48933166964805) (lf 48933166964805)) (node (lf 909391) (lf 7453151215494289850380) (lf 909391) (lf 909391)) (node (lf 3187075) (lf 8191327257303536304202) (lf 3187075) (lf 3187075))) (node (node (lf 125355399856260) (lf 94563771777068) (lf 125355399856260) (lf 125355399856260)) (node (lf 1712209) (lf 1130534357749841932) (lf 1712209) (lf 1712209)) (node (lf 1153058410315186360) (lf 7231844334202947633172) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 918839882200645643))) (node (node (node (lf 10000375941) (lf 13690830906) (lf 10000375941) (lf 10000375941)) (node (lf 3959857203) (lf 1026932871938015284) (lf 3959857203) (lf 3959857203)) (node (lf 6376087583) (lf 1130511271360757822) (lf 6376087583) (lf 6376087583)) (node (lf 3162411) (lf 7674638258362913259556) (lf 3162411) (lf 3162411))) (node (node (lf 10403111059) (lf 8264916049926136627228) (lf 10403111059) (lf 10403111059)) (node (lf 106115691323553) (lf 7114244154) (lf 106115691323553) (lf 106115691323553)) (node (lf 13208400242012121219110) (lf 127554489204744) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3178841) (lf 1044949474571059248) (lf 3178841) (lf 3178841))) (node (node (lf 2080595991) (lf 100059182432296) (lf 2080595991) (lf 2080595991)) (node (lf 99739700883462732043010058) (lf 1117018059967332438) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974931) (lf 7453178237092054122508) (lf 974931) (lf 974931)) (lf 327687)) (node (node (lf 26940786647049) (lf 981879282807029804) (lf 26940786647049) (lf 26940786647049)) (node (lf 5839151123) (lf 1130514567211335702) (lf 5839151123) (lf 5839151123)) (node (lf 210014640652382) (lf 7969732112650693017622) (lf 210014640652382) (lf 210014640652382)) (lf 1026940568519524359))) (node (node (node (lf 9740205152083120300038) (lf 136352327729216) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 101717107957927) (lf 100060390441014) (lf 101717107957927) (lf 101717107957927)) (node (lf 12986944728738600517712) (lf 138004682096710) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3473717) (lf 1044946175230820388) (lf 3473717) (lf 3473717))) (node (node (lf 12215050386) (lf 981870486714007580) (lf 12215050386) (lf 12215050386)) (node (lf 1597507) (lf 8412634137495366893632) (lf 1597507) (lf 1597507)) (node (lf 15638249700) (lf 104458302767112) (lf 15638249700) (lf 15638249700)) (node (lf 3391845) (lf 936859785516154954) (lf 3391845) (lf 3391845))) (node (node (lf 15033704604) (lf 126450682773544) (lf 15033704604) (lf 15033704604)) (node (lf 51132727140421) (lf 138001460928574) (lf 51132727140421) (lf 51132727140421)) (node (lf 1126035161941164210) (lf 7969732107153134878732) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 864776894657298443)) (node (node (lf 26941055082509) (lf 8043699245025388494892) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106488855) (lf 1130534358689366042) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178761) (lf 6051252716781923729434) (lf 3178761) (lf 3178761)) (lf 123155772080156))) (node (node (node (lf 112161729912964) (lf 15033172054) (lf 112161729912964) (lf 112161729912964)) (node (lf 12886417590) (lf 8043699250522946633782) (lf 12886417590) (lf 12886417590)) (node (lf 7181475939) (lf 999876089398525960) (lf 7181475939) (lf 7181475939)) (node (lf 3375425) (lf 936849888703545382) (lf 3375425) (lf 3375425))) (node (node (lf 14631010459) (lf 8043699236229295472668) (lf 14631010459) (lf 14631010459)) (node (lf 13758931139) (lf 125351037157448) (lf 13758931139) (lf 13758931139)) (node (lf 7315742765) (lf 127557308121096) (lf 7315742765) (lf 7315742765)) (node (lf 3441009) (lf 999906875724578884) (lf 3441009) (lf 3441009))) (node (node (lf 15235080355) (lf 112157300195368) (lf 15235080355) (lf 15235080355)) (node (lf 130306155323533) (lf 138002265882632) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712130743) (lf 8191147079233580695564) (lf 16712130743) (lf 16712130743)) (lf 112155286732811)) (node (node (lf 103915460010125) (lf 1008900881645305900) (lf 103915460010125) (lf 103915460010125)) (node (lf 52233044189259) (lf 101166210785318) (lf 52233044189259) (lf 52233044189259)) (node (lf 3293455) (lf 127553684160538) (lf 3293455) (lf 3293455)) (lf 868392))))) (node (node (node (node (node (lf 286725) (lf 11543429164) (lf 286725) (lf 286725)) (node (lf 8707709976289488486540) (lf 918834384642424884) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12765570287955625001034) (lf 1130514568285077542) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3277077) (lf 828753601639006240) (lf 3277077) (lf 3277077))) (node (node (lf 253963) (lf 123159932829786) (lf 253963) (lf 253963)) (node (lf 1414164371814629418) (lf 1008906378532274230) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15504023779) (lf 127553281097736) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 882796791127900198) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236557) (lf 9150503880653881835548) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840311429) (lf 1026940568519524424) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315693613) (lf 5534689831825006821388) (lf 7315693613) (lf 7315693613)) (node (lf 3391859) (lf 1044957172494745668) (lf 3391859) (lf 3391859))) (node (node (lf 29139809902627) (lf 119853881704488) (lf 29139809902627) (lf 29139809902627)) (node (lf 1062963875027648652) (lf 138004682096648) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1693419988264583256) (lf 7674755338759085572108) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 125351036878859))) (node (node (node (lf 106663500726404) (lf 868404) (lf 106663500726404) (lf 106663500726404)) (node (lf 3288703017) (lf 1035933474257109044) (lf 3288703017) (lf 3288703017)) (node (lf 6241869853) (lf 138000521019440) (lf 6241869853) (lf 6241869853)) (node (lf 3211553) (lf 1044957170078826528) (lf 3211553) (lf 3211553))) (node (node (lf 1812111379) (lf 819740897712603164) (lf 1812111379) (lf 1812111379)) (node (lf 1581121) (lf 105560230330426) (lf 1581121) (lf 1581121)) (node (lf 130307497435301) (lf 101166075904008) (lf 130307497435301) (lf 130307497435301)) (node (lf 3293515) (lf 127555698294832) (lf 3293515) (lf 3293515))) (node (node (lf 103914654638221) (lf 94561892663336) (lf 103914654638221) (lf 103914654638221)) (node (lf 48933703852101) (lf 8412724216084984234060) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449976913) (lf 8781316788803793485836) (lf 7449976913) (lf 7449976913)) (node (lf 3441021) (lf 1044957173836922968) (lf 3441021) (lf 3441021))) (node (node (lf 10846928731713944436742) (lf 819749694074175532) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 6510223433) (lf 1130496974890811412) (lf 6510223433) (lf 6510223433)) (node (lf 208914994790492) (lf 828753600833699860) (lf 208914994790492) (lf 208914994790492)) (lf 105560230330379))) (node (node (node (lf 13221798021) (lf 15435874362) (lf 13221798021) (lf 13221798021)) (node (lf 100067571941522) (lf 125351037157428) (lf 100067571941522) (lf 100067571941522)) (node (lf 15034212570) (lf 1130525565012131902) (lf 15034212570) (lf 15034212570)) (node (lf 3375405) (lf 101166076182564) (lf 3375405) (lf 3375405))) (node (node (lf 1220629) (lf 918820090991247388) (lf 1220629) (lf 1220629)) (node (lf 106115557105825) (lf 1117012562409111610) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407277777063) (lf 936845484885409800) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440987) (lf 1071961177267748926) (lf 3440987) (lf 3440987))) (node (node (lf 6375858207) (lf 5771788328) (lf 6375858207) (lf 6375858207)) (node (lf 13691871426) (lf 9150593986731289870426) (lf 13691871426) (lf 13691871426)) (node (lf 13651122103079349665842) (lf 6051252709085342334988) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 12885426187)) (node (node (lf 58827831877675) (lf 864785692227010604) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698569875) (lf 1130494776270176282) (lf 14698569875) (lf 14698569875)) (node (lf 17248821441) (lf 828759098526138390) (lf 17248821441) (lf 17248821441)) (lf 123152416636939))) (node (node (node (lf 1155085) (lf 15301640264) (lf 1155085) (lf 1155085)) (node (lf 135802102669479) (lf 100062672142390) (lf 135802102669479) (lf 135802102669479)) (node (lf 141302345490641) (lf 999913474338046032) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391803) (lf 1071984265669754916) (lf 3391803) (lf 3391803))) (node (node (lf 1269787) (lf 864776896133988380) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 9150566950839874437184) (lf 13624713411) (lf 13624713411)) (node (lf 61030076801067) (lf 936856480001851400) (lf 61030076801067) (lf 61030076801067)) (node (lf 3424615) (lf 1071978769453793374) (lf 3424615) (lf 3424615))) (node (node (lf 2617548835) (lf 1008911876090232872) (lf 2617548835) (lf 2617548835)) (node (lf 100344827885064449117683724) (lf 137998775795720) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 991351) (lf 1044926382410612748) (lf 991351) (lf 991351)) (lf 100059182333959)) (node (node (lf 97318390292645) (lf 1008900880974135340) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287348809) (lf 137999447277600) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326217) (lf 7969714100451206758426) (lf 3326217) (lf 3326217)) (lf 11543085096)))) (node (node (node (node (lf 286731) (lf 126455380754476) (lf 286731) (lf 286731)) (node (lf 1450151) (lf 1026920777309929524) (lf 1450151) (lf 1450151)) (node (lf 12765570287405265141786) (lf 1130534359494672422) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277079) (lf 101165807747104) (lf 3277079) (lf 3277079))) (node (node (lf 1140957193) (lf 136354072559706) (lf 1140957193) (lf 1140957193)) (node (lf 12953559213) (lf 8412697182392592056374) (lf 12953559213) (lf 12953559213)) (node (lf 15504007331) (lf 82468069883912) (lf 15504007331) (lf 15504007331)) (node (lf 3342661) (lf 972868784883286054) (lf 3342661) (lf 3342661))) (node (node (lf 18143888187405) (lf 85769021210652) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630151028807) (lf 1035951066443415624) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906480301) (lf 6124985642184786214924) (lf 15906480301) (lf 15906480301)) (node (lf 3375481) (lf 972891874627551302) (lf 3375481) (lf 3375481))) (node (node (lf 55528894308389) (lf 123152416636968) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449747535) (lf 1130494775330652172) (lf 7449747535) (lf 7449747535)) (node (lf 136905775456441) (lf 828747003763834900) (lf 136905775456441) (lf 136905775456441)) (lf 4832313355))) (node (node (node (lf 2483101701) (lf 12214403126) (lf 2483101701) (lf 2483101701)) (node (lf 3288670225) (lf 119852807815220) (lf 3288670225) (lf 3288670225)) (node (lf 1826911) (lf 127555160940592) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 7969741127546529169444) (lf 3162407) (lf 3162407))) (node (node (lf 3422740499) (lf 1008892084880736284) (lf 3422740499) (lf 3422740499)) (node (lf 175926222913568) (lf 981896874993221690) (lf 175926222913568) (lf 175926222913568)) (node (lf 1062975421309026468) (lf 972867685371379720) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3457357) (lf 8191237171017337569328) (lf 3457357) (lf 3457357))) (node (node (lf 846764701413228684) (lf 94563771711528) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12101460473106039095364) (lf 1026932872340865100) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1657385143260282928) (lf 6125012663782550487052) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 3359103)) (node (node (lf 15503515811) (lf 8043600165833586163756) (lf 15503515811) (lf 15503515811)) (node (lf 15034097868) (lf 1130488178931875862) (lf 15034097868) (lf 15034097868)) (node (lf 2105581) (lf 7969930269934786052116) (lf 2105581) (lf 2105581)) (lf 112157300195339))) (node (node (node (lf 319495) (lf 112163071557696) (lf 319495) (lf 319495)) (node (lf 11363716796102272647188) (lf 119853881704500) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1843297) (lf 1130522266879852612) (lf 1843297) (lf 1843297)) (node (lf 3522861) (lf 127555698196516) (lf 3522861) (lf 3522861))) (node (node (lf 10537312389) (lf 7527091322972686172188) (lf 10537312389) (lf 10537312389)) (node (lf 141300197630113) (lf 126450951569466) (lf 141300197630113) (lf 141300197630113)) (node (lf 1108016365787996386) (lf 107764488110088) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3211615) (lf 972885284000301124) (lf 3211615) (lf 3211615))) (node (node (lf 53330676293661) (lf 918834384642424872) (lf 53330676293661) (lf 53330676293661)) (node (lf 1679437) (lf 1117012562409242714) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 7453205258689818394636) (lf 2023603) (lf 2023603)) (lf 14630469639)) (node (node (lf 10994736881380117200906) (lf 9150449846254446313516) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14564237461) (lf 1130507970409906202) (lf 14564237461) (lf 14564237461)) (node (lf 3219847) (lf 936849887629803542) (lf 3219847) (lf 3219847)) (lf 94568469331996))) (node (node (node (lf 81000834017446539126980612) (lf 13690912844) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7010591510958326464662) (lf 864791191127326774) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 141302345375905) (lf 1071978764957499486) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522875) (lf 7674638259462424887334) (lf 3522875) (lf 3522875))) (node (node (lf 85231410240267290920763402) (lf 918820090991411228) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15235375299) (lf 981896874993221704) (lf 15235375299) (lf 15235375299)) (node (lf 13355938164705535475754) (lf 114354578571272) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3441003) (lf 999903577189695550) (lf 3441003) (lf 3441003))) (node (node (lf 3422904355) (lf 5771952168) (lf 3422904355) (lf 3422904355)) (node (lf 114912724082885) (lf 137999849668616) (lf 114912724082885) (lf 114912724082885)) (node (lf 974951) (lf 7453250294686092181516) (lf 974951) (lf 974951)) (lf 112155286634507)) (node (node (lf 130303739125925) (lf 8265123224305089069100) (lf 130303739125925) (lf 130303739125925)) (node (lf 1549291054346977352) (lf 1130494776941264932) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3260685) (lf 7231889373497756303386) (lf 3260685) (lf 3260685)) (lf 589864)))) (node (node (node (node (lf 548899) (lf 12885426228) (lf 548899) (lf 548899)) (node (lf 1564843) (lf 123151745237044) (lf 1564843) (lf 1564843)) (node (lf 120410684874907) (lf 138000118366250) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195163) (lf 972865486348402720) (lf 3195163) (lf 3195163))) (node (node (lf 2214731785) (lf 136354475212896) (lf 2214731785) (lf 2214731785)) (node (lf 35738356244535) (lf 1008906379203444790) (lf 35738356244535) (lf 35738356244535)) (node (lf 13134604253569890156580) (lf 127553683800072) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3260743) (lf 1044957170481479718) (lf 3260743) (lf 3260743))) (node (node (lf 10478164980977407000588) (lf 981870487788011548) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 98531217821735768226848774) (lf 1008918473160179788) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909419) (lf 7010429357724455305228) (lf 909419) (lf 909419)) (node (lf 3473785) (lf 127557845057606) (lf 3473785) (lf 3473785))) (node (node (lf 94569074278532) (lf 864785690750517292) (lf 94569074278532) (lf 94569074278532)) (node (lf 6375989319) (lf 137998105100300) (lf 6375989319) (lf 6375989319)) (node (lf 141303956054201) (lf 7969687075554907602964) (lf 141303956054201) (lf 141303956054201)) (lf 125351036928007))) (node (node (node (lf 2483200005) (lf 12214681654) (lf 2483200005) (lf 2483200005)) (node (lf 12886352044) (lf 112155958018100) (lf 12886352044) (lf 12886352044)) (node (lf 6510338135) (lf 138002669437008) (lf 6510338135) (lf 6510338135)) (node (lf 3309863) (lf 828759099465662500) (lf 3309863) (lf 3309863))) (node (node (lf 10403094675) (lf 774704901304713244) (lf 10403094675) (lf 10403094675)) (node (lf 106115691389105) (lf 112157300195386) (lf 106115691389105) (lf 106115691389105)) (node (lf 56631493189671) (lf 91264163037192) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342673) (lf 127555160555568) (lf 3342673) (lf 3342673))) (node (node (lf 2214846487) (lf 1035922479140667432) (lf 2214846487) (lf 2214846487)) (node (lf 58829979623499) (lf 1117012562409111638) (lf 58829979623499) (lf 58829979623499)) (node (lf 958563) (lf 7010456379322219577356) (lf 958563) (lf 958563)) (lf 3473791)) (node (node (lf 26940786663461) (lf 864785690750566444) (lf 26940786663461) (lf 26940786663461)) (node (lf 1835217) (lf 1130500273559961622) (lf 1835217) (lf 1835217)) (node (lf 7986864191) (lf 8191048005539336503318) (lf 7986864191) (lf 7986864191)) (lf 7114244107))) (node (node (node (lf 9740061023700435124228) (lf 125357211287616) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11437512784544503578662) (lf 1117015860944044084) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332689952801) (lf 138002668585030) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375413) (lf 936838887815823396) (lf 3375413) (lf 3375413))) (node (node (lf 10256632915856606773254) (lf 819740901202378780) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9445602264933595480224) (lf 1026926274868215872) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1108016365787996326) (lf 118759604551688) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3490145) (lf 118759604551750) (lf 3490145) (lf 3490145))) (node (node (lf 10625756967207516225552) (lf 112155286781992) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 51132458688581) (lf 1117018059967381604) (lf 51132458688581) (lf 51132458688581)) (node (lf 1859795) (lf 828752500785184780) (lf 1859795) (lf 1859795)) (lf 16643981319)) (node (node (lf 26941055131661) (lf 1035922479140896812) (lf 26941055131661) (lf 26941055131661)) (node (lf 14497120404) (lf 1130517866014703642) (lf 14497120404) (lf 14497120404)) (node (lf 3449251) (lf 8191210135125922136086) (lf 3449251) (lf 3449251)) (lf 10469572636))) (node (node (node (lf 112711552966797) (lf 13691076684) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653869361651826838) (lf 1008906378532159542) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1153045214162190496) (lf 693631310173929480) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3277119) (lf 882806693175001126) (lf 3277119) (lf 3277119))) (node (node (lf 120407060603027) (lf 1035913683047874588) (lf 120407060603027) (lf 120407060603027)) (node (lf 55530505183301) (lf 112157300195400) (lf 55530505183301) (lf 55530505183301)) (node (lf 893035) (lf 127556905418760) (lf 893035) (lf 893035)) (node (lf 3285391) (lf 1044957172092092478) (lf 3285391) (lf 3285391))) (node (node (lf 12013838499) (lf 1008918473160097832) (lf 12013838499) (lf 12013838499)) (node (lf 112713566560397) (lf 138001460477960) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798647) (lf 828759097855049740) (lf 7986798647) (lf 7986798647)) (lf 3892740107)) (node (node (lf 130304007577765) (lf 9150566939844758159404) (lf 130304007577765) (lf 130304007577765)) (node (lf 16711950553) (lf 1130534359360454692) (lf 16711950553) (lf 16711950553)) (node (lf 3211535) (lf 828759098794573850) (lf 3211535) (lf 3211535)) (lf 15033172008)))) (node (node (node (node (lf 1597573) (lf 14630469684) (lf 1597573) (lf 1597573)) (node (lf 1958079) (lf 105558888153140) (lf 1958079) (lf 1958079)) (node (lf 1126020317460381850) (lf 1130534359763107882) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3375389) (lf 7969930276531855818784) (lf 3375389) (lf 3375389))) (node (node (lf 5436088337) (lf 136354877866086) (lf 5436088337) (lf 5436088337)) (node (lf 4228341791) (lf 981890277923356730) (lf 4228341791) (lf 4228341791)) (node (lf 130307497681093) (lf 972865486348091400) (lf 130307497681093) (lf 130307497681093)) (node (lf 3490121) (lf 855785096081817648) (lf 3490121) (lf 3490121))) (node (node (lf 103914386186389) (lf 1026906484061798428) (lf 103914386186389) (lf 103914386186389)) (node (lf 40136939708425) (lf 8412697194487219961932) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960551) (lf 7674512144379207122956) (lf 7449960551) (lf 7449960551)) (node (lf 3219847) (lf 1044953874362466378) (lf 3219847) (lf 3219847))) (node (node (lf 1026915284114751620) (lf 981879282806980652) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436465225) (lf 1130485979774369812) (lf 5436465225) (lf 5436465225)) (node (lf 1153058410315055288) (lf 720657308937617428) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 105558888153099))) (node (node (node (lf 11074117765) (lf 704570) (lf 11074117765) (lf 11074117765)) (node (lf 3557187603) (lf 1035940071326974004) (lf 3557187603) (lf 3557187603)) (node (lf 6376054863) (lf 138001460543550) (lf 6376054863) (lf 6376054863)) (node (lf 3195179) (lf 7969786163542802956324) (lf 3195179) (lf 3195179))) (node (node (lf 12013723795) (lf 8412490002516081475612) (lf 12013723795) (lf 12013723795)) (node (lf 141300197744817) (lf 1008926169741606970) (lf 141300197744817) (lf 141300197744817)) (node (lf 13208400242012120989734) (lf 127554757672968) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3277145) (lf 8191327243009885143088) (lf 3277145) (lf 3277145))) (node (node (lf 4228112411) (lf 3892740136) (lf 4228112411) (lf 4228112411)) (node (lf 99740291179273090748661770) (lf 126450951569494) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974899) (lf 7674539165976971395084) (lf 974899) (lf 974899)) (lf 327691)) (node (node (lf 1333091880732508196) (lf 1008900880973905964) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1794259) (lf 1130517865746268182) (lf 1794259) (lf 1794259)) (node (lf 210014640652350) (lf 1044925283570057238) (lf 210014640652350) (lf 210014640652350)) (lf 1026940568519524363))) (node (node (node (lf 106507) (lf 13690830920) (lf 106507) (lf 106507)) (node (lf 105015777091751) (lf 918834384642457654) (lf 105015777091751) (lf 105015777091751)) (node (lf 12986944728738600452128) (lf 1130517869235929162) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522869) (lf 7969930278730879074340) (lf 3522869) (lf 3522869))) (node (node (lf 1237138) (lf 1008892084880883740) (lf 1237138) (lf 1237138)) (node (lf 4765294659) (lf 8486421113790339317824) (lf 4765294659) (lf 4765294659)) (node (lf 16644907238) (lf 936853181466918920) (lf 16644907238) (lf 16644907238)) (node (lf 3424613) (lf 972891881070067792) (lf 3424613) (lf 3424613))) (node (node (lf 123158188531868) (lf 7114014760) (lf 123158188531868) (lf 123158188531868)) (node (lf 59928820162629) (lf 138003608412254) (lf 59928820162629) (lf 59928820162629)) (node (lf 991349) (lf 1044925282898968588) (lf 991349) (lf 991349)) (lf 85769020735495)) (node (node (lf 11068532859376786292772) (lf 8265060173910305767468) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232641372183) (lf 1130494776672829472) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211529) (lf 828750302701420570) (lf 3211529) (lf 3211529)) (lf 125354795368476))) (node (node (node (lf 112161730035853) (lf 15301640278) (lf 112161730035853) (lf 112161730035853)) (node (lf 16644513974) (lf 8265060179407863906358) (lf 16644513974) (lf 16644513974)) (node (lf 6778806339) (lf 127552744161288) (lf 6778806339) (lf 6778806339)) (node (lf 3408193) (lf 972878685722574886) (lf 3408193) (lf 3408193))) (node (node (lf 119857237680274) (lf 8265060165114212745244) (lf 119857237680274) (lf 119857237680274)) (node (lf 125907840311491) (lf 126450683002952) (lf 125907840311491) (lf 125907840311491)) (node (lf 893029) (lf 999917870841004040) (lf 893029) (lf 893029)) (node (lf 3457393) (lf 127556502732868) (lf 3457393) (lf 3457393))) (node (node (lf 12013887651) (lf 123151745466408) (lf 12013887651) (lf 12013887651)) (node (lf 130305886822541) (lf 138002668584968) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781943) (lf 936849886958714892) (lf 16577781943) (lf 16577781943)) (lf 5771788299)) (node (node (lf 130303739076749) (lf 1026915280154820652) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232909905995) (lf 138001058676774) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326223) (lf 8191291202118238208026) (lf 3326223) (lf 3326223)) (lf 16643981352))))) (node (node (node (node (node (lf 548869) (lf 119858310889516) (lf 548869) (lf 548869)) (node (lf 8707709974640019669132) (lf 100061329932340) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12765570287955625000986) (lf 1130517866820010022) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162391) (lf 1044926383752790048) (lf 3162391) (lf 3162391))) (node (node (lf 647179) (lf 125358956118106) (lf 647179) (lf 647179)) (node (lf 1414164371814629402) (lf 1035927976699150390) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369789635) (lf 738672804676943880) (lf 15369789635) (lf 15369789635)) (node (lf 3178821) (lf 7969876236634862157862) (lf 3178821) (lf 3178821))) (node (node (lf 15944730714125) (lf 981870486714236956) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369543813) (lf 1035947767908483144) (lf 15369543813) (lf 15369543813)) (node (lf 7315497005) (lf 5682263784414951669772) (lf 7315497005) (lf 7315497005)) (node (lf 3424627) (lf 936859778536783942) (lf 3424627) (lf 3424627))) (node (node (lf 55528894275619) (lf 1117012562409111592) (lf 55528894275619) (lf 55528894275619)) (node (lf 5436465227) (lf 1130484879725854732) (lf 5436465227) (lf 5436465227)) (node (lf 206716307144792) (lf 8191264172823892541452) (lf 206716307144792) (lf 206716307144792)) (lf 7113965579))) (node (node (node (lf 1089541) (lf 16643981364) (lf 1089541) (lf 1089541)) (node (lf 4362477613) (lf 105560230330420) (lf 4362477613) (lf 4362477613)) (node (lf 6510321741) (lf 1130514568956166192) (lf 6510321741) (lf 6510321741)) (node (lf 3244321) (lf 828753601907441700) (lf 3244321) (lf 3244321))) (node (node (lf 3422724115) (lf 864776894657396764) (lf 3422724115) (lf 3422724115)) (node (lf 35738356162593) (lf 112155286896698) (lf 35738356162593) (lf 35738356162593)) (node (lf 1062977070778040516) (lf 882795691481792520) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3342667) (lf 882802288686039088) (lf 3342667) (lf 3342667))) (node (node (lf 103914386137229) (lf 864785690750451752) (lf 103914386137229) (lf 103914386137229)) (node (lf 44535120437257) (lf 8486511192379956658252) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449747505) (lf 6272568601973985820684) (lf 7449747505) (lf 7449747505)) (node (lf 3473789) (lf 1071984269159415896) (lf 3473789) (lf 3473789))) (node (node (lf 10847144904496058220550) (lf 7084369473998944649260) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 53331750363153) (lf 1130500273425743892) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105595) (lf 1044926382947483668) (lf 2105595) (lf 2105595)) (lf 5771952135))) (node (node (node (lf 882795696851353733) (lf 868410) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 29140480991253) (lf 7114244148) (lf 29140480991253) (lf 29140480991253)) (node (lf 15034212570) (lf 1130534361105285182) (lf 15034212570) (lf 15034212570)) (node (lf 3391789) (lf 936849888569327652) (lf 3391789) (lf 3391789))) (node (node (lf 10182836931262867980292) (lf 981870486713958428) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115288670369) (lf 1026943867054456890) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805324288167) (lf 972874282441244680) (lf 135805324288167) (lf 135805324288167)) (node (lf 3473755) (lf 107764488126532) (lf 3473755) (lf 3473755))) (node (node (lf 1318945) (lf 119852807651368) (lf 1318945) (lf 1318945)) (node (lf 14631403723) (lf 1026940568922259546) (lf 14631403723) (lf 14631403723)) (node (lf 2056439) (lf 828750301761896460) (lf 2056439) (lf 2056439)) (lf 589831)) (node (node (lf 10994520700901422022666) (lf 8043645201829859950636) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14564352197) (lf 1130496975293464602) (lf 14564352197) (lf 14564352197)) (node (lf 3162371) (lf 792716002487304214) (lf 3162371) (lf 3162371)) (lf 125351439925259))) (node (node (node (lf 42334217805837) (lf 15435874376) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015642841239) (lf 864791188845625398) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025113761) (lf 1130525566220091472) (lf 123710025113761) (lf 123710025113761)) (node (lf 3440955) (lf 828755801064947750) (lf 3440955) (lf 3440955))) (node (node (lf 32437539397651) (lf 8412580074508629049372) (lf 32437539397651) (lf 32437539397651)) (node (lf 14161584323) (lf 8412724209487914467392) (lf 14161584323) (lf 14161584323)) (node (lf 61030076604459) (lf 972885277557686280) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457383) (lf 130857454469230) (lf 3457383) (lf 3457383))) (node (node (lf 2885984291) (lf 1026926274868150312) (lf 2885984291) (lf 2885984291)) (node (lf 100344827939109294114947084) (lf 137999044263944) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8121147495) (lf 828755799320117260) (lf 8121147495) (lf 8121147495)) (lf 100059182333963)) (node (node (lf 97318390292621) (lf 1026915279752052780) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526963769431) (lf 1130514567882424352) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178765) (lf 7969732114849716273178) (lf 3178765) (lf 3178765)) (lf 426024)))) (node (node (node (node (lf 548875) (lf 11543593004) (lf 548875) (lf 548875)) (node (lf 1564849) (lf 100062672109620) (lf 1564849) (lf 1564849)) (node (lf 122610245066955) (lf 1130500274902138922) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293463) (lf 936849888300892192) (lf 3293463) (lf 3293463))) (node (node (lf 2214731789) (lf 125359358771296) (lf 2214731789) (lf 2214731789)) (node (lf 12953559197) (lf 981884781439172662) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 127553415331848) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 7969930279830390702118) (lf 3162439) (lf 3162439))) (node (node (lf 51129505521685) (lf 8265123215508996046876) (lf 51129505521685) (lf 51129505521685)) (node (lf 56630687899719) (lf 123152416637000) (lf 56630687899719) (lf 56630687899719)) (node (lf 130307430383788) (lf 6272559594774731063308) (lf 130307430383788) (lf 130307430383788)) (node (lf 3408249) (lf 999913472794427462) (lf 3408249) (lf 3408249))) (node (node (lf 55528894341157) (lf 126450951569448) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302214727) (lf 1130496974353940492) (lf 5302214727) (lf 5302214727)) (node (lf 136905775325369) (lf 7231817312605183361044) (lf 136905775325369) (lf 136905775325369)) (lf 112155286781963))) (node (node (node (lf 4630585349) (lf 12214517814) (lf 4630585349) (lf 4630585349)) (node (lf 4362477585) (lf 123151745351732) (lf 4362477585) (lf 4362477585)) (node (lf 53332690034775) (lf 1130534360165761072) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211559) (lf 1044926384021225508) (lf 3211559) (lf 3211559))) (node (node (lf 3422773267) (lf 1026906483658653724) (lf 3422773267) (lf 3422773267)) (node (lf 106115691421881) (lf 1008918473160097850) (lf 106115691421881) (lf 106115691421881)) (node (lf 1062977070777794724) (lf 127554354970632) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3490125) (lf 936845484885590064) (lf 3490125) (lf 3490125))) (node (node (lf 846763051944411276) (lf 981879282806915112) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12101460469257547055112) (lf 1035940071595622476) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 202317522141232) (lf 6272586616372495335436) (lf 202317522141232) (lf 202317522141232)) (lf 3383707)) (node (node (lf 127005875298467) (lf 8264961094718503436332) (lf 127005875298467) (lf 127005875298467)) (node (lf 15034097868) (lf 1130493676490096662) (lf 15034097868) (lf 15034097868)) (node (lf 2105533) (lf 1044949472692011028) (lf 2105533) (lf 2105533)) (lf 123151745466379))) (node (node (node (lf 581639) (lf 12885606464) (lf 581639) (lf 581639)) (node (lf 1387172460461588500) (lf 1117012562409111604) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332690051153) (lf 1130525565414785092) (lf 53332690051153) (lf 53332690051153)) (node (lf 3178801) (lf 7969849213937586257956) (lf 3178801) (lf 3178801))) (node (node (lf 85771907383428) (lf 8043600157037493141532) (lf 85771907383428) (lf 85771907383428)) (node (lf 7121298999747529801888) (lf 918839882200711232) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9076870068535266394278) (lf 12348604424) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3318163) (lf 999906881764573252) (lf 3318163) (lf 3318163))) (node (node (lf 10625612834976808796176) (lf 981884780365135912) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 44535388921925) (lf 8486529217773582450784) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056419) (lf 7674566187574735667212) (lf 2056419) (lf 2056419)) (lf 14630469643)) (node (node (lf 11544125602) (lf 918828887084433452) (lf 11544125602) (lf 11544125602)) (node (lf 14497235140) (lf 1130511268944838682) (lf 14497235140) (lf 14497235140)) (node (lf 3227907) (lf 1071957876451164182) (lf 3227907) (lf 3227907)) (lf 100066027552796))) (node (node (node (lf 95118293049477) (lf 119860458373196) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653869361651925158) (lf 918834384642572342) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1153045214564909264) (lf 1130534363252768862) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3162431) (lf 7969786164642314584102) (lf 3162431) (lf 3162431))) (node (node (lf 85232590831888008332066826) (lf 85767678918684) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 1008918473160097864) (lf 1613893) (lf 1613893)) (node (lf 13355938164705535279146) (lf 118753161953288) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3457387) (lf 7969930293024530235454) (lf 3457387) (lf 3457387))) (node (node (lf 6644129827) (lf 7114129448) (lf 6644129827) (lf 6644129827)) (node (lf 130306155323595) (lf 138000118136840) (lf 130306155323595) (lf 130306155323595)) (node (lf 974935) (lf 7969759128750899150860) (lf 974935) (lf 974935)) (lf 94561490010123)) (node (node (lf 130303739125901) (lf 8412697176895033917484) (lf 130303739125901) (lf 130303739125901)) (node (lf 1549304248956297302) (lf 1130496975964553252) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3293453) (lf 765696603746287642) (lf 3293453) (lf 3293453)) (lf 13690830888)))) (node (node (node (node (lf 77978150488493595035746308) (lf 589876) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1958059) (lf 7114014772) (lf 1958059) (lf 1958059)) (node (lf 1126021967331868874) (lf 1130514568553513002) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244315) (lf 127554086813728) (lf 3244315) (lf 3244315))) (node (node (lf 3288473609) (lf 15301689444) (lf 3288473609) (lf 3288473609)) (node (lf 4362592315) (lf 1026920777712959542) (lf 4362592315) (lf 4362592315)) (node (lf 107598678076771388835266596) (lf 101165807435784) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293511) (lf 1071984265803972646) (lf 3293511) (lf 3293511))) (node (node (lf 88521223397525) (lf 8412724189696705167388) (lf 88521223397525) (lf 88521223397525)) (node (lf 98531217821735768159698950) (lf 1035940071327055948) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960527) (lf 7231790286609372577804) (lf 7449960527) (lf 7449960527)) (node (lf 3506553) (lf 127558247759942) (lf 3506553) (lf 3506553))) (node (node (lf 125355869642914) (lf 94562832252972) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449731143) (lf 1130514566540247052) (lf 7449731143) (lf 7449731143)) (node (lf 136904835801273) (lf 6051252713483388846100) (lf 136904835801273) (lf 136904835801273)) (lf 7114014731))) (node (node (node (lf 4630683653) (lf 12885426234) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 981896874993221684) (lf 1466419) (lf 1466419)) (node (lf 6376087639) (lf 138003608961118) (lf 6376087639) (lf 6376087639)) (node (lf 3326247) (lf 792723699068698660) (lf 3326247) (lf 3326247))) (node (node (lf 12013707411) (lf 7527046286976412385308) (lf 12013707411) (lf 12013707411)) (node (lf 106115691389089) (lf 123151745466426) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029808136231) (lf 936839987327189000) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359063) (lf 7969930285327948841008) (lf 3359063) (lf 3359063))) (node (node (lf 4228128799) (lf 94565113888808) (lf 4228128799) (lf 4228128799)) (node (lf 58829979639883) (lf 123152416637014) (lf 58829979639883) (lf 58829979639883)) (node (lf 958547) (lf 7231817308207136849932) (lf 958547) (lf 958547)) (lf 3506559)) (node (node (lf 22542605918217) (lf 94562832302124) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728595) (lf 1130507970141470742) (lf 1728595) (lf 1728595)) (node (lf 7986733119) (lf 6125057705276382412822) (lf 7986733119) (lf 7986733119)) (lf 1008926169741606919))) (node (node (node (lf 9740205138888510980100) (lf 126456722931776) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11437512784544503578646) (lf 125351439925300) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332555735073) (lf 138003205521478) (lf 53332555735073) (lf 53332555735073)) (node (lf 3391797) (lf 972867685371658276) (lf 3391797) (lf 3391797))) (node (node (lf 10256777031044682629126) (lf 85766739279900) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9445602264933327044768) (lf 918839882871832640) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1108016365720846502) (lf 122058139484168) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3514795) (lf 15570763846) (lf 3514795) (lf 3514795))) (node (node (lf 123708011454621) (lf 119852807700520) (lf 123708011454621) (lf 123708011454621)) (node (lf 42336231399437) (lf 16845283336) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 7453223273088327909388) (lf 1859763) (lf 1859763)) (lf 85765396856843)) (node (node (lf 24741897609229) (lf 94565114118188) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232775721031) (lf 1130525562596212762) (lf 52232775721031) (lf 52232775721031)) (node (lf 3482023) (lf 8191291199919214952470) (lf 3482023) (lf 3482023)) (lf 10469687324))) (node (node (node (lf 94568470126724) (lf 136353133035596) (lf 94568470126724) (lf 94568470126724)) (node (lf 9076653868811560468630) (lf 100062672257078) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859683) (lf 720652908340805640) (lf 1859683) (lf 1859683)) (node (lf 3309887) (lf 101166210400294) (lf 3309887) (lf 3309887))) (node (node (lf 10470252690) (lf 85769021095964) (lf 10470252690) (lf 10470252690)) (node (lf 11953832472922519257092) (lf 119852807929928) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315742821) (lf 972891874627551240) (lf 7315742821) (lf 7315742821)) (node (lf 3375473) (lf 936856480001867844) (lf 3375473) (lf 3375473))) (node (node (lf 15235063971) (lf 1026932871938015272) (lf 15235063971) (lf 15235063971)) (node (lf 130306155323589) (lf 138001863180296) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986667575) (lf 7453277316283856453644) (lf 7986667575) (lf 7986667575)) (lf 105557411659787)) (node (node (lf 103915728511117) (lf 8412724198492798189612) (lf 103915728511117) (lf 103915728511117)) (node (lf 16644833497) (lf 1130496976098770982) (lf 16644833497) (lf 16644833497)) (node (lf 3244303) (lf 882806692369694746) (lf 3244303) (lf 3244303)) (lf 15301640232)))) (node (node (node (node (lf 1335443) (lf 15033172020) (lf 1335443) (lf 1335443)) (node (lf 1450033) (lf 981890277923356724) (lf 1450033) (lf 1450033)) (node (lf 9224371956382669815962) (lf 138001058758704) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3473693) (lf 8191291205416773091360) (lf 3473693) (lf 3473693))) (node (node (lf 5436219409) (lf 16643981418) (lf 5436219409) (lf 5436219409)) (node (lf 11732417495893935570974) (lf 1008911876090232890) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 130307766132933) (lf 999887084514967560) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162443) (lf 882806693846089776) (lf 3162443) (lf 3162443))) (node (node (lf 103914386186381) (lf 1035913683316555804) (lf 103914386186381) (lf 103914386186381)) (node (lf 48933703852103) (lf 8486484170782192386124) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449960527) (lf 7969660049559096819724) (lf 7449960527) (lf 7449960527)) (node (lf 3375485) (lf 8191327260602071187536) (lf 3375485) (lf 3375485))) (node (node (lf 125355869642884) (lf 1008900880973856812) (lf 125355869642884) (lf 125355869642884)) (node (lf 53331750395977) (lf 1130488178797658132) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153058409375531192) (lf 7674566191972782178324) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 981890277923356679))) (node (node (node (lf 13221601413) (lf 14630469690) (lf 13221601413) (lf 13221601413)) (node (lf 3959873587) (lf 112157300195380) (lf 3959873587) (lf 3959873587)) (node (lf 6376054815) (lf 1130514569895690302) (lf 6376054815) (lf 6376054815)) (node (lf 3244331) (lf 1044931881579446308) (lf 3244331) (lf 3244331))) (node (node (lf 14161207443) (lf 774704904928591900) (lf 14161207443) (lf 14161207443)) (node (lf 141300197744801) (lf 1026940568519524410) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407277777123) (lf 101166881308680) (lf 131407277777123) (lf 131407277777123)) (node (lf 3342681) (lf 1044957171152568368) (lf 3342681) (lf 3342681))) (node (node (lf 6375596059) (lf 105557411659816) (lf 6375596059) (lf 6375596059)) (node (lf 99740291233317385788735498) (lf 136347495776342) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811091) (lf 7969687071156861091852) (lf 811091) (lf 811091)) (lf 11543085067)) (node (node (lf 1333088032240467976) (lf 1026915279751823404) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1728707) (lf 1130525562327777302) (lf 1728707) (lf 1728707)) (node (lf 210014640521278) (lf 6494001593950499291158) (lf 210014640521278) (lf 210014640521278)) (lf 119853881704455))) (node (node (node (lf 221195) (lf 704584) (lf 221195) (lf 221195)) (node (lf 105015777091735) (lf 981884780365168694) (lf 105015777091735) (lf 105015777091735)) (node (lf 12986944727638820388896) (lf 1130522267282505802) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3359031) (lf 8191291207615796346916) (lf 3359031) (lf 3359031))) (node (node (lf 12215050386) (lf 1026906483658801180) (lf 12215050386) (lf 12215050386)) (node (lf 5033730115) (lf 918839884214009920) (lf 5033730115) (lf 5033730115)) (node (lf 16644907236) (lf 972881979022753800) (lf 16644907236) (lf 16644907236)) (node (lf 3457381) (lf 999913478834339920) (lf 3457381) (lf 3457381))) (node (node (lf 15033958561) (lf 918839882200645672) (lf 15033958561) (lf 15033958561)) (node (lf 44535388872717) (lf 138004682154094) (lf 44535388872717) (lf 44535388872717)) (node (lf 958565) (lf 828753600296828940) (lf 958565) (lf 958565)) (lf 85769020735499)) (node (node (lf 11068532859376786292748) (lf 8412634126500250615852) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 103367511432038939215151174) (lf 1130496975696117792) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227913) (lf 7231844337501482516506) (lf 3227913) (lf 3227913)) (lf 126454307012636))) (node (node (node (lf 918828892453707908) (lf 15435874390) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16644571321) (lf 8412634131997808754742) (lf 16644571321) (lf 16644571321)) (node (lf 7181492323) (lf 693635708220506120) (lf 7181492323) (lf 7181492323)) (node (lf 3440961) (lf 999900283486847014) (lf 3440961) (lf 3440961))) (node (node (lf 14631002258) (lf 8412634117704157593628) (lf 14631002258) (lf 14631002258)) (node (lf 15369543875) (lf 7114244168) (lf 15369543875) (lf 15369543875)) (node (lf 893005) (lf 127557845057544) (lf 893005) (lf 893005)) (node (lf 3482023) (lf 7969930296323065118788) (lf 3482023) (lf 3482023))) (node (node (lf 15235113123) (lf 126450683002920) (lf 15235113123) (lf 15235113123)) (node (lf 1062963875027697860) (lf 138003205521416) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2039929) (lf 999900281742016524) (lf 2039929) (lf 2039929)) (lf 119852807651339)) (node (node (lf 6936768500368374268044) (lf 1035922479409578028) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232909905947) (lf 1130507971215212582) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178773) (lf 1044953871141240858) (lf 3178773) (lf 3178773)) (lf 11543150636))))) (node (node (node (node (node (lf 548871) (lf 123156845821996) (lf 548871) (lf 548871)) (node (lf 8707709976289488437388) (lf 981884780365135924) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12765570287955624935450) (lf 1130522264866586662) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3211543) (lf 855785095008075808) (lf 3211543) (lf 3211543))) (node (node (lf 647199) (lf 126458467762266) (lf 647199) (lf 647199)) (node (lf 1414164371814563866) (lf 100062672371766) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15369789603) (lf 747680004065902600) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 8191237165519779430438) (lf 3195205) (lf 3195205))) (node (node (lf 51129237069845) (lf 1008892084881113116) (lf 51129237069845) (lf 51129237069845)) (node (lf 1026932878448541828) (lf 119853881704520) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676941) (lf 5903624713299868942348) (lf 15906676941) (lf 15906676941)) (node (lf 3506547) (lf 999910174259494982) (lf 3506547) (lf 3506547))) (node (node (lf 29140078370853) (lf 1026943867054456872) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436465223) (lf 1130485979237498892) (lf 5436465223) (lf 5436465223)) (node (lf 141303956300009) (lf 8781559983183671934988) (lf 141303956300009) (lf 141303956300009)) (lf 136347495333899))) (node (node (node (lf 872488965) (lf 12214288438) (lf 872488965) (lf 872488965)) (node (lf 35737416572945) (lf 112155286896692) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510321693) (lf 1130517867491098672) (lf 6510321693) (lf 6510321693)) (node (lf 3277089) (lf 747687702794911780) (lf 3277089) (lf 3277089))) (node (node (lf 5570207763) (lf 85766739132444) (lf 5570207763) (lf 5570207763)) (node (lf 175926223028272) (lf 5771952186) (lf 175926223028272) (lf 175926223028272)) (node (lf 1062977070778040484) (lf 90164651393032) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3375437) (lf 7674728336952530599984) (lf 3375437) (lf 3375437))) (node (node (lf 720662262378037388) (lf 94562832187432) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 48933166948361) (lf 1008918473831350348) (lf 48933166948361) (lf 48933166948361)) (node (lf 202317522370640) (lf 7453160222693544607756) (lf 202317522370640) (lf 202317522370640)) (lf 3506557)) (node (node (lf 10847144912192706764806) (lf 819749695013699628) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 5436416017) (lf 1130507970007253012) (lf 5436416017) (lf 5436416017)) (node (lf 2056429) (lf 936849887495585812) (lf 2056429) (lf 2056429)) (lf 5771952139))) (node (node (node (lf 73735) (lf 16643981370) (lf 73735) (lf 73735)) (node (lf 1387172460461703204) (lf 1008926169741606964) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1835231) (lf 138001863196740) (lf 1835231) (lf 1835231)) (node (lf 3440941) (lf 972878685588357156) (lf 3440941) (lf 3440941))) (node (node (lf 1243008891726479364) (lf 1008892084880834588) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 141300197695665) (lf 123152416636986) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407143526567) (lf 127555160375304) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490139) (lf 909834889216999492) (lf 3490139) (lf 3490139))) (node (node (lf 53328528793629) (lf 123151745187880) (lf 53328528793629) (lf 53328528793629)) (node (lf 119860459299010) (lf 9150612001129799385178) (lf 119860459299010) (lf 119860459299010)) (node (lf 2023651) (lf 7231844329804901122060) (lf 2023651) (lf 2023651)) (lf 589835)) (node (node (lf 10994736873683535806474) (lf 8412580083304722071596) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14564352149) (lf 1130500273828397082) (lf 14564352149) (lf 14564352149)) (node (lf 3187075) (lf 7969786155846221561878) (lf 3187075) (lf 3187075)) (lf 136347495776267))) (node (node (node (lf 80999653353768227677749252) (lf 868424) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015642742935) (lf 8043645207327418089526) (lf 105015642742935) (lf 105015642742935)) (node (lf 141302345441489) (lf 1130534362313244752) (lf 141302345441489) (lf 141302345441489)) (node (lf 3473723) (lf 828759099599880230) (lf 3473723) (lf 3473723))) (node (node (lf 50031738724379) (lf 8486367050803601473564) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235326147) (lf 1026926275271098432) (lf 15235326147) (lf 15235326147)) (node (lf 58830516477995) (lf 999906875724562440) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359083) (lf 936853181466984510) (lf 3359083) (lf 3359083))) (node (node (lf 2886000675) (lf 1116998268757737512) (lf 2886000675) (lf 2886000675)) (node (lf 100344827939107644646129676) (lf 137999446966280) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8121147479) (lf 7010528436916257636364) (lf 8121147479) (lf 8121147479)) (lf 105557411561483)) (node (node (lf 130304007577771) (lf 1035922479141011500) (lf 130304007577771) (lf 130304007577771)) (node (lf 66526426882121) (lf 1130525562998865952) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195149) (lf 828753601236353050) (lf 3195149) (lf 3195149)) (lf 475176)))) (node (node (node (node (lf 286739) (lf 136350985551916) (lf 286739) (lf 286739)) (node (lf 1958065) (lf 5771837492) (lf 1958065) (lf 1958065)) (node (lf 122610245066907) (lf 1130507971483648042) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326231) (lf 1044942876427452448) (lf 3326231) (lf 3326231))) (node (node (lf 3288473613) (lf 126458870415456) (lf 3288473613) (lf 3288473613)) (node (lf 12684992669) (lf 8412724203990356328502) (lf 12684992669) (lf 12684992669)) (node (lf 13134604257418382426180) (lf 720660604922314760) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3211591) (lf 8191291208715307974694) (lf 3211591) (lf 3211591))) (node (node (lf 51129237020685) (lf 8412697168098940895260) (lf 51129237020685) (lf 51129237020685)) (node (lf 98530627489893313900199942) (lf 126450951569480) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 6493920523659648335884) (lf 1957999) (lf 1957999)) (node (lf 3424633) (lf 127557308121158) (lf 3424633) (lf 3424633))) (node (node (lf 125905692565667) (lf 819749693805723692) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989323) (lf 1130500272888872972) (lf 6375989323) (lf 6375989323)) (node (lf 141303956185305) (lf 693635711173345300) (lf 141303956185305) (lf 141303956185305)) (lf 5771837451))) (node (node (node (lf 1409392645) (lf 123157516910646) (lf 1409392645) (lf 1409392645)) (node (lf 11215908654132547092496) (lf 125351037042740) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 6510338139) (lf 138001461477438) (lf 6510338139) (lf 6510338139)) (node (lf 3227943) (lf 828755800930730020) (lf 3227943) (lf 3227943))) (node (node (lf 5570256915) (lf 1035913683047612444) (lf 5570256915) (lf 5570256915)) (node (lf 106115691421873) (lf 1026932871938015290) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892455) (lf 101166210138120) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 972874282441424944) (lf 3178833) (lf 3178833))) (node (node (lf 846764701413179532) (lf 1008900880973791272) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12101460473106039078920) (lf 1026940568519524438) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 202317387923504) (lf 6493947545257412608012) (lf 202317387923504) (lf 202317387923504)) (lf 3408255)) (node (node (lf 15503646887) (lf 8412535047308448284716) (lf 15503646887) (lf 15503646887)) (node (lf 1712332) (lf 1130494776001740822) (lf 1712332) (lf 1712332)) (node (lf 1941693) (lf 1044957169273520148) (lf 1941693) (lf 1941693)) (lf 125351037157387))) (node (node (node (lf 40134925950981) (lf 119859653066816) (lf 40134925950981) (lf 40134925950981)) (node (lf 1499191) (lf 1026943867054456884) (lf 1499191) (lf 1499191)) (node (lf 53332690018385) (lf 1130534361507938372) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211569) (lf 882795691616272420) (lf 3211569) (lf 3211569))) (node (node (lf 47832446984211) (lf 8264961085922410414108) (lf 47832446984211) (lf 47832446984211)) (node (lf 9445602264933595545776) (lf 105558888218688) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1071984270166999206) (lf 111063023042568) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3408225) (lf 127556503666756) (lf 3408225) (lf 3408225))) (node (node (lf 10625756950164884652048) (lf 1008906378532012072) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 51132727140427) (lf 1026943867457142880) (lf 51132727140427) (lf 51132727140427)) (node (lf 2056403) (lf 7969714092754625363980) (lf 2056403) (lf 2056403)) (lf 15435874315)) (node (node (lf 1417261) (lf 94563771940908) (lf 1417261) (lf 1417261)) (node (lf 14497235092) (lf 137999044624410) (lf 14497235092) (lf 14497235092)) (node (lf 3252619) (lf 855766397270605846) (lf 3252619) (lf 3252619)) (lf 10469457948))) (node (node (node (lf 112710479093893) (lf 123158993305676) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653869361651925142) (lf 100061330079798) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1153045214564909216) (lf 138004683096174) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3211583) (lf 1044931881713664038) (lf 3211583) (lf 3211583))) (node (node (lf 85232590957989897477251082) (lf 981870486714122268) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55530236715075) (lf 1026932871938015304) (lf 55530236715075) (lf 55530236715075)) (node (lf 13355929156955920744490) (lf 122052099489800) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3506539) (lf 1044949475510583358) (lf 3506539) (lf 3506539))) (node (node (lf 11208532131) (lf 136347495497768) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082829) (lf 138000520839176) (lf 114912724082829) (lf 114912724082829)) (node (lf 974903) (lf 8191120057635816423436) (lf 974903) (lf 974903)) (lf 864785690750451723)) (node (node (lf 103915728511141) (lf 8486484153190006341676) (lf 103915728511141) (lf 103915728511141)) (node (lf 1549304248486510664) (lf 1130500274499485732) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3326221) (lf 7453250302382673575962) (lf 3326221) (lf 3326221)) (lf 704552)))) (node (node (node (node (lf 1204357) (lf 13690830900) (lf 1204357) (lf 1204357)) (node (lf 1564839) (lf 105557948629044) (lf 1564839) (lf 1564839)) (node (lf 1126021967331868826) (lf 1130517867088445482) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3277083) (lf 7969903254934091546656) (lf 3277083) (lf 3277083))) (node (node (lf 5435957257) (lf 136354743648356) (lf 5435957257) (lf 5435957257)) (node (lf 4362592311) (lf 105557948629050) (lf 4362592311) (lf 4362592311)) (node (lf 13134604257418382180388) (lf 87965628104712) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3342663) (lf 828759099868315690) (lf 3342663) (lf 3342663))) (node (node (lf 88521223397517) (lf 1008892085552283676) (lf 88521223397517) (lf 88521223397517)) (node (lf 44535120453701) (lf 112157300277324) (lf 44535120453701) (lf 44535120453701)) (node (lf 909415) (lf 666609715362562060) (lf 909415) (lf 909415)) (node (lf 3539321) (lf 8191291228506517274698) (lf 3539321) (lf 3539321))) (node (node (lf 1026915284114751620) (lf 918828887084269612) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449862223) (lf 1130525561656688652) (lf 7449862223) (lf 7449862223)) (node (lf 1153058410315186392) (lf 828750302298767380) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 136347495383051))) (node (node (node (lf 4630814725) (lf 589882) (lf 4630814725) (lf 4630814725)) (node (lf 3691421747) (lf 1008918473160097844) (lf 3691421747) (lf 3691421747)) (node (lf 6376087631) (lf 138004682702958) (lf 6376087631) (lf 6376087631)) (node (lf 3457321) (lf 7453277329477995986980) (lf 3457321) (lf 3457321))) (node (node (lf 14161191059) (lf 8043555121041219354652) (lf 14161191059) (lf 14161191059)) (node (lf 141300197744825) (lf 125351037157434) (lf 141300197744825) (lf 141300197744825)) (node (lf 13208400242012121219142) (lf 972868784883023880) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490135) (lf 8191291214212866113584) (lf 3490135) (lf 3490135))) (node (node (lf 6375612447) (lf 1116987273641295912) (lf 6375612447) (lf 6375612447)) (node (lf 58829979607107) (lf 125351439925334) (lf 58829979607107) (lf 58829979607107)) (node (lf 974947) (lf 693631313126834188) (lf 974947) (lf 974947)) (lf 3539327)) (node (node (lf 26940786663433) (lf 918828887084318764) (lf 26940786663433) (lf 26940786663433)) (node (lf 6107619411) (lf 137998776188950) (lf 6107619411) (lf 6107619411)) (node (lf 7449862207) (lf 6493992586751244533782) (lf 7449862207) (lf 7449862207)) (lf 1008926169741606923))) (node (node (node (lf 79791760605864921497911300) (lf 12885770304) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 105015777091763) (lf 136347495776308) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332287299617) (lf 138003608223814) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424565) (lf 127554355249188) (lf 3424565) (lf 3424565))) (node (node (lf 84023517546408279781031942) (lf 918820090991296540) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9445602263833815416992) (lf 8043699256020504772672) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 136904835916005) (lf 15570763784) (lf 136904835916005) (lf 136904835916005)) (node (lf 3375461) (lf 130854232637510) (lf 3375461) (lf 3375461))) (node (node (lf 12886220956) (lf 123151745237032) (lf 12886220956) (lf 12886220956)) (node (lf 51132458688525) (lf 137999045009434) (lf 51132458688525) (lf 51132458688525)) (node (lf 1728691) (lf 7674584201973245181964) (lf 1728691) (lf 1728691)) (lf 85765799510027)) (node (node (lf 59926403964965) (lf 918828887755554860) (lf 59926403964965) (lf 59926403964965)) (node (lf 52232775720983) (lf 138004279803930) (lf 52232775720983) (lf 52232775720983)) (node (lf 3383707) (lf 1044957169407737878) (lf 3383707) (lf 3383707)) (lf 119857237147676))) (node (node (node (lf 112160656171140) (lf 14630469718) (lf 112160656171140) (lf 112160656171140)) (node (lf 136902151184567) (lf 918834385313693750) (lf 136902151184567) (lf 136902151184567)) (node (lf 6913040483) (lf 909804095508938760) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 909828290939273254) (lf 3350935) (lf 3350935))) (node (node (lf 119857237680274) (lf 918820091662532636) (lf 119857237680274) (lf 119857237680274)) (node (lf 97926681079912863791333380) (lf 123151745466440) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315742797) (lf 999913472794427400) (lf 7315742797) (lf 7315742797)) (node (lf 3408241) (lf 972885277557702724) (lf 3408241) (lf 3408241))) (node (node (lf 12013854883) (lf 1035940071326973992) (lf 12013854883) (lf 12013854883)) (node (lf 114912724033677) (lf 16844898312) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130791) (lf 7969786150348663422988) (lf 16712130791) (lf 16712130791)) (lf 4832264203)) (node (node (lf 130304007577741) (lf 8486511174787770613804) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794139) (lf 1130500274633703462) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 8191210137324945391642) (lf 3260687) (lf 3260687)) (lf 15435874344)))) (node (node (node (node (lf 1597587) (lf 15301640244) (lf 1597587) (lf 1597587)) (node (lf 35737416605737) (lf 1008911876090232884) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510321755) (lf 1130507971886301232) (lf 6510321755) (lf 6510321755)) (node (lf 3522845) (lf 1044949473497317408) (lf 3522845) (lf 3522845))) (node (node (lf 1204243) (lf 774704900767809564) (lf 1204243) (lf 1204243)) (node (lf 12953575607) (lf 1026926274868150330) (lf 12953575607) (lf 12953575607)) (node (lf 130307766132901) (lf 127554086502408) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195211) (lf 101166881488944) (lf 3195211) (lf 3195211))) (node (node (lf 88521223348365) (lf 94561490010152) (lf 88521223348365) (lf 88521223348365)) (node (lf 44535120453641) (lf 981896876067078220) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927759) (lf 8191020978444014092300) (lf 7449927759) (lf 7449927759)) (node (lf 3391869) (lf 1044953874765119568) (lf 3391869) (lf 3391869))) (node (node (lf 1368103) (lf 1035922479140732972) (lf 1368103) (lf 1368103)) (node (lf 5436448841) (lf 1130491477332590612) (lf 5436448841) (lf 5436448841)) (node (lf 2056411) (lf 7969714097152671875092) (lf 2056411) (lf 2056411)) (lf 981890277923356683))) (node (node (node (lf 11074183301) (lf 15033172026) (lf 11074183301) (lf 11074183301)) (node (lf 12282388643) (lf 119852807929908) (lf 12282388643) (lf 12282388643)) (node (lf 105784551419033653416149022) (lf 1130517868430622782) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260715) (lf 855785095276511268) (lf 3260715) (lf 3260715))) (node (node (lf 12013756563) (lf 864776894657495068) (lf 12013756563) (lf 12013756563)) (node (lf 106115557171377) (lf 1035947767908483130) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108608643239) (lf 882802288551657480) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359067) (lf 1071984266475061296) (lf 3359067) (lf 3359067))) (node (node (lf 4228112407) (lf 4832264232) (lf 4228112407) (lf 4228112407)) (node (lf 120410282221763) (lf 8412724223781565628506) (lf 120410282221763) (lf 120410282221763)) (node (lf 811059) (lf 8191048000041778364428) (lf 811059) (lf 811059)) (lf 475143)) (node (node (lf 1333091880732491784) (lf 94565114003500) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1728659) (lf 1130534358420930582) (lf 1728659) (lf 1728659)) (node (lf 17249018081) (lf 828753600967917590) (lf 17249018081) (lf 17249018081)) (lf 119853881704459))) (node (node (node (lf 352267) (lf 14630469704) (lf 352267) (lf 352267)) (node (lf 135802505339063) (lf 1008906378532044854) (lf 135802505339063) (lf 135802505339063)) (node (lf 123710025179345) (lf 1130525565817438282) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424567) (lf 1044949473765752868) (lf 3424567) (lf 3424567))) (node (node (lf 1491095) (lf 85769020981276) (lf 1491095) (lf 1491095)) (node (lf 5033746499) (lf 8412697187890150195264) (lf 5033746499) (lf 5033746499)) (node (lf 61030211084363) (lf 127556100014088) (lf 61030211084363) (lf 61030211084363)) (node (lf 3539301) (lf 127557308973136) (lf 3539301) (lf 3539301))) (node (node (lf 123158188531868) (lf 105558888153128) (lf 123158188531868) (lf 123158188531868)) (node (lf 51132727140365) (lf 137998104625160) (lf 51132727140365) (lf 51132727140365)) (node (lf 958517) (lf 7969741114352389636108) (lf 958517) (lf 958517)) (lf 3489988615)) (node (node (lf 11068532857727317475340) (lf 8486421102795223040044) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 103367511432038939215151126) (lf 1130500274231050272) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260681) (lf 720660607472500762) (lf 3260681) (lf 3260681)) (lf 10469851164))) (node (node (node (lf 253969) (lf 868438) (lf 253969) (lf 253969)) (node (lf 34638576115755) (lf 918834386655871030) (lf 34638576115755) (lf 34638576115755)) (node (lf 6913024035) (lf 720657306387382280) (lf 6913024035) (lf 6913024035)) (node (lf 3473729) (lf 127555698212902) (lf 3473729) (lf 3473729))) (node (node (lf 1286173) (lf 8486421093999130017820) (lf 1286173) (lf 1286173)) (node (lf 15369609413) (lf 136347495612488) (lf 15369609413) (lf 15369609413)) (node (lf 892973) (lf 127558247759880) (lf 892973) (lf 892973)) (node (lf 3539313) (lf 8191291225207982391364) (lf 3539313) (lf 3539313))) (node (node (lf 8338730055520019054755) (lf 1008926169741606952) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1062963875027697804) (lf 138003608223752) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1693419988264583256) (lf 7453340366678639755276) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 123151745187847)) (node (node (lf 8707709976289488486564) (lf 1116987273641803820) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 52232909840411) (lf 1130511269750145062) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195157) (lf 7969732118148251156512) (lf 3195157) (lf 3195157)) (lf 105564659515436))))))
set_option maxRecDepth 524288 in
private def p29869 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17d42e385cf0c4218248268bdb056a0a8412790470892057460483d7180e11a4827c5251809413681c80490b3e034c06a824f05420a8c0a9844b088610cc604504b89ca300a824c3951801411e02480891fea035a81cc09f015240e2822c59f07b611246045043813a0222820c24702f20a1281fc72d0cc140f6234815ca07702540478fc9200e2d7a81ccfa517852e4e2cf834517260dbc6295037813202545b350358abe091c7cc85809f8f01842cf8fc7178a02242f985cb0c2603b41ff8449183140ce109809516d92e260e88b88a06300a4029502f980612d4628502d8e36179a815cbc3096a2f3a7a5c5430b463d2c38050298bae16f2813cf370dad3d9e7b38b66a04b00ec03a502380be012c0b39009038e18b4810c71b0c753fce7f9862ea03f055416b501d809640224fec51313f9406e0448069203317c438c85e4a02f144c5654feb87220e5462845d18c5618cc2e385d10bb21a547f550158b9e404e2fa8088a02302242f885f50b8e173c2ec86911fd73fac02b500f81120c442fa900d8e121a42805c6330d9a1a5261ac04b009a30025f3cbe71f7a30d2804c1670349401e2cf8fc4a00b047c0ab50038b3e1122800cfd317bd3ffe1ca8c229ffb167c1c58397182e3d6c60c4ffb813e02a47d28bc49ff3014c00080d28c9f1c6c3274ff19fe202227fbc7090c113fd63048ff38e1217d27f8c5f71ede034a7f7c52516f53fb609c813d17793fae00283109fcf017402f8bc49f93027404a8b7a9f8f2f1409c8bb09f77047c7d64fb38e3218127d8c0531f4302247d985d898df1bcc30b4c1d983a06e45b849598386146c4ac4c6985660c2e12d82a081cb03941068c2c81cb039463485a90b4e087410981fe81cb085c18580ff186e03945f482b502ad03967f38c6903e230b45c1809503d2306c6058167009631bc18580ff1fb22f6401d807700be073c7dd8fa105420a8c1178fb10c9a319c2e3837706de171431c8c4f18c2071401682dd01ca0052637cfe718d207c4616821718dd0c2e7e3824f1fce31a40f88c2d17060254023830b17d207a460d8fc902ae085c08f8c0b175206dc7dc80290c56171c2ec80529f930c2c7e44fd3822e3f627e3c30b17d23f1c150430b97063f9c63481e91836085c605816703e230b402f8fa105420a8c1854fa19fce31a40f88c2d036e07a460d8167049e3f4c7d04fe98e3218aa7f3cc691fcb08347f04fe38e36184a7f0c5a90b4e084c101468d8e321a327efc387009a04f404485f10bea171c2e786af0d220ea4216830e9fbb1c6c2f94c6998d230da7edc621029d3f662cf80f89faf16a42d282a11fab083416b4c6998d2084c60d805f042e08346058c2d02ce07440e98bf3173200ec03a80ff1faa0a8415182b517d22e0c185c1b701323eec025814d0c4218942e385cf0be218ac2ee8089034a01641858c589fab084c60d8c69041a30b40e88bf303a62e6410b8c0b02ce093c12e8fd5177d3f4e02581a30c56171c2ec80951f763f4c00080529fab00ec0c9801d1f4a2f6409c80a917063f4e02581b701a6068c7e8c60b0de618c27e7c0d300a63f3630287190bb13f2e38d85fe9f932fa47e3c2b5186d3f161b783449f8717443194fc18e421ba27dfc633011217442fc419d8b3e3eda0cac195003206727dec25d056a0a827ddc59f026204cc5ec8fb7177d3ee60b381a29f433e845df4fb7817203f27dac22f011219347d9c7190be13ec604e822f0c9a171c2f88089070e31627d7c0ff0202040c5d48b991f5b00e403a4f9f87263162637cf9f181531a66378fad18d2165461b46fb8a5217562ea86fa9f5b203c63483e105223eae2b185bb1f4f3ce42bf4c69900231a47d38c589f53006c01081929f4f0c845c145d78e56175c38ec71d0b453e962cf80fc9f47039c5ec4f3b8ac63cea7d0c25d186d3e7e0db8b829f130fa41d18f7a82f33e24330417782ee05e42ac4f9d8aca15fa7cdc5630b793e1e7c386609f331c347cbc7210ca9174e38785d30cfa0a9a7cac571061a0f727c6c3bb079d116e2d1845b1f1a1c7a7c9c5790b8209dc2cd4f918bae19e27c7c56f0b791976396865c9f1b1c843674f8b8e563e2639686528caf09240bac5a302ea195a35fc72d0d7d3e1e396870a9f0b055423947058a861b0c38887048d6b1cb435a4f838e22195a7c0c50705fe0df27bfc3f30b7e165a7bec5b90a4e1cac39686f49ef715fc368c4590e1e1c443684f798b7e16727bbc0cd003a06627bac7190c9919b638c866c9ee70a2c2d84f71863a33c27b7c6f30c153db627d8f6b8aba125c7b4c5a30db605d6388872282e705cc0ba85589ecf0fdc7ad8f609ecb11941d94f638e321aba235c46b0b61118e23185b09ec32de41ff8b7e9ebf055c0ac8f5d8b8616c27acc2e31eb13d6e23284449eb30dac1a04f578b460a9c38f87210cf53d56285854f1ea70a3c2d84f518a9e3d3e14685b09e9b100c2d186bf1e971cb438e4f498ab616042488f478e1a1b6639086d89e8b168c32486fd0e493d0e2a78f418a1616c279fc41f08093cf62ad856309aa143c79dc5810b763ce63858f378e5a1caa79ac0c101ed3cce2a9854909a208642654f318ab60fa42c245838ab615a42c14f2f877a0efc0114f2d89fe08942974f2b883e10b4794c3b708053c9e7938a6f07d22a0a793c3e507ce29ca2bfc55b0afd) (ReplayFast.packedGroup 6 0x16945228bb305a606e414885ce948b060c0ce86610aa21514159820b04e919562e585a90b4a0b5c2a8854503060674330820d04dd172e3fc85cb10ae195415381b920da208a32ac8450cf61a0439086830cc61cdc142853b20d216f20c1c6610ff216a42d28655178e060c5b281b717922f0c12d8bcb05a6172a0c1cb651792060c5eb8b57173a16545e08ab9167a41f45224bc1973a167c444843517aa11845ed4b9d8caa2f1c3fc81b917822f5c0c18b9d007e06dc5e1816f033212842a783cc8cab1954831865503062d5c33085510a8a41ec1378277108a2274411907d8472092432d86830e2e19e283dc183173a41e605880daa0ef1acc33b85ee8cab083432a45ed8c821b342f6507583e24092839c20d178d1d46832867c8307208c3a8818320db211442b8c69852a173a3a8c1830ff22f245b281b9036a2f1c5e18c690cab2f2c2e5c845052a215a0c1cb650cc22f2413b80c316ae21143a88823113a060c390870d0cf1060e11c804716ae198412787f90caa198c12382850512060c0c381b50536071c5e1863d04c21c245d586090b9541ae2c090418b461c34390871e9faf0bfc2554c2f8cb218de37e863697b7167c2224661908a198414c883296b302c406e4661908a198441946798ac61602330c679047a19840c08bdb05422d648208a2497b719845ed8c2f1fae2f241068fa51fa6007400b8fe103252f6e33087f90a9a15145ed82b3042e086c59d81a120d63e9400e8017033209ec44c84cd89ae1332835cbc7036e2d925edc6610ff22f2c8358c1f058a167c07e80f90b52007400b80b317b6064a835c5a90b3e16942d3821d05a603f47e9801d002e064c1018b73036e08445fe4bdb83e204ba59dcbdb17ed283639786c18e421b02330c56f047a1fe48368a0d0abe0a1433086650cd61cb438886830ca6197c39b824704a6062c0d08b3b20d616f259dcf8f0a9a169c83990710b3e2d2421a8b3aa0e7167c5a28435166d41c626b84a6a0df143c2664a0d94963e3c506872e9497167c5258435148941b62b7855b0b021c34506c7210cc640c233cc7f9141a08f433c506b8b3e2d2c21a8b3ca0d3167c444843510fd28363fc8a0d047219e614286610e5a19e4833c229054d4196388870e8bf317e40444bb5979606745da4f758abe08e412446398c723dd4117506385662f22830c2a71f233e44330505f82aa0b4a82ec1cb0c7a1c24317905ba01241662578520a0af15b421985bca0a708e4123504f839a413600e8fa497df07041628fd304ba2e3c0ea8bee81f7167c07d50398b3e009c0148b91174e03ee059811901f540c611e829905091cae396872b1f353ff62ff871b0bb5020e10d80e5010641327fdcbc509ca2f42041c21701062fec0db8b709ec33d845b2443981d210e45ea4fc7872630027b3c1b917d5020e041821b17b5173e2af85ce971312841e640838436020a4fecbe502662ee22e7c2392081020e04080830096084c2cf85cf13e224d44df81b7207203a45b68b8116ca059c7d281c7003a005c00f809f016618f40cb834916c21c242508b790b9a2dd416e8035002926365ee813102662f140ce8bb08b9f144c0724081843a02022e5c0d3015202845ce45c7838e02247ee863a8a3f1c6431c425da0622e245c64081810203945ed825d0a3e0e545bb451f81ca2f6c040825d0132012c10b821316da017c04480850be6172c31d851f044615342a28b77096a13544fe451f82ce017c0e78fe1038e13945bc90071fdd09760db873b04ba14743fc425d836e026402580890be217d42e385cf0bb218bc02987f90006146c0d24085809602242fa85cf0c5e0212040cbdb01ca085c2a6854501022d9c0db84d517c612d4289898c810b145c804408184ba167c15a82130542055c12780ff01023f1c7f080731fa60d14042851f012a3f245b68b651ece139457082271305147e7f3904e810b3f9c5e88bb916f202a404a8ffa8103167c040808507160e441cb83951ffa2ddc28f85c70bca414c62d8f5b18bd414e2cf834517260d2c01380689f8f0ad4150824f0426012c2cf8fc7069240ec00f8fa51fce02242fa85cf0c5e414c0db8b6d16ee41560b384b50351414e0258fb9034e12d46094fc7856a0a84127821300963f1c5bc8c15012a06dc02f80891fe63ee2819c7090c5d3f1e07f82b50542093c109825d009601848298fd31f8e1394819904fa09e06dc5b18b6501523fea819c59f012a3f245b28f67130608844f84ffb8096167c044904f0be606dc2e58b650892184c7b080ec9f8f2ec47fd90331f8d414e030804b20a202242f985f50b96173c31d86090c5e41545d88ffb20a54156030804b02ce3ee427281b7038e074c5af505381a62ec2828c095011e2d7a827cfe7009602242fa85cf0c5e3ee45d88ffb1f8e3052826c513126940e60d981b716d140c60ec81d317d9097612e80de9f7b18942eec7090bb9147e02585f10c5602241ca8b77036e147c8044c07809606dc8184bdb81ca085c81c904d180e09747de82a10546084c5fa80d9033a2f0c5ed8131209216a42cf801f01620d245d0812918060404272875b122602241ff85f11812171c222862108960542603c217209a40e4072859f175e301c099814117b630247ad904ea09b017c1098bf4a07302545b54c07842e2ebc81c804901ca41242cf80890be2)) (q (ReplayFast.packedGroup 6 0x1c243488633041a3f7c5ff84b5167518ce0748c45008e30ec5fe86331871313e2cf834905c60b647cf813d00ba011c62780890116025c2db908e989f16dc2fa87090d223e7c0238c59189e0c6c21a830e96772cec5fd4fdf988a300480a8c229ec7011c18f859f086a10bc18783a905b20d2c1a34197832e3d8c1088217181d3d8e0748197188a10dc7cf813d00ba167c7b1821304120d2461d8bfd183e0b8c25a8095036e42ac61c4c4581ca31127b1c197181e304c21b859f041a0d141a4834b05b20b8c7ef90a8832f10dc0748f9f027a017402385a90b3e169c1a283490696008400d82d905c63d8c108820b182630446068fdf005a0c6c04a908d0112018c2f882030e321794342806b05ee097424681969ec710dc7b18209214a42c604a8097215f42b48038c26a14b03a42cf843706920b8c7cf813d00ba011c04485f10e3217642db909f808e302c62c8c2d189e06dc016831b00ad3d8e0748f62a0bb009c035443787fe03a47cf813d00ba31848528c15086e30f410b820d213e417221bc3ff01d210da852c0e907fe318410985b71879427e04a909ea137093c06f505d9806309480ac1b7010910de2db8c6081d30174023859f01d210dc80a82150692315c60c82e3189a00b418d905d18ca401c5cb808b041e08646148c0903a6059c0db81c500ae177431e505d80ba011c04b8387041e086410d8c291812310c0db813b2129405621b80e900ba011c62f820f0432086c10a8c291812310c60c809502ce06dc09d9015066a417280ac047214510de84d8399042a086410783ff027a01742cf90a5068a401c1b5834905b242a485680470a4212bc5ff8c01086e308a5ffc047072640545ff50ad812a022c5c74bff808e1a44317831106362ffc6108167036e0692854c13d00ba011c8468c0d18262fd4608808b004e0e4c0db90aca14b085410c820f008e30546128c03012a10de0db81670a4212bc21b9018a137086410783ff027a01742cf909b214a0d141a4834b05b20b8c82c90a8a15b0c6c84ad095011142a609e805d215230146138c53189206dc04a839321570c6c80850a9827a0174023809707123f7c6008c2302ce429e0db9018a14b011c62d8c251806025c1c48167036e428e82c9018a13f0834612509b842a426c609509d83a2020a074c0e9213a086c621509d8502085460c40e9a13e03a410d8c3a81d3427c1ff80e701d20174023859f0726428c1cc821b20da427461e50a387fe427c2cf85a721460d141a4834b05b20b8c1c1806304363f7c83650a3843630f284fc281213e428610a8c12a13f0a041ff80e701d20174023859f0726426c1cc8215182a423484ec3450116009c1a5901aa1370ffc2cf9097068a0d241a582d91fbe426610a8c169fbf017404b831f1fbd425e10a8c14a12b17d42ee8056a12731b41ed8bbea1232e5c8038c64a11f2e648038c66a0db310c61f8b9107fe41b2846cc19171a305c1ff900718293ebe5df8c4501520a040784ba198b22f8c7f5838b02062e4a5adc5b7174117ee5f48c451f5e0a040e780f1001e07122d9d089181d10062fd808882db108c14084e507fe100419b81c903960cec5ad85b302d9422e62c85b718ad422683e8c1aa10f0d2c1a250858b963fee7fd8bd8a107139419e50818bba1ac246ac10311a905b60b6816b0a0a3d2a19bc2810022004c0788337039541fe2db8c28a023011c808507d8b6e30627f5cfeb18b20e34630507b8be20222836d007187941a67f38bc502ce4062831c393179d41861c98c3a8c6712d431950199f7e0692381c7210e06150a7fec46907653f7614b8fdc94cf167c533829915353fe601f80cc9fef0a0414e4fcf812606dc2f04ba189ca317a07dc02700522e2c07d8ba08c670c6c18845e1808e178436686330346003c0018fce8bc3011c2f0860d1ff13e7e1cb8f9e9fe73fcc0d34fdd8b3e0a5452e4f638b6e306a339c6f30ce5307660f825117652fbe00a80891fba1722320c6cd0c811a26384868897db05c410146978cee1a5a5edd01901112f5e2f98088979302241d48f630be12f0601480470126040402a8ffd01892e7e6068281183d2e767de814c967b17742f44a5785020712387c41f076e10b4202465580be07122e5c6610306195438785ca948b19e4512c1bb0c6e1c4a387c19d0b5215442a285a71fa63f9438746798ab619e24e4cfa5016604ba32ac9c90caa2fc432a89c90b96060c8278bed104620345f7906c9393060c4e4904d032527fe10f82aa9393167c00b80fc8e1f09d4108820b0405195632a85ca8cc70a5415346558ff219542ad86790e1e1c4433e81b90302060c0ce8661028a29147e98a4b209e198c0c382ab144a2fbc1628c0c8cc7060c0c08fd31496203232ac7f9037206040c1819d0cc2172c0a28fd3148a198c0c38a4b137e27fc32a82771391292e2d485a7142b081c10482048cc7198452b8a15149609dc51282ab052a19ec34087210d06198c39b82850a7616f2522c5510a8a09bc1068c1c8cab0a5411c85cf050a06e483045cb8cc2172c32a82770546011c0c1824f0b3e03e47d280ff013e02cc4228823113a08e45228ab9173e2e7459e80d2973b050409f8f9b050a1cbc5abc7210cc52cf601486058c0a1c642fe80c69573011c0498133029a034c7fb8624948b172c32a8183104621140ce87f90b52) (ReplayFast.packedGroup 6 0x30445fe828101e203bc00780ff038a073c0e981d117d72e2c8128bea982317d4384862f008e06dc82d4b9f8bf6021402e80470b3e2e7c10a8c0f0276022482c85f306361c6c60886130d3e3d647fa909718ab0ce41a583ae973f139c84c45fb89ce02b40428c270bf62e7c4f7cc23042e2fdc61685a90b3e15342a285a7096a13545a48abf18aa070427281c3184a27bc803820298ab084c6064b9f8bf60a442878fec8bf702b42fd900320fd17ee0568c1f027608545cf8c0c89cf139c2fd4c398502094452e4b3b836e2cea2fdcc55187217ec2928c5898ab02b42fd8c229873086c10c859f18aa17ec056805d18722ff410a8f4b181d30e602e80470bf602242f9871b0c2602b40428521211a0a04078800f18723002846c5fb21413d2e0b38c4b987214822fdc0ad010a167c2a685451e9617ec10b80e509aa14948368bf68bf7167c62a8f4b1896084404280ad0bf5312e0568f4b00ba011c84680890276312c622508d863e167c2f885f50e321c242ec86910c5e4234224907f0a4a011c6059093036e015c001909b034541fe60f907f18593d2e10d82190b3e315418f805d008e42ac04485f10be61c6438d85d90c2618ec5cf90a505022ff40db8058973f017402380ad011217cc38d8613038202145cf80f1013e02a47a550aba1560c7c10a905980ba2fd40db9059215142ae0569087842a30322fdc5fb063e017402380890be217cc38c871b0bb2184c31d9087214a0a042928c44a14b021402e804701e200040078057044607122fdc59f173e17ec6165087981a149460d4ff398520f6c5d94f4b81b62eca056c20b0159315e2598c5698ab11242da4acb8892021402e8c6d18322b2c62f8c4785be420a5d0cb4108662cc25aec3db01a917ee2898ac08b6b04ec09e8c4289cf0e1c80190aa815b083405640af9fe60222056c0ad010a083c61d8c4517fa167c2a68545210d02b62cf80ad089202ba259c59f088a021407185a91fd6314c8038f591eb6117c0958c471742315419388ee815f083c7cf8c6d072a422a056d003041e429409d805d008e083c04480850b3e15342a284d5211641b42f9871b0c76184c09d808500ba167c6368b5d08720a040b38ac101de03c40e28abf0b6a17ec05180af015a073c27c84b31e962ea40848fbb1731138607780f10672138427385b5085202bc0568f4aa1631a3c857c71b0d3d4236023831f211942ae1c48c56a153011c04485f10e32176402b80032031429660485b7181542465fe906d1889423e1048bf4a11b0c3c18982d905be31748178c60a10f1354836c4b520bb144c5a450118412303a7fac13b010a017400882df01e20a0484b4fed843631127efc0891fea03527b1c59f187e3d6c5f04c5d8b3e0d22625c525183d31262cf8bdf1eb6309a60bc59f17763d6c1048bdc9777082460b48d58b3e0d2417182d9003e111414081c1052216a42d285a7041e2eec8038f5b08be080c16988d5171e26d41128a96971f0c8418d8c4a91ab16a4071812b18422e3c5ef831b11a92eee02e8047180a309c6248167036e00b418d80570bb21c642e2862b002a3ee4054824f01b22eea627c325075131361528aa297cf167c222844b0276011c1c683871fd62f9c62d8f5b17ca083c10c8c25180606dc15280591f7a054a61cc047095e40640db8c2297cf0c8418f8c5d08be316a374c6e90e4218ce39785b88bc3167c1a482e30522038c2d485a5182630441ca83870636306c60b90071eb62e34095820f17ba0b4c0818c0d054a2382042d003010910e61048c1a886f09442f04197871a425a074c251208d02160748197010a315c21c8c391596310c21b8fed02622f9a21bcc6d086e0e5402e804702ce083425a863320312b2e61c805d02762b2a61cc08b012e4242565cc6d0b3e315c1ca8047011217c438c85e5159630a42928c65200e2ffc5cb4acb98da315c1ca8047011217d4384862f041631b462b80471812059c25a81a9049e094406f8bbc887303a40cb8c6d010a315c1ca805d1832084460484b51596084c621813b08712b2e0cb8c19012a082461444398422302421c8c5704124044319c1b7185110e62cf8c5706360c7c6268f5918c90216074819718da017462f8085012a30a41068c43041230642728281041602546148209183231b46048167039618f4384862f0a2e011c8048051155105b625a8aca810b03a40cb8c6d18be0e440b68c43042630642728085086f085c604408581d2065c636821318320174071820d185206dc042843912b505b6074819718da0e4402e8047027602242f9871b0c2618ec34f843704223064272828102da072c00780ea886f03a40cb8c6d0722017409d8047011217cc38d863b181210dc60c84e50502059c0e54437832e30240748c6d00ba04ec0238209185206dc2928c65075e0d2c1c880890be61c6c34f85130a2e0cec0099018832f03a421b81970c6630e4627808b012e085c8364c4f832e03a421b8633187231147cf813d00ba011c2cf80890be21c642f28c4f042e307c2928bff20d9313e1058632987304f402e820b2162082c2db8f9f008e02242fa87090d2217c438c86af0bca31646168f630b3e423c5ffc1d3210e4172319c43701d2313c31980950116025c836820d215d18ce0748437032e313c622859f06920b8c16c8f9f027a017402380890bea))) (q (q (ReplayFast.packedGroup 6 0x17d43848609173e02b421c8197033a1ec42cf80fd013e2e6c7f585c91246413c0e782928f6315142a684d500c231845dc8c5f205e0f6c3d84293836e15142a684d5008e2e5c7da84b5202e0a4c0574923984a30745d98ff300c2411a2e4c19717363fac02385c9211212cc612805f02ce40bc8534197810a2f640429003032d02b610c8ba50159182e4928295124502b63058c010872182c056819d17362ebc21bc1b7086e2eda5d7c439184502b6042859f17a22f0c2248085042a2f140b38061178e02540568bd520c6312a305c2190c1606745d28439173608542e48c251753300c5dc81b7086d2e96042859f174711240564b9b8126025480090ac8b930b7c1c680610b3e03f404f819d008e02242f885f30bea1c6438d87090bb21724304862f17322e6c5cfcbaf208a03525cdc59f01fa02cc04f819d008e059c00a8029174a2e6c0db82511f712e662cf80fd016630345d18c0717e9182e0428bd1043210e40428bc70b3e11240428bc3036e08545e28167071a018404a8047015a428a21cc0850b96167c10784391796311407e801f0c1613945adc3491879182e8088439841602142cf84390c1618c61a48bcf003e03f2305c439041e167c55f84490412167c07e809f033a02142e58047015a12cc2f08c1318062ee40b3825101a6182c37986310a2206a22f0c59f01fa027c0ce80850b96011c030839109ca2fd45d8825101a6182c37985f70112024c0458bdd1fa62e32259c085015a167c07e809f033a011c60d8c6d1676017c7cf860b0de617dc2f080888873167c224820f010a167c2598349003e3e9421c44b3841e02142e58feb09660824844805f16b62e5e2cf80fd013e067404280ad177e424c6058251208e1786049808b0bc12e4e0429084971f017c8234b3b808e2efc3268c0a957f02145e749ef827e2efc5dc88d589ca2ec2326c25101a517865f48fd3173112ce042843997b2065e2db8bd481df1a342ec40ad827e050c5de819d17a9021604280ad012a025c0778197184e086c4f74197841a03be21c8085015a02540458097032e12cc2cf80ef172231148038c3d09ca260c21c8197188a021405680950116025c2598b91200e30f4272859f00a22c1a28ec6ff0d061a0415540ef81de10e60568095012e065c0498439189241fa21cc0ad012e065c0498439182e404428e821120f91476056908f0126025c60b8197087202140cb854d0a8a135484584b50b3e4172259c59f0a9a15146138c3f18ce2eec1408ac10a362afc10584d4832f083c0568095210e307c077c281010a167c41e40ad810a02b407781970966039410b85b3209206dc32644b38436065e07780ad010a16a42cf85a5032e23547cf85b30bc212cc1408ac10a3a31b47ad82d317d2139e1528a9a896703bc46a8f9f09ce31142598c4291ab0864077859f11aa4184565c4491885235646a8b3b1596065c05680850b52167c2d28281171e3d6c1698a9b054a2f8a5c7cb8f0b3e02140cb8281159630240db8954971f03bc5658fc7036e065c14080850b3e255246acb3b1596065c07784e7010a038c2d4859f071a0e4c46a8c43187a11147b18f5b200e3d6422f812b17222e3c08188ee91ab03bc1c9838d09ce02b40428281172623545f34b93838216a42cf85a718be401c1018b9703a626e259dc19709ce30fc62980ef0432139c1c6839318b623546324acb843202b460f81971596308a533cfdd14cd2b2e07784e7015a0e341c98c2511aa30a20cbc0ef09ce02b404281971f3e16cc2f085fb072a315a2fdc5a90b3e16946228c1b18da08447ad8c0b05a62fa40db82a512c117860778f9f09ce319c63284b3872a12ca2d9cfff1859065e0778215181e304c1c981970bc23062077c0ad010a17ec07785b301ca085c59d864d8b3e144c4c145b3843603be2fd84e7010a01740238c11011217cc38d86130c762e7c2d9864d1876304402e859f05022b0407880ef001e028c07f81c5039e074c0e88b9317521394628464d8b662e7c2738c1100ba011c2fd80890be61c6c34f85f10e321794042859f0c9a30fc6228c47187a401c5ff8b908c9b16cc5cf84e71822017402385fb0c9a084404485f30e361a7c31d8613010a167c14080f101de003c05180ff038a073c0e981d1175216dc5654ba997522e645f9803f00e916ce3268b9f0422167c22485b2973f0864326c4e7182217ec02e8047173e02242f985f50e361c24309863b0c5e2fac3268c3b010a139c608805d0b3e0a0456080f1001e07140e98b93180a412c6054c0589ce304402e8085050203c404f8047036e3ee4804824f0a2e03647d7464d97d630ec5f58c0117d6139c608805d008e2e7c2fd8085036e3014326851718b130165f58c128c9b02242f887190c9a02bc80c824f02c23f740e681cf045d2fae2a28b9f0a9a1354042859f21222e7c5f58c0b200616dc6044beb89ce2e7c60885450a9a1354042859f20da021405684e717d6017402380890be61c6c34f85f10e3217642cf909f1eb2318416f8c5497d715142a684d50b3e30148368c66973f139c60880ad00ba2e7c7f68beb1e962ff25f5c05d008e02242f9871b0c76184c2fd80ad010a0a0407880ef001e03fc0e281cf03a607446258bea9fdb139c6088b9f2141304609d81311ec616d25cfcb9f0bf6021402e8047011217cc38d86130c76) (ReplayFast.packedGroup 6 0x10762cf841c92b30cc40cb4933810a2dfa491c08516f923560428b7a8d9b02145bb46a5810a2dd234fc08516d51a460428b688ceb02145b34671810a2d8a337c08516bd18e631c81c68bff176c38d85ff018d193e28385b08c9b2e74029464980ba028c08080ea8c771964318c6fd0c9118be03b807502ae18bc285828b03fd18be03b807502b2055c28581f91eb918ae28581fe8c2f0264152822e8c27193c31d46118b8618261458f408bef142c1be45f588c205622f9c46102bd17c623084468bcf1b3433a42d58c5e1c2433842cd85aa16b416644398a2e2d2212ec6770d49065e106808882db1c643084089832e05b4042825d16f22dcc0308fd9022a03fc7e9819d010a167c5b78b6320a22d7c5b08049027e00bc21c80670bce1c6c2f985f501122dec1c78f5b16fd10e604281cf03a6413c5b6425d810a2dcc0428b79032e05b40ce808516de40dc5b18b67027e0a94042819d16c60124030859f1fb203fc0a686270de617dc044838f08922dfa113c0a101a5065e1058196838b02145b8419782da06742a8854504ea038c330808516f2083c5c184e504122db20b6c16d0422065c10c825c832f138421c819702da08640428b6f0b3e2e0c11381c4832f02145b985a50b5210e4169816d0422065c6128be5182a0a941408aa30432144c630419782da10e42d285a905a608440428b6f0432065a273c08516f110e6105816c886f02145c0416d8b6605b427042938442180a113cf5b044302147f741c5810a10da0b6d00302da10e20cbc08517062db45b384e5050231320b6c215010a2de40b685f109ce02b430182810b3e3d6c09d805d010a2dac1498f6116fe012c0b3838f032e1c6c2f9862d0cde02240e28a671536093c1138fb8838b0a0409d805d0b3e0a8c7fb824f01b2027c07886170de618fc0e2822112a9180e0428b6e89cf167c22484e68bf717dc04444e78b4a16a40b682d3010a167c5b68b6f16ce3d8414084e68be305b42f845f5870a410a2f8c13b00ba02145b58b7b16da2dbc025809d070a0a040b380890be61c6c309863b038a073c0e981d116be2da401d85f11f762d8403a80a301fe03aa2f8c2810b3e11242d28471010a167c7b08b7f16f62d9c2298aba8bc302141288b628b9702145c145b3810a2d92270c08516e510e60428b83086f16dc5bf416d841205b219bcbdb00d50a4e2a8854504ea02142cf8b6b16c62dcc7b08c3882db02b4107816d04bb3fec0c1416d810a15342a28b6b16e62de45c1828109ca13540b68b76832f1a7c31d861307fe02145b58b7316aa059c140833709c2072a07dc08516ce026c5bd40ad96da021605682170b3e097425980ad010a03ec1098bc481f7065c0428bc7178606dc12e8bcf01f6021c03f80ad0b96011c2a685450b66039426a902b12b224cc8048fe10ba2401c18f8bd284bb02b4109859f086e03f400b801d033a065c05680850b9616cc072829308723f4c7f08083032609722e4c6f30c0510e607d80850b96263427289fc81f702b421c821701f510e62e480ac81f710e42cf84b30872065c0568085008e2f0c5e78bc7036e03ec0728395096a084c8344439815a085c05684390b9317241068b9a8b930254056808520e510e621c80ad010a172c2d9851501c916ce10d80ac887302b4109843900be018460a4439810a172c0cb80ad086e084c10d829301ca011c04485f10e3217645cc84e5202a300a21bc0ad0426086c5c94197841a02b6042859f015a2f2c07e801f16b6021405685cb032e2ff41088c0f09ca0864622419780c202140568bb51796167c07e80b3174e3f6407f8439173640e460f8c070bb61c6c2f38197028204cc6218be11ec63f4c5c8835100d1065e21c80ad183e02145e5859f01fa02cc5d38b9b180e176438c85f100c2011c044838f159502b621c80850b3e02b40cb821104322e8c2cf80850c62167c21b84b3010a011c2cf8bc717563f9c5ec8095072a02242fa87090d22317416c82e3179a0c6c18783db08922f5221bcc5d003e036a0cbc59f010a2e8c21c8085032e308c5e78c01012a067421b4197887202b42cf8197096703f419ac01f0691065e07d8085008e2f645e38bc320560e5404a81b718ba0b8c5e6831b2152174400581a481f70214023821518ba007c1718fa5179a2f1c5e78bc3178a00b418d8095036e015c2ec87190c56416a056c19718a202b407d8197010a172c1088c5909ca304a07dc197157e067407d813f176d03ee21c8197157e2e6c0ce80fb1752308a07dc0ad0872065c55f819d0aa2151413a80850b9612cc0e080fb0b660e3c1c88335070a17ec63340fba09e073c030859f01fa027c7ec80ff1736067402380890be217d438c87090bca17643048b3b0b92178407d80671716014c0f48f668bc3018402380890bea1c2431785f10e3217940e780850b9606dc7da85111fba40640d383330006058c128806b175a07a45c345c9808e2ecc3268bf68967178480184b2832f02b421c80850b96065c1088b93033a2e6c4f790030b911ec6152814c8b932e4c2cf80fd013e06747f580850b96011c2e48061011217d438486090f622354272909301a923560238b5d18311ec646a8bbe8b93011c60a8bb918be017c1ed8fde8527309460684e51859065e5d2859f089202b421c8197033a2e6c2cf80fd013e3fac02387b10112)) (q (ReplayFast.packedGroup 6 0x1c347cb8f749fe7196c38b857e9fdf14242d84fed8dba19627f5c23704913f9e6ca81031a113f7e2ad82991e7505d60ba898c9fbb1c347cb898c9fb715a47e9c55b20d53f3e23c84909f9b0ccc2014fc7804e014a25ec4bd0ab13ee638385d50a4d3ebe37386668df71bec3834f9f8e0e1b742474f678cb63d9a533c2390cad09562b4823d0492299c12a4d3b8216040469d4f778baa1c1a7b8c55b177d3d9e38b85809a9f04146a740d39f9a034a7b1c03d00f13d8627c81c30e3a40fc141417d8b4a05ee0bd817d0ab13d7602f85f89e9701e41478076867b0e3416f831521620cf278cc39105be12d418a4e198286404a70bce191e32114c70b4e19889e115c70c4f3983ca01e278bc56b0b753c1e16282329d973b2c1928eda9e0b13ec61f472b8e561c2a6fbc4971b673d1c2c0449588f212526d8c52918cf17543894a0d941a1012632c3ff067117b60e980670bda1952630c6d30e45317e01a80c696b70c9c5ad4c5b814202a46824c57817e03f262ac0491fbd314e02184a10331314602180228c2715ec2ac422f845e184c32a4c4f8956141c284807c989b05940e881c6989702e407046c58d8e1cd436286e70a2613a429b85b8989307dc03c467d9f0619f2623c2990b063ce42de4c4380e604ba61fc477092130f63698734987717042d84c39816603d2616c5130b7530a62a984a4984b1b9c5fa4c1f87760f3260ec3f31f191bae24786db0dd5306e5e58beb06c530662af870686cf2fac1b34c178e0e17542974c138e1a19e2607c4f51795102e21a840a97eb13cc5fa4c0d87760f42605c295050d302633c90650ab6301e27e8700980b0eec601c2ff07a130062e1846c97ff19947c18f7497fb10ac20b4bf58a2613b25f9c15505a12fae35e86a697d31b3c22c4be7885e101a1b2c3a109fa0d925f2c0cb07a12f8e243848500450446213811097c30eec20a4bdd8776105a5edc06100be13cc2764bd5844a07725e9c71d047240fc1444bd18d561b125e6c23905112ef6030805b17792f2e030805f17752f0683286ea977f41042bf4bbd87420d92088c05d00b6052c0884bbb88f213ba34ac04b0d2a40347e19013001606925dcc01703252ede01e8076976b00fc0cc4bb1976a04e45d84bb5976a36c40a08df6976b04fc09d81431b652ec609e813b1ba52ebe18880ef00ad2eb67d985e497570a942fc85e705392ea6016831b062203bc02a4ba7974a3abc1938ea4974b0c6c1908ea8974702e407a4b9f8a160e02311c0670c46053a5cec0b3022a03d2035c09100620d740354b91972240125cdc3f708812e6622f8446972f2e5c1c483931e092e5e78b83871e0d2e4e1fb844897233eec0fb82c2971711a41d542cb97160b0e16582c30b612e2e091846b046601cc1d84b5f83ee2d7a5c3d03303452e0e25084dc97031bcc5bfc01d01990afe15f85b096fb009c192835d00aa2cf659e80688c0b02843024b7b883e1c025bcc281027603aa5bbc2db061d188e816862296eb0fdc7ad4b7384720a0a5b8c35d00d12dbe183802103312db61238f970cf60a9a5b5c41b089107e60fd81f90b610ade15b85b096d3008418345cf8b9e03125b3c3db01ad2d9634e8fda8d6f1adc0a74b6385b60c425b0c46b02b92d7e1bc807884031a042d141fd840216bc0fe4b5d89f61b5255fc6af07511ade55f86248a871adc2a14b5b8bfe01525aac37700f12cee32081c68c73017c0e881650c712b2e2f48abf8c02031a173c5a30d020aa2172c2e705ca156255dc03b03f60dec03c4a678cba194a52bc7230e5b1b4c22c462f8b2a136a139c039023e18ba135c26b0a9609ca339d00b062118fe31f867305390cde02d83368e53012c80c40af809602ba2e8c04d0ba11c9e02f8a568e4b025c627472180c2420a38fc061188d1c6e02690548e33028c5e04711807e3dda113c133044d1c260998fce8dfb02147b046f3807e064a376c3291ee1015e023805680a7011c0294055808e015202cc04700b1124e2ae8492892b157424a40eb80ba03aa0d1c04b034501ae02d806a838f017c0e340ed80ba03b2078c05d01e10c46026831080cf016c033433b80c20cea187c04d061d0c5602683148627013418941a9809606a20d2c04b0349069e02581a681af012406b40d580920352069c04901a50ce6030833880d3016c034424b8abe092a124c55f049109362af824c848f157c12341cb80be072a19ec061067916062ad85808b0b156c2c241c980be072224bc55d092d123e2ae848e8923157424846e38e221b8a32fc7110cbd1b6e38886da8dab1c8438f46a98e421aa2322c7210c89005638480148c031c24300469d8e3241ea2e2c7190b891a0e38c869c8d031a0c340466b8d0619aa32dc6830cb5192e341864a8c3f1a0c30f46d38daa1b4a363c6d50d8d1ade36a86b68d5b1b54356469b8daa1a6a373c6fd0dd91b9637e86e48d571bf435546998dfa1a6236ec6fd0db9173639685cc8d7b1cb437346778cee1af2359c6770d651a2e33b868a8d771bcc35d46278de6189a343c71b0d0d168e39485a28e471c9c2d1471f8e3e168a383c7250b451c0639185a28a871c1c2a145cd8e02150a00ac5cd002917162e280148c9b024c023864c93fb0a0409d829c93df012c7dc4649826219224c6c55f20a5105e2cf84168833167c20c441b8b3e106a20ac59f0829) (ReplayFast.packedGroup 6 0x3e0c85585808997135c24184ca858f135c16351239f82448637b8526992b165464a511f8746149a843c56b210d447623c8362a2370f847c944cb8aee132a88ccf8304993b2e269870c99a73b2c66951178036066288acbcd02f22632395c72b0afd444e18684b6a223144c7d3510f8a263eaa886c043070542a68548582a2171b9c39985baa2130c0c883c1910955441683286789e2f145c78b4c138daa304a881c4fb0b4544062b18fd2a1ff158c7a450fd97822fd287cc4331f1143d62898fdea1e713ec5a950cfa0821612864c3e5177d295627d84f314a941262149048988f15bc6234623811a188a835c56b219109ce2d382728d130b743444e19809638621b1c4fb06c514e628985389e7704f483546c589e61b125b8c09116e1102e1db840a97cf107c5f34bbd89fa2ef25bec09116f91c861c887208e3f0e3438f4e278ab63cea5ecc3851c4d2f3e01790ce892b13d424a4bc58172036a5e1c4f32071089e02482268e9f01745e7805f178a08445e1821517b215342a2874e98370d141a183bb17970b8c1e84785896a000a3c1c05d00be2f323a7c4b509aa1d3a3bec18d03bd1dc6061824c8dd30554238436780c2017c5fa436383161242143c145043a0b5a0eec1dd21e60a1c3bb84f100c2016c284850b0f061e143bc82f306ce2f2a143c77703ba13c4030805b21ea1de41cf82870eea08943b685090f061e141798c1a850f077410e90f50ef210a43aa90f90f021ba4148805d00be0d8c3c386790e1a2d5c143877286c743d43bc84290eaa43e43c081dd043a1ba414885ab0b5e055416b84210efa0eec3bb839f09e2018402d83f304ee0f34237877105da10ac1b18f8f1e6e1a9a87ad0f503b943ee1e685490b3543e63bb84f1074610943bc85070f061e145e58fc10dee43de2898526a1eb142c879c76d04461d820eec7850a2643cc3b684f100c2016c02f81dd0c861af45fa50f389e214243c1878517963f0437b8528987f06242818c3ea1e3007400b819882b70b140ad50dd82de06c2861c55509a13c4e2978c670b0917462ab82708007000c2e84de382ce06a26a7c4f309fa13ec5954cfda1ba353c6f14b0f8a2e144c58746ed9e2633e43768cfc9e27430c789440fa02214a2060c0c1081d43be2ac82e521a3122c0114fa78ac63e9a713c2dd069a0ce245dce27036e4342222c4110889227e44f90ef1166062c45d50ef830e0624464489f913e22b40c688a0a1db145c2dd87310cbe1b8c129853f097143ae280848ea0b3159423b90590b0143a62808f48834b12d40d250e7836e3ec2872c11700ed438e27d85269f4f3e9c2dc50b982c642e2630cc6108b9438622f8b9a81ef104407b50df88ce16c27aec6550c823d7286ec10b020234f286dc0c307a543661b583aea1af05041ed80d4a1ab3e347ac50d3844a0aaa091c1230b6143460da8e34a19f042c0468068a19b15241e74acb805e02345654b918aa60f42139cb911f7607b413950cb8b0a319c293470984a21c22163c48309490afe16382bea193145c25b469b8d360caa863c5811f320922862cc670cf13b4e2e185b1058211ba666cccd1da60c8418f8eda9da73b4c1948ed0a1870c8418f8f1ea183059c39450bf8a06063412690bd9fda125a85dc72b0cf133366668cd3063a334285cc1b30e5142de1e683bb089142d601881d3066d427684e80aca1673fcc7ba50ad836a3912855c53b049142a63868f971fd53c4e78783291e25429e349900d1ede404c00480d4a14b11e427a8490a147120c253507fa0fe32e234dc69b0e29428626e84db090612aa84fd0af0c593b2623b848e89a73e5c12644cf89a6151c2674ddf86363b22565c10b1595352684f8ddf020a352284fc10b020234da84cc49d0b61425e2b185b8a127142c03983829f370a547cd4ff585be0ce2647c70d18ff3e5c1234c7d9fea161263acc7318fe31c40818c7c98e731cc63a8105191d31ce085810118e52b2e5658068a1233b1466640038026000c5d74fff8a063ffa762c31f064a3b12804c57904ee40225b6c23716d939a611482aa9b6b0f646da4ba985b62ea2713ce27037239a2847c1b3036a3312846cfed048d422e16d82f4a11306a47e880d6a10f145c2dc5085854e420e3408736a0ff06cc6634c43851e310a83ec1b7036a38ca83dc1b519f141ce24184d08ba317440d2506d85b60c641874689870a0d3419c82f50d121a822f6c3730bd70b8c1a0440f881e03f2075c28103a617ac0758001001e17b22f5c61918de19042f587270006019a835c3ff01e141a609c80a901ad0bae1758558a0c7046461c5061860a00fc255505f8256417609780b301f9106607183310831416e38386e709d1416638686d9091d41562e18f72a0a715e426c8596a0a314fc125504f88f2123a821c3bb08ca11a420b8b9d1f191ba62d785ab20bd14e6279842f208614f429c86e909d1412e10d80e4a08710bc27986c52085412628280650e0e1aac1b446eb89f6144c23c86eb09d14116064812ea087107c2178402a073144423e84e8a05f0a3c2858073040540ae01e807c82eb157c0ba5019995e39cc18d8e74a02b399473b84e51d01404636d86f8a01715dc804c5c10b31400e3808f83048d40061f9859a9acb07646b24fff8312125a7fdc39f0a4d3fde38685809b2f3cdc2dd4d8b9b2e362c0818d109feb)))) (q (q (q (ReplayFast.packedGroup 6 0xf45aa525ba4d6496a120c241004549c61dd841b02323e32937c425073a1172936c42b082949ae0dc81b3195d39fe66b8ea3036e39fa7cac3b7086a3e52934cf2f004603241e752678856425a932c07306fd498e2ab826c97a7157c5e95261903610d440c525f852a0a0a92ec229128d487690e8883086a21e292dce6720fa32f292cc24305c9197e32f8730a4af02d405b855882f3263414a8178a25b3f7433c4f8b9f1644b2201c42f080549561e18416a487490c50e525389fa305a882c3a307422baa84bd105212d49462898f7ca49f10d4915524d9e6e30b28fac29723e9492e40183e71001492685e8246960f2bcc2108b06a48f10ac85d5245886a473a921c43514353b962898ee4a47b070491e5241877a0be41e6523f9116108443a523d866213ba91dc47909d148e62898db10b09448636c9120a2b710ac8ad52378a26103a91ac189081d1016202871ca46708948e14a0d8ada10d41db8a0d0b7148c61798ffea193156c864522f88422c9a868c48921a146fe17691bea45b0be41e8522ba20a473a914c3e51005489e0618fcea2df11e427a916e8e57158c3955225813a3ed2846c3d105da41de84684949f9f0bb41e944078d7e101a6cbd077075108be04e822e97a3059c7ae436197a20d8237acd970de9103e27a8229081e3f3a911c56d076e10d450685bca44325cc210897e9e0b1b6c78251878316461a90fc0e3025131861d08c609f173e2c8b2521d885e10cc43b510ba216486e23c84eaa433144c2755215831648528d0c4f32341485e0c487e4a42b45947f68fcea4270634908d08d1f9d147628e852ea41f483c153516b88fa15cc28881a1097145862ae916aa2bf457c8b051578aba455a8b3c56722cd483e2ea867e97d308a47894961844a088c4b04403883e2fa4201520d844614a2905c2ed214148261118f12a40f144c8dd520586620bb41be52039f961a3a37dc2250df5101635f8404a40308a449651ff807a04b28fec56b15f5458e11285288c671b54319463da372319c7ce401582ca005431e8654947b120c25449a1a2c628f44d046138906184a5dfc5a30cb6091c29d8bbea3f747ec27b84f913b547ee593850513f147e62b785ba8607141c00d806f0606475a8fbc22303b50b5616a829ca1db15bc87651f58a26389a8f9c2370ad2094a8f8c21f054d459e23e851122cd47be1d083a3144d47b606483d0a3d711f428884eaa39b144c8e651e9902a0f8c40c51e7886610bc51f51e5903a0f9440c50cf8ab6433a8f1c3f5079947861fa83d2947b141451e51df884a107c51a485d87ca0fa442e51dd90c20f9c43c46578abe195a8edc87f066621aa8ecc425083e29e28ebc349070147561d0842514ad474e17183428a730ccc29c4f2b885a2fa479551d1886615b428985b88e5b1c8c21983e30e59473e2899096a39b15bc7be51a389e6468a8e5c4ff1361472628b8f7ca26b0ed42a09134a38f08dc2b49034a38b15241e28596a38742142dd51c1830e091a8dfc3b507991be637c90650b010fe6289870d0e163f0479b8bf507f2425a8dec435212d46ee6d88678a373145c29351b788660f947d351b5886a16e28d9c5690b0144d689a83d0a3632a242108a7aa06b060481a419382e6064a8d7c50705fe0b1a8d6c51309d214dc2dd51ab87d2433a8d4c18722c945662b491589ed706347b551a7831a31fe2b18c7ea34b109c2128900a34713f427f89e0a34313fc27d89fa98ff19e47a4870d0a7e31fa8cfc0c307c23b2c2c2519d884a107c58f519b87ca0fa457e5199884a107c58d5197831a062c4974b29a32e108420f8b28a32f2d0c2128b20a0a33e0c828519586e60f4a8c9c57b091615628c8ca370842291a8c7d18f118e108c523518f883e109c462518d873a11628c5ce79036e33428c4cb2308422cfa8c3c18d12593d1e7a3857ea30b0bcc6d9518385c646060208306a2ff11f48b34c8f830e261a48ccc8f0929240e8bf8903084a24628bfc429084e2ca28bed17d1fd542e604c90b8a2fb030c7c6517b885222aa8bcd179146e10a44635179884a109c4615177947210a44645175877645ce021803f07a1174e2e985808da31b442c24b6d852e2db26d9c4f51b66413a8b8c5030da924960c6818b1249453e8a7857e9ed33da4827516d8cb645b28b7c1891e9145b629d8246a2d706348ab50038abe400a8b4c4330b71459e18683e70afe1c4c37284b6a22711f428d9112991f3fb41264583991e160a8b2c237048d0bae17482eaa2bf13d48af516389f213dc4cb5161a2c2140c28089e0a2c327ec2828b2aa2bf13e427b89dca2bb00ec03b515b873211b28acc55f177d455e23c84f522ab3da42484c8f846e323a82dc47909ea416a8a9c36b079a0ef41dd8348a2a30f9c2bf514f8e1a1b04795514d8aee13528a5c14b111945267cc8584a28f30f422c4bcb804603345e55145911a0fa4431514382961f7a5f2c30117c945061458c3aa27f02cc066513d87d20f9c59a513ba14212b2864c56721912fa63608be8a273030c7ba513781c62f3289ac0c3049144ce11b824aa26316fc2d84bbb89ea2eea897c6bd0de944b62b782970b753fde23e85650e063fda0bcc17916e5299e2af8a669f0f0a5433c8f8716e544ae7ba91299f3219e2893d087220b441439851259f1616ea7d5c5171f5542ae36a87010e1a) (ReplayFast.packedGroup 6 0x416a6ecc50b1ea5365603283689b133f9c6c44d439a8637640828d949b1f142482a4d499a92363a2a5c54b21854cee14c90289d973b2c33c53398a264aa299bc50709492e4617f8b911fad4cd627b84290da9485627a9214a667007c1e0933181ea106a7a3cf47209d0dfe1c1837f265f0bb419886ea973f0be419f8b9ea45f167c56048db884a10a446d519da33a48bc5a051078a120c14883532d80ee0812995c487031e3f5a994c4f31ee14c9e21386d4a5674acc8f8532589f614a27b3c5691ece45928cbc947149e06244ce4c8fa32e323c4fa4df789f637da123c53f048d4c8e34686b8a64313ec63f40ef81de4b0298fc36f075d4c760aa846e8763112c1d8531b86ee2eda953c097254d3da627a8f68a63320940c6889685ab094416a81a6a62f15ec13a53158472070c1445313831644b20ddcc2f03754ab610e92aca6230624852514981864522939c27124e6036a8a4cf7507c24522987cc390835394e65483211ca52da600c8b68a61b062c63f530b89064c2628382ff094941be0cf906ea60f1424253507f873e14ba737c2ff079938f6716907f195938b671681b7036a38f2716ce2d037239ba645c04719154c0e04a9302a60b16a42d381ff25194c0e04c809d1931322e024804d19154c0602380950bf54bfe2d7812aa5fb05bc5da52fb8b3e16c27bdc567085a3dea97cc10b005e02340338505179d1ade05081330d6d498e01d8078a35b49fc17180889f9b158c6d94ddd80820f326edc299047a0a0a6cdc3b71f9934c66cd8ddb1a6112b628384ac9b3f02cc05b84169b37042c6984d998a92498a3c2c3950f09175e09a809b080114c627985310dce13a48d685330bad14c639987070a6216ea6a3cd99020a04046a34d999a6a042c6ee4d8f9b1e345a6c9cd1d1b26040c6cf4d8d9b1a040c6cc4d8f9b36040c6c74d45872a0b6c18c81a49a6335140808d30a5ef0c6416d8167072a06926edc1051bb51be637c852e94174bdc5058187135d4bde0c58189131d4b7e01592de8ca300ac02a415182a2189c32852f5a17a092a979c02700cd02a605480d4a5e3495c06652ef82e62ed2976c0a901d94bae146812a9f330f9c2b3857f1f324702974c1350e553ef60998fbc833712840cd52e78afa1372972c25904c64b8e25f8558a5c30c1c00f80cca5bf06e402952dd9fb216ca96dc3d907d54b660138054a5af01944075259802e496296ac23d05094b4e021802305fa066a696c05f00ba34b231ccd0f1a1218e46865259803e0c1a345c021003e49622f7c68b0bdd4b4640e843310314b3e2df8472a0e3120c838400d801a004c39452cd86be0782842cf1704524212912c84d02961f528d3c39707161162875c21d0a5d066e021819a8d97159428d85b8887f10fc0768fe30d953fde27f91a69827144c89090a497b70e7c1798527202243aa34dcf2f079918fe1c48143244912e634d857e896f13ec28992ac87f7108c36a427f8ab610a4609416b8a26158c2ad847d0cf2389c84b91bb25521c343898143045208ac7e086e50baa2f6c5e184eb096e12e48dc838f009a0b7c0d0840102d609747fb8c1307f60d3c19c416b84fe05ac31f8654a59702741c48fb4a55b11e436e86e7255a1242944c51325120b4c10e91baa247448c27452c980864a1a963c4f309fa25e284ac04721294b160bb81b0a53f03b494f8054a0db0e4c83652c3870e0f6483652c1871a0b7c18752bf814604c40764b5b817203da15ec02916b50ac615e82b10b612d9e0a08b66975b2f3c5d68226a57b0dbc03b801b06814ace959867aa577159c85952b98afa0fd295bd08323e10f7e21286d4877302841dc83dea56b0fd41e752b396ae4aba958c0e70e1d4abe11c82849f7b024c0a68fbd00a9151e2aa854704e144d67cb8239226a1732956d21b030207040ff52ab8a122e4425552a9844613fc8dd529580e62e7a91dc4f52475486e27a921a8dd3170c37451098a164422827c4f5209d3f5e2838fd6977b10945de5005856a4012853c50925293fc60248ff0975704d45d546738092429a0d2c4b50ce60692953c325005a01528b8c55d22e14a9622c8c3d0b794a8e2108700a54308c410351df885e3e3a8c8d1df232103ae04780eaa53f3f8c2ed44c98992156294ec28d02aa04ba413c295104d4a6e2bd8f2f24ed4a6621290c8a52f0eec1df80fca52b121c0c784a6a52739c40da8cc894af10cc52b5291884a2502892c295224a26320edc1c303b54a3e49f83e9128d020e30180830cdd3cae11c928e86af0d5c2744ead85fe0e0a74cc1871d5938be20f8f2a9aef0bf41de83d09adb07445b94d659d2e359471741d983b23a646bb81d51c75076694881d103b235b2948cd5903a638c24d1c297052a268a947c29505094a363018089213a1a4292ac0f324a94a2e0e18282a5130a4471340838426020c0e980ac96e300c45b84bb9803a2ee24e4c9c902554a1e1718022a50b0d1c24282e309554a0e05080d4a13b084c84e528189ca071a93fcc5d011149f61748340a4f70eec8f143fd96ae1c0c1fe8284a3e30a541544eada3e219f44c64ea799863a9c18d8eac87870f0c07992798686106a0bcc1c302f149de1208558a4b70a5452c51dd8052015283ed25b194641f4712485d90ba47720ddc187037549d60c3898ca4e709c4935c0bd0ab1090611f824096ab)) (q (ReplayFast.packedGroup 6 0x345c0788d0500120e541c9838d070e348c68f8d191a3610447ad8d070432083c10d8d0b1a1e344c3848c708013069c2f98d0b1a2e02bc68180e9013e06a469184b50012344c10682131a1e34346c58525203a346c31a86971e32339468c8f591a29027e0d385f31a16345c0578d03013e01fc96f8d0f0e4e083c10480d71a46343430684b526c506a60d385f31a1602bc681809f043608546898d0d027e09445c740e9834e17cc68581a91a3e03c468280af1a06027c2088d1900c2072c19e8d230436344c09f80e8867b072c0788d050352347c2088d1907ee069c2f98d0b1a2e02bc68184b500120cf468984e5042634320e5c1a70352347c0578d03013e01fc96f8d0f0e4e083c10480d71a46343430390af0395069e2f98d0b0352347c68b80af1a060f6468e81a726c24b7c68d8d0f08be1c9c10782090882348c68684b51bc6427c0e541a79a2e02bc68183d91a3a06a468f81a7026617c468341a78be6342c68b81a71a260834109821b1a1e3434691805f02ce12d46c58728834f02bc68185f31a1609440d48d1f01e234140d380611a3218662088448834f186468785f31a1602bc6818049202640cc0d38d23042a34346c589ee834f345c25a8d8b034d18662f98d0b1a2e02bc6818049041e08246918d0d096a017c7df8de28be706a468f82111a1a0864691805f0416343c96f80af1a06012410b8d13027e100412e8449039703c46828d1707ee104438f8d188353072c68582171a26072c685820b1a1e4b7c0578d03028206a20e5c1cb1a1e345c2f98d23096a345c0578d03013e08241068d0d1a26094430c8b668be7072c1078d0e8397072c63844c9896a362c00641cba5be02bc68181411a2e0f6c0db800d096a348c0e5805f062b085468641cb815e340c0a08d1707b6027c62a400d8d2a003418a40f1839603c468741cb8c5a083c69140f1a5be18b469184c91a1602bc68181391a2e027c10d82151a2634341288281039617cc078839307ee41a2316c4c91a1602bc68181391a2e12d41ca862d1a1e4b7c5b08c7104a2210c689462d9a2e132468584b5015e340c09c809f041208346868d1302ce4d7414082510c9a0f6438d8b611a3e347431693611fc6346c87080f096c3345c1ca80af1a0604e402e809f1fe113265d58b611e7600741088217041634346898d0f099217ca79dcd17072a08646914b61842e2d825d5d2df16f3082c6874b619a2634842618b608be7345c0578d0300ba04e404f904707b234741ed8d1f009217e42f38bd71fc62de414089fd01fe2eac15185f31a0d2d8668b8d23072a02bc681813900ba012404f801f0416343c96f821117ae34347f1828101e20fdc1a48d191e7641a2421c20d0426343c68692df036e4302393c0af1a060834689820b04a2342a30ccfd11bc5132612781b0839718642f386410c2a40cc0b382510e4e068c10f89fc815f345c0578d230432342c0e582151a1a083c6878d8b213627ba0e5c0af1a460864685804b0172341410d8d13042a3434140820f1a1e4b7c9aa805d013e007c31690331fc64dac80940afa6aa02e4682805d015e343c10581cb099231c46888d171a16012c1ca8bd726c2024c68d8d07058a2d8481e8d1c899302bc687820b1a1602e4682820d1a26082468682811a2e12d442141cb817234140578d0f041a344c1048d0d0502082c685816726aa027c00f90211fc6072c07884e5099102be0578d0b1a22098406f4621898a4b8a057cd8b0c424b7c9aa80b91a0a017468b84b5213602ba9aac0b91a0a01fc09e813b1a3e344c10d820d042e348c6388d0f1a1606dc68b87851a624d541d98d1aa6d703c41c684c987ee0d2468c44c7898e1322834c4491a3d316e06d8d028c9b0f6c25a9068800304cc04f800118b64d4c326534b9a264bde09f8d0302764d2a811c09300a92d866388b851a16408c0da8d111a123c1c16281ef83e607bc5b050239a1612bc6888f070412073c686902325ee13949b4cd1526cf436468c53658422342a9b1cfc31bc54d8604b8c70a6bf0c5c5bb53478726345a96fc09518e1422604a92de8c430e5468b41a98352346c1088d0d00be082c68782191a46012434e86210b6e347c223844b08ca341c0a9c2a502a506a61058d0f04324d1a004c13f009209440049013208e40cc00781a8801300240059088a6bb082c1068d0b1a26059c128906983523f44834535b83fa07440dc8926a6b30a9434e86210bf2179c127826113fa340c6828ff1029a027c9a95357826604d468182671a2549ae05d926aa6ab0c7c1908d1b08be34729a9c0ff01e94d4602f901298a30b94628534f970a4b7c0298d09004a05bc016802305ca34529a6c13f1a220984681534b978a34129a4c0e11a054d1e2928d22a68b149468d534384b63442860c05f21814d0609b8efd9732347a6c5c1b718e134c604e81b7063e1e12672c4b505b60e5418a461797fe4aba0a8c617054a04d40a844c183e22d5225ec4c109792a7628490a0936726cc672831f1df926ce18b831b19e926966988d8a9347268c4d28299136529a6534829915390536049814ca67f02847f8467398aa19cc414c011061d209e4138828a67b0a5414b8a5ea4b71fcc3f4814b0f9147f605f80f4a1870a5c92d505b927a24944b24f578ada47f26c9c2951ead31862128c6099fb33f46c94fe78aba) (ReplayFast.packedGroup 6 0x13fc8fb4bfd875e11b2248c4f32471092e2488fed0495226628b889897e7141c19f82fb07012ebe09b92e8975b01942148f4503c12eae27d85132242413a37ac6f50a4d098628b82608b8f017c2e34b8f87e6307a125c23904952e1673282811ce12de624e84d896cf10ac5ee4b6387e63de22f7c4250742494a17ac18b167501a601882f50bde01a259dc55f0e0e168c36e865b16752d86281818d0db23e5c59dc24709212ad67ee8584944b0a5482b49fd9b4238046ad8dbb1cb2397c1a88bac93df10948c6496d8266053a421c2392491209e03181d31ac91e16289921a8e530e4c22883d5061e4c8c1f542bd81460af2393c38f18c91c7e095803902511c6e02390e68e13070c0e5469589d63ebc141468f807201da339c39f0a39124e0c58493049919b65f184a88c9b0e84293463989fa09fa31ace951cc606d4680462d8c5a380473084531cbd18b63168635036a38142298e928c6b327c2298cfe8c5b41ec748460d8b0208a451245f386020f422b0c28f0251124e7f68492899310a460344bba41e14a225bc01f0036033223bc5ab0b5e0b3a1b0cf210a4a3af219ec4fd09f62c6a137c5490aae09ba19dc30d09750c562e1828d17e50a964d9832519d9098e28583ae84c313ec23b85272022123a12ac42109ee0ccc1b08d9a83df0eec2b18f8d07a20f841768f46839713cc8f541a78a22149a0d2c5090955054e17e91e281e315dc2b0854901e22ad452083f5079e217406190b281e320fc078854902a60a6490e8f8f0e561cbc1f08f97079e030c7ba881c82a703c414c854902a63e3c395872f07c23e5c1e7913923c9054e07882990a92054c1f083d7079e4794061825482a7152407885850e1a2d5c0a941a385da0cc494a4153a0620a64071814d97fa1caa078c57b01e22a3c0a689ad1fee28220a6c5610af603c45478a73029a142c549918514f505362bd8f27051e03c454786790e262a4c27d9239043a12da078c6790e2617542bd85770a9229cc0788a7b09fa0e7c2938513152503c61fa8e6e81d306e419740d780463cbc91640d38a164992057c38902861a7204fc0992025015e4138297053220d2006c28d05a500262308444800705bc62840019a2e00240008087015d00060008d0b00ae346c0068c71013e06dc06992df00060c8468e80092682341c06d8d0302823d9468f40d3801202be06d80ae801b12d400640af80ae346c057800d801a348a057cc71013e00046858d0300ae346c0db92df0f0a0e54264832107b63bf468e4057813e00046858c711a62348c18a80011a1631c404f8d311a4602bc0008d0b02ce017c1c38c71013e06dc96f804700124bdc809903301d2068a000c09f0432348c9a28d211a2e00049b382111a1a086469184e50002085c689809f25be087463880d701a6342431c8057054a098468340d798e206e468480d382de314a000cc711a2a0c6c06982111a1a027c10e800121ba4d6c684400198e2345418d802d01a6086469183950422343402f82171a26027c0008d0701e206e46848d1101ae165423483f481e34b7c638934d2129034e10c8d23072a0844686805f042e344c04f92df18e212bc0d580f11a32436468a802d05b60c6c0698bae81e3348c686805f043a31c427282df01a625b418d8d1518a634240fe81d11269034e257839525be31c40238009037234246298d1506360c4480680db202604fc681409f9a1e027c68b80f1001a348c0a683af02a60d2c1ca8c7104123434069836d06ea346468a84e506360cec858831082a70b7c16d9368829b05340788d1718e2069c68c90d91a2a0c6c68b80f1034e346486c8d1505b600346918395013e31c40238311034a403410681cb1a26341c104809302a5072e0788c71170a06d411981ef1a11069e68b80f1001a348c1ca809f18e20b7c0e580931a0e0984188868f204208cc10481cf1a1a059c94041a5872a06940b381a684c331c419083b308d234720e5c06101e200346918d17072a31c4023820d046608240e7934b1a1a17e40d4c4e502ce2cea0d3c2091a1905361058d0a81e3345c68d838718e24d8402380090416342c1048d0d041e08346918d1326964d44819871b01d3093c128934881a72e1415f8d10813f082c68584af1a2e12d42908d22804b0e1c18b8b6280032de402f93570126093c0238009043a00040dc8d111a124d640b780d3004a01540748d150086027a012c009004a00b468a809fa50e027a069c2a501a503a618d8d1681a700242ec85df0cda189c4fe814d26a63412000d357049e343c96f80092686344c1528d1104c2098c12c8d03269e000406940d7872a347496f832101ae343402f80e91a16362c3c240e99a3a0c8410b90dd1a26098468183d9027e19ca06bd2df01ae0844078405780564b7c02b85d90a3e03a20a9cd0d026a4d42074cc4d0f0a4d9468640d786421e149b2400d834e083c6878d210352344406b8d0725be00240748d1d0b2a0ecc26d845f095e347c68b9347026e00341ed8c5a81d3083c68781a918e2035c68392df01d201642ef862725be0ecc225821b1a2604d40a941a9843203c66c58d0a81af31c406b81b7034d035e7fe8d1d25be08540788d0d0bb2035c0d3c2191a1503c6638805901d30c8468b40d780123fa44f7824f01b2340c12880af8436344a04fcd19071a345a004c0af1a06))) (q (q (ReplayFast.packedGroup 6 0x2fd29b3d30f1f1927569b389cd09ee27529b3c4f90a0a2bca9b2c429084629e29b1c90f084223f258dc42316352b165628425155d4d8617e9268a66f0bec99b535d807600fc097466d8192032c33644ed85fa4d7220cc1c3262a106427649df89fe13f44ef535f8b863d3a15bc2ad056d4d76241830525354d6e17f83aaa6b3108c2148b1ca6974d2c0444a1394260a5450f488f8fba052c447515da2ba080a6b6c30517c530a617f8c291cdd2ad62c287170d021c345ab8295156a35b43315357802e01e29aad27513014d4e38f807925d5466e8cd8b0ca61f0eec987534fa30e25129a6c59f077615629a5c19701054d261f387eea68f154c68b83ce9bbb37741e7410d821a3dd29a2c33117c14d0e21a8f9a975b14145d650b1884642c233ec98d0cfa198a9a0c4fd2545318627e8c6091c323842148acc95db4b6457688eea677087437c52f7843a4bda999caf3085223d281ac23720692bc61d08af0a63b09ec77053018a26193297bc29100190a1614c91df085e039c142872e99d733ac217843515ed4bce1478f8f80e604aa687c2991e6e40fc7c7842b1a1d3fee7fd8073257d00362e1815500194ba6083912aa18713ec8804ce58a26484a54bc15519c929968618a6521860a6454b5069a0d20d0a84fc20302e6427a0e6c17b03994b8e2138fd2a4371b5c35e921aa5bf3cbc1e74d9f9b3e338296cc42308522baa576c42111d523c64788429084e2bb2478c8f1084a23aa96ac03d18914afe7c683cf077e4ab2168c20d05a14ace11c8d20a55b03f40964927924e24fa7fdcf8d079e0f4c1df83bd01fa3fea952c0fd25d544be0e18511039644bc785468b8d160c1a493c18d124d3fee7fd83069ef7107c7bd5299835a4a62950c21d22d14a6626e84d0a4330a3c90c527d8aa61352936d297025149ae2b38fd28dc33f0437052658a0a4a62344c6890a4d49260c090a4a4730a9c0e0821d205d487e28591408c97192c85252198a1601cc10252138baa13ec95685288c97192c36f5061860a41841e8521180fa40ac01c83d0a41f12642ac5209829621828ffc225124d47de1f9846e98cf15fc6338d88a3e349ac06d51a7846e465e06190c6a03f170c146901e998713cc8674ca9996a32a40d98cc2a1db068487651939b66208a8c6c5690df136f60da8dbca30b3dfc1f990cca2f70fdc1a04dd38a123d4a1b1c28f03fd091e36c8f97048e0d8a6e6cdcd1ba540f611b903ca2d30a3c039850b040d458e14785092261371e1ed8dc680ff01fc02a51438aee166a0d3c4f3034d44e60dc8cb69ba337346e84ffb808247fa79ac3bb1e69367611e82391411145628a839b0a4d0d6e1ad85269b1313f47fd4c8f991e465a6a1cd431b1135366a68105020636726a6c00102023532483c90d086a241a6a1cd43021604046945121820603aa885d1e71fba291a873d0e71af602746b950e7811e0244750464b8c96076a870c2170111354e0e88d529dd70c5c7754d3980b6018469c440d881a49f2858c0e7244514c62898530a01f017c02d80611ad53bc679783d09dd70b6c6e14eb187b20f5c7584dcd9b9a0f6c1eb8ee89b9b3bac1ec8ef09b8701341ca900e92cf372c6e185251b9924de49b822512cd42ae2c0870d1f8231c40e884eaa13f00ec0cc509b884a45ea84ac3d701512a0e5398a91061a2a0a7eec43514810d6e1ad834d09d13e767ee857e97833e745e081caa123036c13a508384663a826b4c05f00b635a2617cc2f037d30e60608c39079d373e1ea83d71b9d41ee7d2801f18b941b6039850b23ad41a625b8c1a9ed339bc2a98fd69e7f038c9594b5d8aba2d722a0c55d1ed10a165ab86c1050a150479f5057a34e3ed281ec569218d40ce1d0852ea043156c8554751852a1d4280ec0990b8d1d4615487510cf14046108820b03f93b0e1068ec29feb13cc4114fed89f60bd2191c18b108509be137821706453f1e0458fc69fd32ab421388d69d87084c0fe4ec19d823a6c2928ec29fc308e47eac18b1a453f4611c8d22866f023c19b4fbf89f613cc44a4faf851e16a488392f09a2b34544484f47820247c2070c0bb01c13d161db843507b93cee14c90569e330a647c74f0b89fe458a77ec56d22d10cfe19f93329def13cc90c41db89f2076a6cdc4211b353bd602f930081d704ec0754ebd871a3fd274ac5c326393a4e1c3935e81073f840414e9181164b6272cc3d520d9381608092be9b63047c3474d2d80b634b26c5c28b254134c627a910a9a4713d49084bbf8abe2efa4e4c5a91391348627c92128efb140c3be4d1f89fe48221b2c42506c9347611f919299d72bd42198b0099c7156c2af8a4c99c303340208c1e815304e405449b383a64bca2e8c049027e17e215dc03d05c60dcc18342af855e0aec2d843238a921742152c2a513660c8418e831919c50a961528ce1064e0c8c6754ce19dea0ca467042a5854a3bda68dd0911da134661f985bf08d9345e06580c921a134568a1885698c70eac6314d1388664a92688c331077649b2687d2d501c62f72686c4332675193627e864c9a1706b40bf4d0984ee0c52339c4fd0ce5341e2b682950cc6420c2de4d0587e60f3a681c3f301b602c405e83ce99cb170c1468fd50629101621180e7080931c66d8858098cb030c90f4c5b89063f5a629cc1f21b22f82152c2a51e15314626b9008980f) (ReplayFast.packedGroup 6 0x201e403880ea443222c199887484a3094466f4f4d9e9a1fea659c8bb196606cc66042f184520bc2782c4ff1e09486e90d90a4939700ec9bd497192e24882178c223139500561788014980b301441f50f38186239a370cbc30dc245aa602c3e51075239e60288e6916b4e9c7b884251169201e91488069e9b1fcc1f287ee92e3107c21289709e0b088c638442d885a3d32767c4ff09fa24a237dc4ff0df53a9e7538ddfa7ca377a6c6c4f321e5351e782870098373b549bc8ece90df306c92c93308003351c6c6800090b721bc42d4fad9f5a475a9fdc53722a94cf6293920587324812534d33d14d14fe61f489daa7ef1f842138892899f08442674eed8a262272774c15708e537066e08321190d33767768cdd063e3ba29fac42327e7109c58c5209a41221228aac55d22a94fc61f1882e911f0e7c56c4855911e21529f7c447082d240e48b849112053a162cf85a7011246b474253ed89ba10da8a1d14314d902060aa8675033a0034301821b0101067609881330b66067433853eb875e11ca6a4c3211a9133ce1ff8cf2a7d30c9c63a53e783421f729f2c325063e3a929a4d3490ff54f8e1d1839f12e54f863fd83e90fe525be10a84d4914f25a44b7827f114d216e42d83a110c14f7e214917084a332341288cb8a693443c3fc486f87460e7c4375143874229ca736ce6d195d44e644084351115423e9a487fa9d1317048a14cb199660c646584b0595f610d45824e6d9cea0c7c73c4e5b8416085c1694e2b9c56423c65581b71c7538ae73691391c55393e6558e5b063e395265ace4f196a0c746594e4f86420ca47444cb79c9e32da745ccb71d160c7c7464e8587060d12727ce8506363a2a013c029004e00026efccbf062e3302041c083059d2e9e1f0832706422e9c0dc8e4e9a37235435283170d991bd628986f49997346c6658ddf19a14f761d582a4a6b3335c76f831f1da93b161cf83a314f5332e7628317199547b60d6927299370b4416b4c95993e325464d51138b3e3fba778c3050196303256dc2ff23d923de588842311ed239e7788b9091c74d6447f48e191c22b6c21488e32226239a9edc425084210a44864adb95aa2b348898ada9de30bfc2838d7723ae00ec778932b00e94f061f3887aa7374f04214939a916f4f6c2148421116d4f6e45a842313b14f669ec8429084223629eccaab0846235a557caaf08522372902c6d91f82413c902923aa7af0eec9eac95105c6106a9e9c423084223ea8bfc56722fd4b268b4902f2126034c0b892c924aa0cd27d8c1b91f614f4627e8a7e9e8f3cac7a38f74a6cb4d94465842111992a26467842315114f164c68a5ca3b34f1495551b1a3b246c29e7c4f509ee29f29e6c42112254f2e14c8f16a73f1604832939ea7934ef445853c797220bfc99593c583223bc299bc4791b664cdc8524bbb884a3f4a00acc0f002a2eea9e1c57d09b54f06461842111894ee626d90a6a37f144c6c445cd88f2123c8df85cca73313cc36a50a18a0e428425652798532443a4a8c3bb24f119764a8865d23eb4e64433495192a2197441683e7105543d640a83e7103129ae43583e710b5298e3ea83e70fa525468fa90f5106919769dc865d14d6298c4a885850e2e1a048f9c2290cc519769dc88570ff215a42bf870b0cba1c347cb91f310454efe4bc92a3130547ce14b91f2a77b062c8b24ce58a1633929ddc3a31a3d4ee602b910ea76f128484951f38ad245942e981b323e5270e11189c2a76b45a41049218a7670bfc84953b187ea3e329d7c4551cd14eb606580c917c54eae0db8e9aa753424c94380d2a74f109c8674925924a416c0c48992a74b13cc2898491221e473c31fc63f0a4d4e8e2148065073e0da29d0c3a3034d0d3e5e1834f034d4de618d8cd6a66f0604176847aa45b10947ed48f9a6f223e28a5c7db2296214a7c2c55f26693d162b68f449367022c4d94f7b87ca3dea0b5c4f302d53b262e18f849a7313ec76443c3803e0f0a242c485266d099602e8d3881c309940704bc7877a48b25d9c131178e04cc0ce8bb2a26b157c89a539f8aba1c027d8c0471f611c6e04a871aa24713cc891443f827a10fa8d5c55b2355209e10e882682a302640a84bdb8a022f6a16ac13f05a9304e27d8c12a47b13ec2798a9488f7486491e929485df0bbc23d848ea73b08dc690539b884628d29ccc3e710fd4e5e00d80710082475a8ccc87308521f7a8c4d199231146968d28900a61f0d0c98744cf842a133a9cac67919ca1c4a9c9c3c90ab14e460378044951723442118a8aa71f0894331538d852a443a9c5d1a51226108448051a5884610a458f4917a34a245c2148b26a713055494e80b325d5283e14c8a0ea70f09ec54b465f8cbe30b29c2c425177d4e0e44684270fb54e0614c8c2ca5234a444a3537f928210844a2537d8b5616b40ff537b83e201e29b1c0dd16b20efc1e74405876e10d42024b1ba6c610a458d4c298a0e30a29bcc41f11f522b6456842912e94dde53e842911a133860598ce0a6eb1f6c2148870a6e720c414b8852a3db154c8f68be2a6e30f4c7b192bea1374dc4213842914f522a684d8973084e22a24d7d373135e13d44d8537389f2140c54a5371919610944674917a34a245a4bbc979085222c2457c8af085225da8aed15d03fd4dbe13d81c4a6db05dc268536b88522bca9b4d1cf1a22)) (q (ReplayFast.packedGroup 6 0x4934385434fa672265a197c29923bd0b5627993d0859b13cc27e8900839709ec83e40e989fa40ca042ccc3104501f603e80851e4e02141f082cd00fa156c2b485810e1a03a453b81cb07d223c436a41cb8ad216043868f970ab623ec7f580c31f1a2442074c5690b021c347cb808507c20b3403e84fd01d23f6a0a3c57d069d03a68be93da810b072c284865d051615f489d8305265a0844176807d0756051c2c287130d3203a40428a7b14da0cbc2798a7e810b03a42c287130d32072c284865d051615f489d8305265a0844176807d07560b340a382d5010a1174197c3a3065e3c4c0dc81b71c51021604284f315e502162c2870d1f2e459438986990afa142489d82ed07560e8c1978085037206d473c82bf1cd50b5607485850e163cdc3868fc10396142432e828b0afa44ec182932d038201f459384f326d24fd2074c5850e1a1aa40e585090cba0a2c0a3807d01d2426c1cb84fd2802161438985d50e1a1aa42be839d21d60b521cbc57d14e60e7c1cb40e989fa0b3403e80e908bb23c48ac40e98afa072c16685092276161438684fd0e261a647cb82ed028e15a48b2839f01d21be2166c1470cba072c145807d22f20b345018a0914023cc41f4839d0e1a1aa4284857d072f13f41cb8f12859b01f48f282cc872f087416a42cd8396142432e828b0afa44ec182932d04220bb403e83ab059a15a42c087150da61c4c34c9179028e0e5c3bc8a2723de3e2425c845d065e04dc1c9804f1fea3c4c38d81b91c510e5e0e5807d059a15a48bc81470cba13f4a00857d0a12160438686a905160e741a7d33b05ab081c0ff806304220da49058e3c859b15a42c0807d22f2051c0e5865d051628dc38686a90a1215f416a88af1e26087410381ff00c608441b48e3d05da2a720a3c1cb069e11dc0e7807d0cba0a8c16683e927c6161426287130e2a252c3b288a30ec6175436984fd24de27bc326852f028e05241cb8fb4859b22a44b484fd059913161a7807d11524b1c8ac447780fa22ac4a789730ad216043868f8513150d3e03e88a90396073c32e82a3251e251c3af8761127e228449c89410b0a15a438a86d324de051c0a485850e2a1b4c1ce84fd1e26415c63341cb80fa11dc1a7821d0ab6072c1f488f1098a29b48a19252898b0fa447893f91fb5072e03e83ab039611dc1a7807b043a131445a89ad14f6233c5398187073e01946ab48b58ad216043868f97235247ec45a44c5a34a0b5450488af231911de03e84770396131451e48a78ad23fcc8d4434f839601f48d1834f098a229c45ac8b507d223c47ed89a6916b22e44d689db08523f6a453c57d0446061c13d8e32898b16143868f97098a22d445390ce916b22e44d689db085245621a7c55b22f20d3c8d288af182e088c4ca83e9133922be1cf91ef1459229e84d8569116913160c391a921362efa23bc07d23f6168427e84ff1352275c4e6856921f10d3e4d09179219d0b5627e8a36859b433c7ed894f07d225220e5c07d1d9e22a42be81cb27c23f6c4a441cb9d9e22a4867407d8afa09ec32e85c300fa0a2c0e28fee80fb01f41f081cb05634c3c7c641cba34629c453a407d8cba01f4145850920aa4f94942854d034a2edc2738959040d01f603e91a3043a433c248919880fb468c2be827b0cba072c03e8e4b21463a8c66b847703720b5203ed1a30b0a1c348328a3d0afa09ec0e58483038a2d5c7cb855b219e0d3c1dd930f1aee30344a8830500fa41f42628177269a02fc011407da61e303424e89770b0a1c4c2ea91a30afa1c3432e827b0396229c28a83bb09061c2c79b8fc120c212ac06f807d27ae4da416693cd05610b3616682d585224d22158c3bb095e071415182b1208647f487384bd1cda259c76090c105360b521a7c8b727b249d49df81c322cd072e2c287130baa1c347e0857d09b6392c7518cd70372433c4bb88af069e072c4b44a3d904628f410e8490947b3b942c2870d0d52468c2be827b2746392c51e8ea319ae0bb40dc8a86a747468c77285850e1a1aa49d184830afa09ec1dd940507a24c3e25b930ea80b0bb49eb8a8720fa4f3626291fd26994e8e9cd90ce9dcb15f413d84db104614847725167a6ca376c9ec4a879282247c49f93a3114129de27984fd15e60fa45934a75a2fe3f6c53a83e714d929d67ed8a7694e3156c53a91671fb61b543978a8714e249145374a87873e2a1a8b3c4290842459a543c55b0a263ee253ad3cd1fb629d41f38a86a79b10a49e64a879fb62a1a9facb1914f64f4c7ed51a5946e0fa4513517f91ee0f9c576516791de0f9c4824a33889a149a488d3f50da9072e28881cb22fe14a451989d714ee07442c1432b88520cac99988f3869e23ca195cc67073e144c195891d061a242a471c57f20ca3dc45768911234a238c8b388f69223156c214934118ce24442888912a7f313f427f93f91399500e8fe93eea80323c48675049873e41229ffc8b513b54ff65db8d8a91334ff499c889925514ff6405816b101946f63fc87e30fee1c243f34ad595ae46f456a48a588522292254c4db09514f962e192faa39713cc8e553a78a02140c4d4537b8a02140c49452938cf21c2c2b1929322be3f4a949cb1b155e343c9bb51718ac619e47e9870d1fd245c428089289fd324c42828974926f4a4c71f48db91b63fa2178c2f1126d4de62ac817f1e5d) (ReplayFast.packedGroup 6 0x1c5c340870d16ae3e5c7fa84f315ba24047a386f88657158c2c2870d1f821c4c2ea869909fa433c214832b06b218f42938513123912a689e919a894f1c5c340870d16ae3e5c5588f4714750b26558934316390ae657982b7965a2c7c7ca8b16855b22ec6598ca684bf49b41e8407b8aa64eb41e84017802e0f8403d876310b9054e279920680f715f438d807a8107095c1e6407b802e492c535850504fe298a022c3bb28064d3200bc045046215f403d825f008a01f41d5828d01060d1400b8f6300f20064336401782a60ab407e801d002e007c1fa9268855b082414692eb025a0ae40cb80cb0192082c5f18d99055a478a0a9c28d058a4174975408381060eec0a942ad855a129a136d357055d097e03d83af0dd2112403e807b008a15f41d785c302aa11cc146821d0b3e0f0c1dd8ef125f631245f1929d079612a43098235253a030c2c2870d1f2e09242488822847f0554146935280f7011403e8899090601ec0d28bb70a120a2c1028483034a15ec88382fd048208449a69285032e09b203dc045234608742be825f00fa22642418045041208fc03d83af2346433c0e284ed028e332c576407b8b8601ec15982c5075e3a1423884ed028e112212fc903219d020e223834317c1011603e825f090615ec022828d010614240ff8207034a01b417e821104824d342f5871f07560adc16481c524e50b2616482b50112374a15bc57b269a12bc3bc82b724e51de6301869109ce19d434f88d500c206741c290b8856f15ec15b9393262e3edc2b0471f842600320e6c21112dd020e022807d04be020c2be828d0906095c89d85a7039a08fc336c3f526e2032c34d4257860a0bf42bd848304824d342f5928d114d020e146857b0906407c0aa800d04ae096c109866d0b4e4de430992970e3d011612f8483008a14241458207176e0692022c0450afa468c3bc90cf0b0a245c48188a90e26144c2b182230baa36249ff404580fa097c241857d010644ec2d381cd047e01120a3d30f181901168d180448107097c0a385c3205622ac2d48082915701f424188a7839a0ab611f84ec828f097c8d1807d0906051c2d381cd055a08fc022c04501864c3c867939b18fa4f62022c07b07a2011479742ad80fa120c11f85a709d9051e24184ab05fa0c1433682ad0582051a336c5c30b624f94942928c828f170c16985a9028d08fe11f8d0a839b15ec108821524fa073212fc8990afa01f412f83ab094f136c29083f51e4a1bb4587425f851a170c80f800d04ae097c12d821309b6129c45384a90aa619b41e848a78b4e0c1424d9378913315f444c871b8a121c6a44cc5630afe1c347e088992379129e253854d0b611de64ea94008ecb4a14044476189b64c1a38dd3fd22750abe0aa9389254909b615782bf04d90f7e0c3912c828f0adc120857b253600740d6909081e30f7c4a0407d8cba051c2be80f1098a0b543b280f10afa01f432e828d05aa051c26285090ec222d49eb871b0cf2038c3868f9716ae3dd45e680c303823e340ff83e1043a3c4c7629142898b14249b79054828f03c416a84c5028e1d968d88f27219d051e07884c5028e0eec16a857d1e4e478c2c290cf27ae1c340718b570eca296c2128a5e8ecb1d942128a7f262a26a23b2ca93262a26b23b0ca030ac62eec504475f884a305a38dca5b14be296421291aa8d53109488041479406263c5049265140903c60a384c501e215a42ad85810e1a25c496386d481e31aa403e83c30cba13143b081a5220e0bf40119307028e03c237cc4f30df103c61dd8569051e444c2c0870d0a1215f42ad84db258e1b5407883e1115e4a3a078c28f01e210944bc927912a51aa626281470d5215a48d189711fa51aa62628147234615a42c08fd30e1a3e5c3548c0d01863fac94846a98ad2160438985d50e1a2d5c9eb80e32062256c4a9930112ad11768839360865f24f448f938f1275072e9448822828f15a403e845d0cba0a34262877903960cbc28485810e1a1aa453b871b07ca0fa40a38ae88e3715a42c0870b1e6e1c6c5569381164d1c6e2c087130baa41942ad8fd3268246748df8b00865f468c2b4855b0b021c348328f97235248a43b241cb8ef2131403e865d051a11742b4857f0e1a1c4c38586a90baa3cdc45385090396051c197875f1fa649e48ce432f8ad21684279871b065e2c7a0e5c07d08ba13143bc88a70ad222ac284865d051a15f40ff8211039522d60d293ad2555229e2b4857f20ca229c2ad91a30eca2eec4ec841f1fa51de622e85690ef20f84457d1a71f191de603e8ef107862f8c1dd859f098a1974146845d0ad215f42bf870d0e261c2c35485d50ef214246e981a5260e0bf426d802301e2051c4578d0f0ebd22be2b485a11a1e1c6a0a3c4fd074210940a340f18ad203c40be81ff115708744558aad24f22c9a455c4fd1e2631c41cf851316191de62b4857f0e2617544538779137e26dc98089ba8ef315a42bf8d0f0e151d964f592a313b51d8e1d78ec88ec314245f1806d1b151d7e5598aad0a26447c552471b9fa64ca437cc4fd156519364f0934113e111762b4807d0cba208c279845d0b021c4c2ea864d146e144c88f8a268c9b15a403e865d08ba208c2c087130baa13cc45790f6898b01f432e857d097309ec23bc31505220ebc92386e888bb208c279828d0b86055494443978522))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d5c464890911ba3cac9a18f9b01c62d9c48741ef8e1a1c5c7cb8b570d023d1a0e5c4b901e201f46a791010cf21c5c340870d16ae3e5c38585630396108c42588171e8e2acc0f78aaa8397240446181cb11ad145607392dc897318f428084b90a2a3fdc63f8429030a18fc2f58fcd0eb6158c7c382950ea2242c85d85d3026e10ec80e463fa7b207bc46f463d90461404880939b03df4c3c0f745eb88520bb41798aed183e30341f080c3257623b228ac501220112e607884b90a024c3445f84291fa6159c50d44b981e2229428084b9219e0bb41f0893d21b6408225cc55b273e14dc7cf435b8e1a1c4c7e085d506b5129e1e78ddd25c20f3223bd3db11f110e617f869a8833107c9e943c389f210621cdc4f921550d6627e91d4869f15b4686433b89e64a22197c28f1ff50cae2798514864713ec19143158ada344a15bcd9f1f190ac67a981f720bd072e23c81cb1b65095e1118bac83970bb489a40f1839603c40e782a300fa19e438686d904ae353c18a82b70d520ac215bc6790e1a3e5c36c90650ab60adc19593131eea4d044c580c303de25fa195c957223a2b1a18acd4f0cf21c2c79b87130baa158c18a86a91656144c8e78a331fa50c5633c87130baa2c8c5a791bf1611095e12b86790e1a2d5c7cb86d9039603c4145807d0afa170c0aa8d4f065e0c541a7818b06760caa1a7d28912b50cee36c90a5092e0bcc554432f82aa170c1458f7501864a7409480e3255e0a4400681f727da3d4a18ad28915910ade556931312e5095e33c870d0db2072c07881cf054601f46a782b7062a095c158c2b106574c4c0c590a515650c5658d9100856f0eec987886f028d0ac633c870b1e6e1c4c2ea856312f21dac3b48c2d240e48ac289863e84af19e438985d50e1a3f042b1930d220225dc23c82491b6508d62b18d4f1fa5072e11a807d0cf21c3438986d91f8217540e5882314aa413c852803704ae28dc9158513085e447c344923a84af19e438686d9209e3f0423c87130baa09220e5c0f1046a095c0aa85c3051613ec0e542578cf21c4c2ea870d0db201f42ad882314aa11e482782ed04ae230c1fd81471469095e7e082498a260d6a11ac0f100fa19e438985d5147208d41248a4f2602208a124c07d14720a2c2e18155104613dc944423580fa28e431c88c8834b4fec7e940f1834a01f40788ff722be08d44949313136d08d67fb87e31fee19e438686d92626062c24b82f3136903c60d2807d01e2205c3f287fd0cf21c3436c8563031230fc91890e908ea15f451884dd0af6088c954906f14890696078807d0ac619e43868f97049206948af881f1fa608d415b9275158908d633c870d1f2e01f42be87f5049e137411a41a5834a09264e889dd0cf21c4c2ea91bf13f508d60aa828d01fe0a8c0c391c1049a380405280c302522f146568ab91b75069633c870d1f2e158c8af8fd3115a45dc93a8aae81e3092403e855b04ae08d40d286790e1a03c44978929245a248211ac07d0492095c1588ff7102e158c12b86790e1a3e5c11a8ff717762072158c07d0492095c33c870d1f2e08d4158930d132d0ac603e824904ae19e43868f97046a158c5dd8c8f18fe267212bc2b70cf21c347cb82570562277212bc6790e1a3e5c2b182570a0a2eec6478a4f22ca2a3a12bc9f5084a0caa124c25700fa15f413d84770491095e2be84b904ae01f42be9293031209ec9738e4a84af15f412b924b04f60c54148872b08560ebc37442578cf21c347cb807d101208d412b432ba2be4402078cff701e2251a15bc98712ea10948b842b1947246a453e4249834a19e438682490fc62d844a093df1141095e9869101116610a44cb4249a6ea440211ac503274e14049de8996834b4dec7f44083851a4bea03ec57d00fa005c0b480830906069488382fd048215ec241827d038a47b427641af851e444a041c169002e08cc03e857d04fa08d41f080830a9e155c0d7423582d201f42be801704fa468c24185850e1a41947cb832f219e095c25585a705620adc0d78557046a0f44061824926724dfa15bc55b10460adc55a8ab308422b02158c7170d021c347cb90650afa09f42ad864d035e155c11a83d10186092419582b0835f15ec24181af24e5095e0b4807d002e08cc12b432f802e05a42c287170d021c347cb807d0af6120c2cf83bb269a347411a84ed07a2030c1248823065e0ac499c832b8e261754164d1bf13290ae62cf83bb183e347427642b795ba4a8c570416986560cec2be8169116a0c1417e82b707c24ee493442b78ac616043858f370e2617540b4828f0a12005c15b91cf0922144c10e81ff03822f045828d8915aa0b2458a42b78b021c2c35a87130baa41942ad82b909fa0adc7e9433b8afa05a419588b5060a0f0c5f18760856f2c1c15b8d89268210e2195c563002e15f42c0870d1f82136c119827d1c963a8c66b81b923790ac6411834f065d05a60b4832b0ac60f8419d8fd3056245fa19dc5630b021c4c2ea870d1f82156c19d93351fa646fc479433ba2024ccc21483e712150cae27e84f3162e0f9c5794169865601f42b180170b0a1c347e0870b1e6e1c4c2ea86e5049e0d6486788e302d2238419d86cb1a2240e219dc4a711fd05a656e87ab165a2c5c99991b9061a3eac8438517074e0e6c835833b18e238640b48229170d0d6619580170b0a) (ReplayFast.packedGroup 6 0xca418e8ca68007055c79983bb01fe000c1e983f30b2a0ecc2208ccb19d633546be8edd16fa3b32001c003078a05fc197823282ff000c1de855704023cbc18382a9035605fa154c171205e0652100c003078a010c18082ed07760cbc0a2820105520f1c488860a878f457c1e3870392ca088c4e343c78aba0f1c24b86db0e06088c4b0934112b91c0e4e092a31389182e6508e35064238ea154c70321a60aa4734860a8e07457c33d86d9126a157424b871f0daa108449c8703125124e60c68fff128124d6455867310e108068af893513a22b4c5778b03145e434c210855f040124d62ae872b092e1b7c36d8681126a2b349a08ad0926b39a48ff82aa80070efc1dd854909ae3dfc00183c502be0b1c2d792ac800715242a984d709a20efc2ab854f0b2e0f4c2d5800320e124c6340865b0cd63d1a0c8c191031e008a495c2790af209f2013c02700a9249e2198d06924b22f475740598126016248bc04d00c20e348094911878e416c5108187138d240e26b93068e571cac49348fb999e33541ff8c9087cb0f948a748f989f6351a23dc4f50aba15048ab870705da0604373847a8c9b193484348f3845219f2478c5c30c9d1a2627985270d1213a2471c80f0386211a0fdc03b1e96498c0fd846291c33f5c03e48d798b601f2469c385069a1c92414cfb30d1a0f6c1c9882921ad233e45e8eba8fff088c11487fe917b3ac46e483d51b8922ee45e88bb119e06cc65983d9190d233e65383d9190922ee45d81b9036e36d245ec8bd07b236dc6de8c88919b373c6e648c9a44a21e2461ccd9063a336a245c48b125608944af448b8452270a0bfc48b02fe08548a648c1a7ce1f3245fc15d025d22f66598e3489a7032c269416982d212b617f84ac91732e440b448b7a632203a336c5490cd922d673a83931cf9229e02588a69167110c2908b0f19d63b8a457c56722a122b626b8598915708a4112893091531f8c11287e8914f059c2e348a59a9a37846a68d3b1b2112e621784b880e314240c880711b15121e2848487031e12aa450c553220e3cba44fd0c9236e0f9429186d09133167c90f475b8af21d6a0c9c3bb03250f0e2c2870d1f822d5c888851308560f0a437c2ff2141064e2cf91750325201e27f8f7724191de6219876b88b230f484347699ada01ea3b0c49900f50b4e16986908eb716fc800472b831606244ca41a39756068c891471b9046062c38d471fa69e461c0c4899a8e37208c0c689348c7f1fcc3f5863f0ff11c0e0c5899688ef11dc3f1818b0ff91b2e25b8bc685d70bac1a346a98b5616bc16b468987320cc42fb466d8aa6155c9394661a48249a418080cb07a519368138d388c7f0e8c6094419a7b6106231cc3bb27dd134e180939089531f2421187f088ef063490b4245831a12a49138244883311dc20c93f2848b157412244a98a063daa1e3c48d12490e6e2898822872f13ec289933c86fb07bc32e406f80de443212fc3cb025d0916380905122a908be2898c2d0dea481439741ef820e15f424681ef045e142c1cb86790e1a09141be82ed0db2413c08381ef045e142c039828d0ac6097c09680e30cc20b0c8b481811bed097e061825e86fb041c0f7822f0766424a122c1ef020e08bc33c870d0db2310c061824505da413c12fcf971046134c0c58f7512b5091608381ef045e15f48498c43252a454c1e391e2845f041c12f8155045e0bb433c870d0db2413c3858f3706f908be083825f02aa15f433c870b1e6e1c34151839b07a24ec41da85630db21574117837d08f242943818245221648aa1cdc25f020e030c0aa86790e163cdc38682a3045f12348d084a906fa0e6c11792792256263a2bfc37506ee27249af4397a7da4d7a12fc57d04be4e1c08342d3a13a180a12fc107051a19e4386870b0db23cdc169837d209e0bb412f437d90462d844fc89bf13d23cec4d842d38cf21c341cb8563018612a41be848d2342041c0f7828d0a260b4a1cbc57d020e0a341cb8129252e4ad21cbc563095215fc38680c3072e0df2254c57d180a12a440392b323c90df64118b61216626fa169c70d0db2413c17687130baa3f0491d85270a520cc41cc821d06fa16ac16945eb8a8a16c20f7c0f103024c84078818109f6158c0f7426d8042445a11fcf7518ca4aba0d2c23f04da03f2083c65d0cf2041c2f5828b0e2633940d241078cf21c347cb848d104618e4083863f277a13ec8808427131518fe549923d0c7b109c8804107904618e42f5828b034a142c33c870d1f2e170c27d9101084618f47f581070cc23d0231ed2fb151918e646988230cf21c347cb93c88bd717ac151848d234219e43858f370e1a158c8808423073618e423c8db305da08bc9c09135131d08be33c870d0db2429423c87130baa3f044c88513240e447477b8185045e149a31cc9bf13e2343c4d8439b8cf21c3436c8ff7104611e485285630a260e6a2f5c6790e1a1b64246889f214a208c7fb88bc8ba72a24213841f119912e62198904846b15a481a81ca834b06940e581812641069627d81a5140615a40e5818103df3d2423c8822834b14040e58181034a10a40e581810a0219e438686d9092e0bcc63f88c08397072c03e84b9046a03c456c8a3911fa19e40f78aae846b01f411a44b9839601f42e98c09085212e433c45d381e201f40e5863911c912e63858f370e1a)) (q (ReplayFast.packedGroup 6 0x3aba0d4c1812541067623c85a11a6214ec34a4197830e087c2d086f70dfe19147cb868103c2470412689ff04762b2a0b3c5770b2d03ee31a820f1c7903966d08c83036a3692056c43701a60d2c28481cf015a084407281e3094207a4109821507060e643668c350d4a4b74301866f0b960e540188c11066d039605685a90aa215342a2854f0a1212ac17d80e5040e31740cb40e58b3e17b41bb81e5011223543018525209502b62a691090b52167c0698509015a0814627862b0bda065a056c5a90a9a1514069850901ca080c10785cb0d9a082c96e80ad041a1a7c26a84e1096a0a0480b40e58942167c069834b039e03ec0b390071eb6022435292dd015a139c499821b042e0b7439380e50d3e06a4351416781a641d40e7819d08d630d496e80ad0c0623543668fc90d3e172c1c3816704361384140813b1eb90676069829281f7067406981cf06920884149846b186a4b7405684e111aa03ec366869f05020e1c5e8446b8432172a149d0750525088625090751fb21d3c10d80e5042e08846118c2717be2ecc6108bf7096a026c7754221844203920cec19d0ce90d2683a900701124b7405686030cea139c10d81310132172c10b84e50722229c34f40af815e2afa069c34901a608248b440d381a622aa1a4c0d318860a3c7c780b300e6227c90c42e9874638ba069c0d30692008400f801b05f64ea494a846905d20f321a4c0d300e60a3c28493b308d63f9493f40d381a6230c24288bb115a0d22461c3b3276e4ed245dc191276922b62239254915701cc1478c431f1e02cc44fc19117e603f2069c3b301a5201e13e866c8f4f1e9c0618f750ca63e5c81f867b24722dca3d3c073051e310c09681451e7d1e960a2823e8e07061c603465f8abe1b5231dc56d0a2646d2317c4f324a1182e0498b648bc320c48e68894895712ac2d385588a73337429c88c28b8f3a3475a81b719e916ee45d8e2a8b6b23346e845b38866227a2abc433228e3bf200cc01916fd14e619483211dcd14ae65a8e8a81b3032c797404b838a036400d801f0042012c10d821509c202240568fa50d9a4a1c2d9820f0d4a346c3018319263e248c3378ffd224219d2025c52b01b2006c2a68545003e00840258539032d012e295869f0b96012c06c86030aae022427382a104260ad41c880ad260a19d481b816709ca3ea40ce81cf0b8d155e2a685450036007c0108539a50e1b3426a86a5063210dc31789228a57036400d859f003e0084108820b042e02b430184e10112086481d92871f4a0d142e586cd1a361a942d9834b009a0e5498f813b216a19ba06cc5a90b3e169416c801f0042036410881b10432082c10b80ad095e172c30190e109c21b3402f8525207629947d288d51b86396c2d98f5b0b69036600f869f0a56086c10a84e1015a3e942d9828101b2178452c452b8a9a15142e584d5161d13462ad84d08a1f13fc90644d18b4645b47e944cd9fae060489644cb8aee22b21b1c48309ae15dc268835f8432132a154d2b71449005e00b8a2884af060407841bb844606840dd91a883a30a6434a4017802e273c2958afc802f0aa412b801715f6145c0e88acf06be2be41b19163209614845538d09188a0a64537436383a22b3c15485c106be2be412b81af15ea005c57d851715ee33ac221836315d214e457e43638b8237642908c6c8553005c57d8aff06c625aa12bc8ed002e2bec28b8f5706be2be42af896b0552273c7828187100e095c57f842708462ba457b8af505fe2e3a154c01715f625ac0e88acf0552170457f836382d62bf2154c1d1159e0a2c1af8af90a1223b400b8afb0a2e4bec57a82a91fb22a9c2908fa285530d7c57c850903a23dcc56741d1954e005c7ab835f15f208e414a82a9224a16ec0c0872f0e6e2d5c340893124be198c47681c1043a07444e7850906c50d7e1af8aa6802f2a9c514801715f20d7e4b5818b0472348c57e4313831623ca00bc01709e62bf200bc4cd09ae2bfc86280170a1e0d7c266896b09ae2bfc5149129098615ec1278483095e1e9c3d285290a4e0874114822b1e7a425c0a183890bf2404c2f3900d053a0c4c4c68181196514ae553896b078f088c1e344cd890613344e78509214e12941af843709d913364b5835f1452005c2878223030e4aa457f8c51159e19f4553435f802e143c3d387a514de13344e784ff12d6088c514855f030e46a432c86530cb618c42ea8f3703c215bc2dd85b90b4614ac0a1838906be11340488bc8899b29bc26684d715fe46cc3868f970aae06048b28a288aaf133426b88d715fd13365378483002e4c1c0c08a291ece2bfc2bb821920e5094e1148b6c802f25ac2ab8acf15fa28a412982230456273c2668a6f002e485457c401794de132c57f8a29238e316c00b44cd959e13cc514855f095e1e9c3d28513099a2be4628850915fe19e471390970e1a1c4c0a185d50a4e0e24809900d06261b5462c844d20aa2bda266c18b223a1b7c32d898d154d094e2ab8acf15fa13cc51482530a26054c2948aff0dee314436c911d15f1094e57e84f31452094c28981530a522bfc37b85770db2447457c84830999094e5378a29033e08dc57e825305322a9a129c56f0cbe094a2abcafd0a2608a427985290dfe1a043318aa6878f061c0ed863b24e90aa62898afc84030c7c01341ab91561c0a0bfce4f1ca6) (ReplayFast.packedGroup 6 0x9c01c8e72810f009c2728e728013022c0048d5d010e0dbc5c540879cf239d40138e73195e4a9c2ee8097008e022c0438dbf178a379c02e80f7027a17c473e40f7870e404a043c38701160e540138e73195e4a9c2ec8fb30bba025c02390d71cfa11842228de700ba04e48094009804e406401880271b4600246f38105195e39cc01a80d506960e4a004c05b011600c46d18bc51b7e02840048e7d028239d445a83db010e315204cd0d707b6183c34b8b76804f022c0188da30132357473a90d91cf20804048810b020a380c6f38caf1cda009c2ec8bc51b7e20a40048e7c813300f41b980771ec6022c5fd82bb1ba6026473c8467075902661b9803d00ee00c46d18caf005203fc73a831f012e01542ed8fcb087d022e07b8e7d0132379c0458d5d1cf60cc465783eb0412025473c8e6706de272c73a8321057a03fc1d881e8857b0f5498d81cb1ce60fbc72c40f78062022c6ae9195081a00c41e74099857a39f404c80ff01ed026604c8e791cf6022c6ae82bd1cfa10442f68e730062368c16c8dbf0142317c2fe868d258639d216cc2bd090a39f215ec331013239e4104ccaf012e0faa04cc09900623e3204cc08b1aba026473e836f1cf64af42f68341022e39cc73a82d91c060c64394409988223f12045c0311b4600bc0458e03011a042c1bf8e7d0132379c2428dbf0d6e112c22240998116380c0188da30216080404c8601041102663128098811739ec0188da3195e022c73a83211d220fc46f38105057a0c3c10083491ce50fc6198844f1cfa10447ad8331089e39f42088caf1cf639d4190808b0062368c73c820101fe043c5ad84411b7e112c1f88e7d01ef104419a80f687e30f641c388290d5e1ae41d48c0907e10dfe0188da31cf6023409b810b08a208040a790d50c4a39cc806837e889f32bc04583eb9cf639dc0188da3195e00a42558e79065201542ef86bb089e39d41ea83ea895732bc86c8e7b0062368c0148e73064e01542ec868d06ff396473a42018062368c1bf8caf1cf202440188da3005e018c73a85ff040110fe06383958062368c1bfc0a101460dfa187c0311b46041405185d90bb605b4816830f01d90e4e0188da31bce0414657808b1ce62df415e8e7906bb2e2c73d430f8062368c082813b0c0d08260188da30202028c62f830e813f2f3c6ae40998062368c30a86490132399c104820d1709026609880991d0239d4098805d009a0e5404f4099841e086c73380991ce10d261fb8f58813302643d8430fa1aa39ca0f4c0311b46028c1c983d5087e0fdc7ac8e731cb2480c62f411987b60d2205bd2a72102234a018c0311ce902a60169022806307a473981191cf600c4343844b06320f3405b830f1b7e0f6496d86b90d1a3ecc41492c1015239f42558e76861f07a408c83cd016e036a0f4ce75023239ec657832103d239e465780312636357473a8e910bbe1aec08c8e7b0d0e112c96d862a83d339d408c87271cf504666578e7503d239e41c381190c0507a6301868708d2380c22f8e7d026e32bc04988b51cea013418d802d00aa17743a39012823300c4343844b06ba4a9c8408724807318942ee92a7195d00c601c8e730062357408f8e030232379c098868701fe112c657802d0126053c31280598bba406402a40398062357408f8e030232379c0988125007203fc3438059195e39d42258bfb0126053c31286270bba07a4712865121120c847338e7b16be437a0f4cb5506ee2fec26081e903f6399c73288b51de9016665780311aba047c70181191bce04c4343844b01fe39e404d814f0c521acc31285dd024a2fec18780590ca2389455d91310c46272c5c18e7e8c470d2c1b9864b07510c3e73c83290d1d00c61878e03195e00c473986870c461a3e1e58e7a8c47022c07f844b1cea0c8474885db0bbe40b4313814f026a181e7388213041a39944d98e66861f00c473980ff0d0e04546f3862b02720c3c23284691cfa39ec84a86071fc64bb41fb83ff1eb239da187ccaf0116011c02d8e79061e074c1c38e74861f32bc2ec8e6d1d21074e09c869c806300c4043c08b195d00c634380311cf641e46df82ed01fe112c6578b7d1cf211a4701896d0c4a177480c8e90806318ac01883d91ce900c634380ff010e1a4c0188e74810f03fc343844b1ede189c054896d1bce0454701403185b60c64018844b258639641878e791cfa021c1ca84651d02380c311820f1cce074c10a8e6481ab3a440458b3c80231a347d9830f002203521aec34b06ba1a3c6ae48a7a4121f4a343c6871ce9227e1948cae8d0f1a1c73d83b31cf21c9e18e801707b218aa343c68706961c9a343c3b31cf20f2c73984e5195e00b434392a68e4f0ecc42d8e788d4b476c43b469f88861a7a1f7d32307dd03be19080ee8d470c841ec80ef81de3a42343c5db0d0e422c73a469fa43a39f234ac0cd016e0f32034c35d00d119d61ed8e748cdf0d746cb8b7081c304d40998e7101c236fa325c3851ced18ae83c8dbe8c070f2c73945518bba3a4229dc047195d13961928cae88d711ac5eb44e1864239d2255c0f71bcd12162088fb688d704c4099837f9bce0d265e28dbe834711e4039837f0732068a19bc573052e145c8e142938a26168414186950cd614dc14942fb8446062432542938e6e30b2110c5a10a2628cc8e741e5825a070489b41e38b2a))) (q (q (ReplayFast.packedGroup 6 0x4eac664408b88ee022a05ec5130a16068a05cd30905fe01ea05bc1c305263d82054c5671ef60f941cc83311f01029e2798513219502966298d188147208c8b787e4812f025c408409f851e01cc0f292188133039c8184097852a389a03fc47d0a3600ba03bc2950a2615b48e140598466065403b807f012e02647fb805901370894111893c813301dc03f84fb012e02640ca823304fa38cc1148c7f1325026663f891e812f11dc03f408d928606244cc408b9012207c0c387f480ff06ac119827d09ba3a8a03bc233032a0bc445b805984fa38ca02ac65f1045013627984ff13f100c637b850e805f13e40e1823d03a1009e71e8219004b3afc68081b91cc500462d785ab05a21aa2004c02f004e00947018011001239dc06d8bc5017a17d40ac8de71cfa107423483ff1cda217a013c0251c0600440048e770062368c07f8caf005200bc06d8395178a02f46f3802708c211a473e8e791cda04f41ff8097253d00be008803117f6037c33683ce804f4fbc34f40119b7e39d40048e770062368c65780290022009c01792c0804f32bc73a80251c0639b41908ffd1cf500460268caf002236fc73a80251c060f6c1ec8e7d1cf6009c7b28e6c804f009470184610062368c01480091cee39d40138e79012e01542ec868317363af2013ce75004a380c0048e771eb6009c1fb83771d7a35742a886a0809b00c46d18caf1b7e02840048e771cea0e340128e031ce6406404c804d1cfa0f642f88e7a804f00947018461075900460188da31b7e02840048e771cea0e340128e030696009c73c80111ce6406404c80391cf9013601a8b77005f1a4c34b8f6f0bc601fc94140119b7e009c73c834b1cea00440178d5c807311941d6402f995e002473b802f0d4639ea017c0251716380a008cdbf004e39e41a580091cee39d41c680251c0600c46d18bfb2636045c6f38139005e399c6578029012a0d7419083d900aa00442ec402fa63600f45af82ca804f0d2c0048e77004a380c1a8834d1aba39cc01e90e51bce009c04b8cae804f0e640188da3001239dc73a838d009a01846578e6d005201540e985d8804b14ec01280271cf2026c0048e77071e04dc0309013004e39b42ee80271cf2026c0188da323ba32ba013c0270062368c0178e73006a002473b8025071e04dc0308caf008e0164809402f804a00bc6df86750062368c05080091cee0e3c09b8061004e3152017c0391bce00bc1fb8fb6805f39d40048e77195e024c023802f004a0e3c09b80610c162f5c22590af1d7a0d2c1d54039995e024c0188da3008e002473b8025071e04dc03083ff1c0a31bc2fd402f8062368c07f810b26363572012c0091cee00941c68e74804b00e47388135001239dc03080311b4601dc6ae802f011a00946578047014900960128e7b09c232ba03bc08b1ce6009473e8bfb013e01dc05140a59f42408a04fc08b1ce600e473880251cf639f45fd8e75009a027c051ce7916aa4c6c1bb828f04c6118c1d6409f826a002473b80610136115c2eb8b650d6603fc3118bb6811700940188fce810f011c19380931f4202a201cc0251cf6002473b82131cca00e473982dd195e011c1938093015217642ee868304363a049a88721026204cc1fb8de71f6e36fa01cccaf004a39ec27080311b4600a401c82131cca408c2ed902d010e357408589b3041a399a043c5db1f96176428f85dd012600c46d18029008e084c7328291001239dc5aa931b043608340e780ff1d024054733928126a20724626800f0262173a01cc0251cf6002473b80311b4639e401c809b08ae357410d8e81195e00a405b8329204639cc2ec85e30a4a00f428f86b31cce188c03c8f391396073c7328e2502ca4a0203bc89f1cf500960128e6d173239f2012ce7d0062368c0128caf0052024c02a85db205a01dc22f83ad06960ddc04f40778062368c6578029012601542ec80091cee39d41c6804d00c201dc6df81330d3901de73e80250072357401e80171cea002473b838d05be00c46d18caf0052024c02a85d90d1a0c442b8804d07c201845fc8bfb00ee04c407081351bce39c405c8c4b043609a474082e50962008c0b085c5014a029c2a183b880ef002473b838d009a018434e40398062368c0858200804f024c6574025804a009c1d94025801239dc73a838d05be39cc0138025009a018473c809b08d5009e73980091cee112c22f8e79016e32ba012d0af001239dc0128e79075a0d2c5cd8338804b42bc5cd8bd8801300946ae80091c0600c46d1810b0402009c7398035075e0d2c657901901a9009673a80091c0601dc1b78e79069600c46d180271ce62fe401c8de700ba028c0988101062e0e1c16d804d013600d434e901317de2d942fe8685201a115406282f7004a061447c40398c3201dc1b78e79004e39cc18b83870012380c04d834b0062368c73e8039026e114c0a783a902021ac46f3900d02323a4a03bce75195e0ebc73c8387004e39cc16d804d010e01dc21580091c06026c0188da3006a0cc45fc92a717521764346816d1d2615c4045844b08aa11146f3805d014604c4080871901da19242e28f29076e08e423f870481170ebc73c8387009a01dc0048e030062368c04586191bcd022e02e81310202182a03bc0091c060ebc73c809b1cfa04dc2298039029e03fc03b801b0682009c0188c0c8073) (ReplayFast.packedGroup 6 0x2be27986790ac6144c0a991010e264b8c713909708521754057852686a308a40a942f58a02109417a434d853247e21a0cf6909b10cfe02084b7019a460424c925686670e642158d18862330741f98c1f07764f54187c11505f70ebc96742c7827a1fd43fc84790a260b1c3f68bdb0fd50b1e3fc82f7058e04f43fa82fb07e60c3c25483bb03a6307c997841a861f1fe408c813d0fea1f9c95980bd0fc50bee3fc82c7027a1fd43f984270f9218fc05e808a85ef1fec09e87f50ff211e42b186791b661c3438582ed023244d43f342c7827a1fd416387ed0fd60bcc2a087f8858f098c3f48119027a1fd42ae82c70fce0a543d387c91262440a163c119027a1fd43f1808b0a062cea131c13d0fea098c3f1808b0a060b1c08c426385ee1fec13187c9027a1fd42ae88990fe21fe427a87e7080a1fba17bc13d21861fd2131c119027a1fd43fc84f504c6022c163c1750fcd098e09e87f50ff211e423d41659eea046209ec1190fde04f43fd87eb115e1c2c79b87130baa423c39d873902ca0a8c3fc863b274a1fc41e187e682cb04f43f587e90ff6423c3fc938d0fcd04f60b287ef0ada04f43f685070fd60fcc17f8c1f058e1fc43fb82a505ee10d41cc91c8827b1fbc0b284fd069615b42df83f30fd60e7c09e91c90fee15dc26b8f7e827b04f40b2c7ef0fe610cc13181650fd604642af816d0fee120c26b930905f505b61d1856d086605b217dc3590fd90bde27987f884c71fac3f983e30fdd05967a687fb02321fcc131818105ee05943f642f78ff604642c2870d1f2e1dc417f91e085e3437480842a988520aa216fc48312050b4627a85cc85630a3c158424989e60922040c081203d00ae0158fb0855314146ca429789fe2f5212ac4f30de908be24391d8838713d499b414b82960aa209dc3a10ebd02be04e8389015d028e056860880ef08a403b408f8452028a038c823005e0a5c14584f300e2293c23c8513011e1b7437385d52426413c2858249146d023e2898071149e11e409d808f146d04ee14b802f0276294c0388a4f0aba13cc44c80bd231e1c1a09dc071149e00bc14b828b0afa070c285939480e304ec14b822f18a2294c038802e845f00bc284813b052e2944288822f14a609dc2908c37228108be5288297005e1594168413b8276294c50485131fbe20fa09dc2970b8200bc09d8a4f0a120a2c1178a37015a16c2117c02f0276293c28482970516170497d8a47145a0e7c199825505da08ba12ac02f0276293c2848a09058e29443708946845f00bc28482970516170497d8a4714823f7412a413b941229042ba813b09e600bc285883f053208ba16dc6c51b350a5e411851309e6287c14b8a1309750a5e92e8a1e816f15cc28b8296806315dc26b9072805f00c416d8a5305be287c1cd899d128e208c41f82fb149e31445048d9d005e0a6429980b680630e6c4ce89471046294441f87091f8200c216fc99d10460b7c528912f107d0b7e411899d0736251c91a8a4f05b6294c26b82a30466088c9858a37075628b41cf8eb8852f0a5c91942db9046267499c894685b30a6405b4071928e20fc33c87170d023fd403891f3143d01c633c870d0906156c16c88c704fe0fec51b8a4700e2167c19f932b25350b6633c87130baa034c51b8823237e28b2168c2a30b021c2c79b87130baa073c3bf878114a2421c78b851702863fd463891b9259605ac41141c394a629042b38a371046144c0e1413b946e144c09d41c388f213f42c0835b232504ee23c808f97b628b201ac18d08f213e411c81c3131a445483b86590ca600d431886e7207e1df40ed84eb09de2dcc047810506aa0e4409d901a8597307c8cf8c0c857b1ffc45442ab8446061c61791c0852713ec0c592f484d3369c2ca8daa84c701f41fa8f68841332f42ca8cc6840315ec94c41e985e614040c590bd277907961dd841b06e24f5a0e9cc1d07e633820e8ce151c1e0c6c64f41c98a26155a0d5c55f111604041db842c8347157c08c4189988e21020b2c4fd27090506446884110e210940ba4131851a4dc208cc141104a04c40a088250ac616043858f37012e207c17f8507227643d408c81650312206c40c9245104506261dd8417181a45d489f4165828220942b185810e163cdc21591cf104505060a08165103a0e8c40a416582ca207c0a0839907e634649678815054a0bb42248c1d07762e7420d83310dd6208a0b2c141073220541d1839f103a205c1f982ff0549050640c856d0346207c0a08165103a4b440c488208347208c27d88190ada144c23c9251224610ac9a29260831347a40b6c7790b4247220b3c2291b25046608c87e482cb15dc26b8f7f102a46bc40b881d073a47a421288190736155a0a0c5bf07e60504410814f89ae059a0a0c8190ada05049208e6f1ed20efc1dd819124c21ff427f91c8828320642b6881709fa472409ec42b17f9028e2d18c170d020e641558145259d025e2be84fb1046025c23c80a321fe0a2c0c093950a1603c204bc8251026208c2898096814720942b180a30ff904c60988814827300fc34a413182721c4c2ea8130827322bc40c4131902e46fc41141198afa034c3fe822309fe20542838f1307320bfc6658ea704fa346c15f4101a442227207bc03f170103b66ad8d63036a31ea070c4f92201036e935801681ab21d496b87e0818b)) (q (ReplayFast.packedGroup 6 0x15f400a93870cb9005605780150182158c2c0870d1f821b642d08889266e0ccc92540158182158c4448db30b021c3436c855b07c21c2c16886d9214a00dc17684791f820ccc08c874b10da44d411d83530029030642e80af038e040c2b185810e261754386864507c20d54060854f171210da060ca6b07c20d540c080c1079a377417e84a3094249a49af90a704c6492a060ca6b07c20d540c083bd077e064492582631d2a3b240aa935f018207ec97f42638b42213c4b092cd1e59071e057885d07c215f4081835501f639bc330816f0b4a170c403410390c60f9c59740af838e040c131856707ce16043858f37015e1f7c31d88ee815f108c44484230ace16043868fc107ce303c3a580ae84c7040c08641c782060f840e38263120a2424210813911ed098e2148423162204e459741c7838e040c1f083e704c6108c96c81390f721eec0574263a49e1f5a0e3c1031112108c3ef410387c2040c60f81c704c60f9c59b890b05fe10a458b426390c623d417f936a838f0f840818c1f05da3e3406185a10ac619e438686d9091e14fc863882282934f04431410387c2144c93382b681cf3dd441f40ab8d963eb2043ce3d058d01968568cd080ab068453d4045931a20fa007c427086615b42258045069613f41d0805501ce1464131835920521c74391834f08b60a6c81f86ad02922ef422383ab01fe021c03281031bf62e8c6ea85d11fe2190400780ab038e0a22043c369010e33da131c44b088e01141a583a1089610cc63140e7886615b47be40558a2618cc2238c62808b039c022832d067236341a6872f23a22d4c02a8b4a81cf01141968427086615b407384f30a264744319872f0aba157c36092b11491039e022832d084e10cc13184fb168a039c958828524462834360923d052a148c3678ae722361162131c889112a01562ae8404808b011421384330ada01542ae84fb205218cc14a851310ae098c7f6882280ab0cb419c8897065a0114213843310c60e8c1f181c908b20c54367829515ce22648d08054869b0ce421386c116ba4ac45a3432d808a109c219802707460f8c0e484590d9e3e5c07f882321e63dd2188c0c3278d052e1d18026808b0c440a580448623109c1888a270fd63fb44314311884e10cc1d183e308b21b3c5ae8a391a9e197a022c34d084e03fc0228acd07460f8c0e48adc808b0cb42418577089631440228310869b21d419cc4270b650cb6013832d084e0e8c0b683e303922cb2196c8ff02da23aa188c4330896110c20c831111960a6478c872f059a240436a851318d6086c62043118622112c20c80e7050a28342898a7e862310cc225841914f22aac78c87350da62bac88283e308b105b61f1816c85c3429441142df8a262d4212ecf35079d09162b583a3239216843b541a39076004c41f856d0866009c1d1862f1089014e1f180268027046400981a3000a0fcc60f8c1d05da0bfc0618841217e014a0d1c8450026046400281a304ba0fcc122813985fe239c09c8f6884bb046400981a3108a00142df83f301f6091642084f5048a014a0d1c83d108a00142df84230f9e0fcc07d884100a6063419986d90dee144c6098f0b07323b2441a40fba482141c17f8e6f07a6475c2a781250c9d014e07d80048027009c41c81a3000a211427b8513073e3ee421484210f9e0c4441e400585be1c2c79b87130baa1a643868fc11076211c3a0873f004e0f9c42291cf237e0cac31d80a7092210f41d3869d0bf210042ec864104ba0d3475e8bd906720cb4002801305c2014c77b82230ca90d363a082df0e261754013884506561c2c79b884710760f9c8e7843d0e7e029c1d385f90c8213cc289870d1f8213a45fa84810caa143c1634333a6220b1a16fc679108d03a611480e881f703ec163818b091a0b7c0c58333062648dc4224333906a3f4442b42df8a1645042a684370d221364136927f0436085c8a6419784ee0712086c87708461f5207dc2c7100603ec88e880c81f712348d086d70db23cdc37b856d01f6144c40640fb8a4e0ccc2dc40db86b60462013c867021a144c16380271002088c27980db0a1e1bdc36c86451f2e3f04988886301f6219426b8c51109208cc61586fb0232061c8e0819703c214fc1ab40fb804e2004163850f0dee3f043848836804f036c01385c1051603ec289810d04ee31442908c371fdd0436289810d105603ec16380db0e621b8c8b5836310c90436415834d106d03ee08c82c710c644740c586df0cb603ea013c2c71092009c431851306b9009e01382c7109208a427980db09ae219428885290dee1bfc7cb86810232157c73486d505be0a3c41b810d0fa50b7e01380db09ae219442484f3058e08a428885290dee3f045e18331023212ec148808905be060437f86811cd211f427581c10a123fbc89882050b22163c453927111650b7e28884f310920b1c11485290dee3e5c07d4027858e212411484f305be219428885290dee3e5c08c8027030203ee4c68836804f03ec105802685bf212406d82c704520dbc43182df0302046433e883686df144c163835d881e062c08c435b83160b1a06dc86906b613cc06d435b8b420d6c07f88690e8e1d1433c851302a61c4c3858e27212e08742ea8f370522050c110852710c202741c4800d16ca21243a8883686b721a43a38745015e1f4a1aacf6900f9) (ReplayFast.packedGroup 6 0x4502067c0510002033a016c051000200b4067d3dd004d02361938026805b0004016820b011a0adc02882c70756487442d8e5d19ee06d4747402d81f6023415b80510002170408180cf042203442c580eb029e0eac5db81fd005903ae7c980170092014400082c7258a085c1e481590b6a03e45db921d0346233c0d08c750372350a068c5c11f26165c8e28577036200641e740cf858e005c7c993630b7501460008051075e3002028c051011b00048349367089101460008762807f18d410580248003046400b8f9301be000401d921e805b022c0bf80268003014401680011f26170407d801701be0b1c046803b019e11bc76982c506ea16ec0cf83d30186022c12686590c6e06f40138ba7007d033e04690b71f260e6402882ed234210ac04585e11086068a046c08d005a3e4c2e080fb002e037c6008473058200ec7af8449183e074c0f2408d837600b2028c02d1ed2000600b8f93032a2ee428380dd00764d7c000403b924619c41ec86cc800303ec7fc8f931852128428385c1029e437416388f1058203d401d80270002071a024c93312460f5c338403f995605fc72a837506363942016c02d00a200640248439007e3da2024c02d00a21c4416380170b823e4c013808d0316022c418828b00920432046c027076605fa028c3d3079e153c90f82ff05da005c7c6802d0346022c4c686590ca61b7435f80510fb62234958888480a3468424b402d8b820a3401683cf07a64afc1bd8f50805b005c14685c1011a0b1c075802d004e01261f1888d242a2242016c0eb046e030c7c985c10cc2058400b828d01be0234163810d032a00b404591a1046e15d46dc8cab2266012406880cf0cb2194c0d186dd00a220241e3889480a340fc3c186b5009e01442af82ef05a2092c24b8bef112214f418d843107b900b60ca80c3058e218c395802d052503ae06185c1051a023416380171f2603ac0868a0b049a196436e8831214a20ca075d3f1004d00b607d8f9316b236e407f82c7054632ac0168fbd1bfe0ad4162811f022a39347158e3b1ab2379410880eb1c6104364918f40811b193c2a78e6e802f0b1c08c816f002e02340c58f8d07a60bb40868f6c82df05bc2e085770b2e135c43d40179f2605bc2e085770b2e135c08c80c3002e0bb4416819b10f5005e046816f0b8215dc2cb84d70e22030c08c80171f2607a40ec882d10f608dc149831b064e39520f4c16f0b8215dc2cb811909ae062c43d41d99956329418c8ca6834f04640c58870807700ec8a080748003009c460800127d233f20d0c2990f9905be08c8f93105a05bc7f586590dca21f48b5887e82df21f47c9882d034202343ea80c303d205bc1e9931b034e357c082825d1bd1069e10890dd04160bc40ec880282df03ec046801701863e3443e8f93105a06842be81e9034e05bc15a80df1eb62ec41308dc12506183c33b83ed08960562130c0fb056a3e4c0d8802102b249fc1e9918516f23b4a0f4cf93105a005c29582170a720a640d1416f802e1f5406181a702de4c6c1e941a7818609720b7c0c31a9231ca0b6c3a315e102360b685c1011a165c2bb887c811b3e4c0b781e904c2142c28381a6806f00dc0468a42806f062c01b42618b820a340418c3b0886487449941e982de06ee0aa8ec90afe42dc74a41a7823220b4401887b273a21fa0b7c01702da3e4c43e84d7023220b443581e910f505b6257801702da069c0b784d8834f17042cb85451bb20ebc376416f82da1704069850902de3d3a0b6c16d1f2620b40dd880282df3e4c2cf804b068e1a94273416d9f2605b450240fb81f604620b6ca0f21d903ee2e0816d02de03ec7f586590ca6175479b8f1727960a440d3823b873207ee6668026834f145c293852d034e13fc10e82cf051626fa0b6c1fb05da05bc2e0816d047619348ad826084773e4c4188f930b82166c0fd8e8902da20ac54b82ed0abe16742a28549093a12841828d051cde4154066801d03624fac161907d1146252c824892082db05bc7c9823b105605b4417423b9f2620b2100c375075507ee2e090fa838f32dc658832706423a0a0b7c5c10b3615240b783cc833708dc149416f833605bc08c85c10b3a3a247c984d90942071c5488989161608044fb41c78b82167474484d916f21704744819b0232157c07d859b0a8a15247c981fb13a620ac3f584ff046e088c32b813b038d07ee2e0859d0942066c08c855f0b3615142a48e891f2607ec542897d13ce080611b81870556390c1908e4683f70e8c1f1843306b2071c52b8e6f13bd071e2138f4f1cde23fa0cdc5c10516166c2a28fef0b82167474484d8832339240da8cd482df17042cd85450a922a5c0b7828b1e82363c253416f8b82166c2a483cd0b3a341454b8041019a00740cd85451d123e4c0d882c720fa05bc2398341075d05be5bc82c282930d0c99841039f264d8a07dc5c10b36030c86640c1a6b2009a057c5ad0b5e16a47a9828b02ad025e4958f7e806f061c4f24015a3ea00542799100802b217400a83e11f1a030c2b185810e1a3e5c08c8f750025005600a803707c202bc92080c105da41b404b8ff7249503061f080af006e009c1f3837d0cc212342d0857d20b221f49a38200806f0f8442e80af002a05242be835506060bfc07d8e6f0d3605bc2d285c3100e197200ac015084229aa00ac85d015e)))) (q (q (q (ReplayFast.packedGroup 6 0x76c98a928b03be08741488105001a1f82081c1810203039c08c40eb8302046488c806110b203ac1458509020202b447841018232018442c85c325f62274279855f01f748fc38040eb800a203c323889d0302076c11187fa81cf26340d140d983460f1c3fd40a58186027a041d11d0ff5018600287fb052a0464030887511e6421418981811136316c44b406189fa0a5411490670cfe175483f802680bf220444e88751116040489c82da80bb16bc1bd825e80b713e48f5400b8016016c2c085630015016e02d805d00b6208a02ec70d16ae1e0c3ca405b8016018402f90fd0cf1004e7c886628017004c02d86f10cd6020c02e805f00161e7c60587908017004c005805b0dde1b1c05286bd00ba018421184090a6a13cc38e405b8026018402f805b17ea029602e80610f7e102c3d9405b8d9219ac041805d00be0d9c095400b8016018402f80a48027002c030805f0026016c052c75d01ce029202dc05d00c2017c213805b0222187430d86e7207e2fd4605879480b7020c02e805f0f121e8c279813a8027004c02d40a58016020c02e805f0eae302c3ac401380c2017c5fa86f10cd6004c04181608027018402f8bf50de219ac02e8c0b002620fa02dc08301f6017402f87950f461f0c60582950cd61ecc39b856d0b7a10ac1f980a48017002c3cb800b021a03aa005c0830016036402d805d00be068c605829516ae19ec153873b043e1cf206cc05b0ede1e2402e805f0eea44540c3876680b7045c0b7805b00c2017c6b580d9042635fa06cc06102de016c08b80d91b0e05c408140d9822e016c030816f04ca086c6bf80d91f6e349c0b88d8502a236020b7c17101b2045c0b7817f00b6017c10d8d6700be016c6968fb71a4a35bc6b4815187b605420bfc1171a5a016c02f8b8d01b205fc10682a118ae40bc2bc82ea82ff016c08b805f1ae205c46b785b71acd05be06c8215042612cc0b8811700ba016c0b78d3e82e3036422141038b6e361206cc117051e03642858b9f077618e45f280f3004600fc10e88bf0186068c08180710eea249c3bd41518f360a543c740d981b205420b0c7890f061dd209dcbd30ee9045e02e806100be04ec03980d981b2045a0a8c05d00c2017c09dc7a10f862fd4378866b181620fa06cc05d00c2016c02f83650d4e40fc06c812b8f2a302c3d1411780ba018402f87990f562fd4378866b18161e32005c08300ba018402f85bf02c20a3c09d8dd92262002c0f6812b1bde0fcc08b412b827616fc6ec83450b7e04ec6ec828f226207b402e805f025610448e98ded00be01746f5805d00be4c7c6f883170e8d04ae09d828f226204ac1398c1c825716fc98f8470801716fc09d8dd922c6018402d805f001634b48078d69025610446b78bc51a4a0f6c3cd87af0f1e1ecc14a85310a260672095c345201d002e005806100b604ac6c282151b0e084c2db8d7e8257016c030800b051e04ec89881eb1aaa079c6ba81cf089603fc1098d7f025605446a58465042a360c2928d868257018402d81b918ed002e147813b226207ac0f385bf1bb2002c02e805b02e234bc0958d291a6e084469581b302fe118410a91d31a7a35046a28d3482ff16fc09d8dd9068a0d0c1e0841682e316fc2598413082234145ce91f68277018402d859f0e9e05c409d8b9482e3167c039817104260d1404441718e9e018402f907b182905860418160822f045c17d416f9a6616dc6a0416180ba016c02f81610eea1db43b982970c8640fc605416180b6017c3a1873d0e821e0c3338631052d020e04180fb02830fcc000413b866a3e92086c6670dce017c0308bf50f8d03ae3c187868107020c075810d0f8201740308be7085e1f1c03086c4821b01743a6810d0e921c3c364866b0f061d02086c00107c201843bd82e90eed040e5ff878281d7020c3db87ad00ba0184038883f0f0619a4363840a810703ec041883f0f1e1e2c2b68433074618bc3ca40838b8203ac041805d00c2017c3c191150cca199c7c186ab0dce3dd45de80c317ea06043d5889917221c6c3e240eb80c2017c03880eb0f85020e0ee877b0106003c3aa40fb80c2017c3c387c70f2e03ae3c180e7984a199a06cc06100b6017c1b28beb17e90346143813a819f04647ba81a28123039c038406ba4a2144c29b912280a315bc12a4049a13e07fa01fcbed040d00b61268ff4802f45cc0cc40079996009a000c0cf005a01ac00085c1029e4d1c92c8b6901f6001c2c58f93002e037c0288243269a00fc7a78443009100fe92c8b6904860bb427885a7007e4e4c197808a80d7001c0168f93002e037c2e0803b16f23d3a01fc1190346210c0a04007858e000402880070b82165c2bb83ab0a421bb4587803e800f00b414685c1000e01ac1e684a3094217ac2cb406b800e00b42e085490a9e165c24f8f4e800f00b42e0819504da03441e683d30a9e036497e8f4f03f205c40f98001183e0d1c80781cf00a20eac0358443054a001c5cb8385071a3c32035c0512439001e01683d31f2603ec06f82c701f2040c003806999ee3a3c0db8eb6800f03fc075809100d60ad408a80690bca2ec4003869c8207358463c81b71af103e66738e87036e3aaa075c0910cde01a416e8e1681a309b40008043060d00b60168001019e010c06884a116dd034601680cf0b82165c8e28545079e006438886f30946) (ReplayFast.packedGroup 6 0xf1c5a540ad83c602b40104107a37e009a056c0ad03ce041c2b181eb278e0bfc042932b1142030c1e683e11ee213cc0f4903d151907ae0e581811fa613f451a8f6714f102b60f3810703d64e6c056936483d74f1c04280c3231e40f42e941e9918a01c419c8a3e83cf009c0f38a0713562a0452e82391f3225320f3c107015a0462083c1071109078e00083f310ee04644418433004e1f5c21382c703c6221c7f683631109078e00083e10489077e0e592492715077614a82e683b713ec11482471fda19ec37b93af0a5d07669cc882283ab0f2c62141d3a3de01c20e3c751028a06f614a823e8377136c05c41b7810a170c0d78dd3001a272c08941b59fea263437c41b3a7c61faa0d8c2c710b6462c75040619aca01846a98d7283573c6c79183ff1bf902ae2838c5b11720bfc055419fa736160c9b240f183e203c20ced0f101e1066e64780448327156c1fd8884831f13f426841699fea160c8e541498afa4c7201ac3bb006904ee25c8906808b01140384097812e2d8a068c0d118c103e60b4876111c102b611b85691ece060403e9197172102a66d984790491028e0a180a2813b02741c481608147066c14e409b852208fa042c0ad1b1d006e00d86790e1a3e5c24188e1030226342be80048037120c470857b0cf21c2c35a87130baa18dc00d80a9010a028c11982ff0302158c04d89931332265448f81ab07ce08a430684351e8a06fc753819f174a0c6c22f80f88147120c883818f01a602b49e384b72535026e0e784ff013604ec119852f1bbe285a042c01b010a04ec50d8a1714320f9c1cf8d1f1279021641180850036120c470857b0cf21c2c79b87130baa1c347e091cf02a610ac10e80a3031e06742cf83bb26d2105c276822f0382418c7d78202810b006c24188e10cf21c2c79b87130baa142400a882302920214051c2c9132d02168e78491085608945f09242803702a42e180850a120a2c6c780a3002a208c9f285c3221e0cec148815500360222042c193002a02120c9c48311c23ea40c980a90cf21c2c79b80151046029c8e781b1073210ac28386e9273506c641180a7239e0e6421586e92736409417f91d6832715ec0c940a9890623842bd86790e2a1b4c03891e5015247bc0d8819323ce464422c41b180e202a48f791e50906238433c87150da615f40c781b108b24644450859f09da478a0d8c0710afa479c1fa82b88153120c470857b0152034c9e380ad24ae3fe2054d1e500e2120c470857b0cf21c342ad8193015213fc36a841f128a4eec51540a9933202a40d5c1931335067692181a1086a06744a141a1928a06761a888228337179c0b0417f8a0e3ab2005c00b267d05c6005860a8057002c015416f80162fba0b2c00b2595058600585f882a3002c82341499f520d0a09dc22502a6208a095cdf31d2e0a0474d411789fa157c21283a11f71044e28480ad0ec9044632784d8821b132c2d590708213078c759410599da16546784103a2ca4f1207dc5810e1a3e5c12690f30b021c347cb898d11b22b047c28aaa81cf4c344c140d992c248044e240d584123312041c07d06062b6c47040619aca209c0ea8e3280bf32e467884b51a0100d67d48bb90291008600f88930232157c44e802110ea13dc21285a30cb600d41fa8f8d0186033a01ac89d003e224c0108875084a13dc08c81ab1101008600f889d0232157c77684f30042225c01a93f722c23ee42a08fe7101e0e6408840358042225c776889d017a22dc471921a8043227408c802101a603644074021913a13cc00f88930232157c3f093f711ce4c9c2d180c30dee196c013824d2742060462d889a803f00d4030805e80370d1c010801f00360ef45e540618b3e00d443a806b0fc210a408c889d09ee018442c85c30abe1c0436d80d505163fbc041889681ab2274289803510ea01ac3f08429023213dc2af80d501c622042b68b670c650356035803501aa203c43a87e1085204642af889d09ee168c30f8c190d56044c06183bb07a20bb4013839f055101ae44e803510ea13dc03088590b86039c07d81af0776040c20d8417066210ac013839f00d5040e08c880f113a038c0d188e3262a199c31887030ff503ee01a805e81cf225c44e8479006a21d4776805b97b6009a01ac00b00c2216444e81190ea600d402d880f01ce225c07d810281cf018442c80e7006a0a342e1864f0a9a3f5a081c11900c2216401a805b101e227445b824d0346238c32c8653047218c481f81db25ee0a0a02dc5c301a64fb46ec4035800a00d43f080e7113a0464081880f11c6041408686590ca618c4373903f00b64c5444d810918b61df444b410d806a0592082c89d09f2299c08c41038a16018442c828b0fc2170c08140358fc2018442c85c3113a04643a980c311ce225c0d18035101e0a2c28581039e824bec28a888a81cf039c00240eb80e64a72073c1190472018442c85c3020a0a2c0738f43021a030c44e80eb112e060484640e78302046408186df0cb6039a086c10d0009044619882ed0bed043608c8181113a03ac44b847909ea092a081c0eb112e22740c08495020621d2082c0eb0329040e1798868806b002c01a40fb806a068a075c18101d6040c32c86531f0618c481f8005113a13cc03088590b8604642af810505160c4428492fb01f5041608c8239113a018442c880f11c6)) (q (ReplayFast.packedGroup 6 0x487c0e28595086d01de00888850e3e0274081855d00ee281a04ec0110cb2194c36e8f37214a2a345608ba11e31012e2e08001051a193c28380b905fe153c2ca83d11936012c08f91d68023009c041801f013a0a342e0900904ee065c008864f013e0eac7a7849d1995027e14685c10c9e458c0d24011910a007c041809d032e09dc2e0828d002207ac04f82b105ad027e041809d09f6157400083e1004e007c0a281550346027c43682f318c20c8c4bf409f8106027400083e104ee170400f828d00e2034451a4011832a1c7c041809d04ee2fc400f828d187600440aa8443243a392204ec03b109d0246441887710da0e840e48888807700ec08c40779336208c508823d05b1016e0c581da8077016c4028889007606340bc81a280b7222400f805b10da034c05e888480b700ec444851308f2016a01dc091100a020c03b809d0b7e007c8b1854f07e634140a790790a4200ec2e58513166101de5978b45130201dc55e409d812202744028027003e034c04f8b1909fa0a3c4bf82290ce641fc0a286f71f2e2d5c0de883e813f007c0698027220a21b427e84250abe1cb443b409d967e027404f84f31689027e2af871d1e6e2d148e88b2e813b2cfc2d08b2f168a144c8e880270e66175488f4091910a04f40c388f30345020e0558091003e03fc33c87130e2e18dc2ea86810106027c069807d0302027457087bd163e260c27e82291cd203a483391bb037e04d428c8170813b13cc041809f0122007c069807d030202ac32e86790e163cdc38985d50e1a3e5c127856302a6473c61690f70152263407081430f3a0a742f3809c8153024405581a11439027e0558091013e2b7c5a283511301027e0488563013e19e438985d50e1a3f0405680d9015228d206cc09f104502b60488563013e020c33c870d1f821b6400f81c31045027e04886790e1a156c05680910b42027c0738b44813f02ac048809f153616840a98351045a2604041801f0122054c10e85630cf21c2c79b8c2d0e26175487b8399239e10ac96481430712073c3868fc118fe061405487850f523d7204fc0910ac602ac00f8083051e19e438985d50e1a3f045ab8f97131a3dd40e3818101862b7c570809f01522b5a041c0ab00b2020c04886790e1a3e5c07d898d1582054c05580d881070244041801e81f702440558a1d1046266c112815281c3024400f80d30342024403e81810cf21c347cb898d000902ae04880ab01c203ec4968ff7128903ee04880ab003e044c4c140e1812202ac00f80fb01c2044e33c870d0db2429405e825681c3038441140fb8cf21c3436c848d0e3e429407d82e081c34c4c56040ab8156045c04886790e1a3e5c089801f051a03842e181550676260c4f8927510450386048801f01c244b4041c1810105038641180910cf21c2c79b87130baa044c289816712fe24b411080e082cf024433c87130baa044c287899a822f02ac08980911582255499c89b88227024400f80d300fa060408b912d0225045e04886790e163cdc38985d50ac6007c4118a352602054c61692f700e1044e0488509003e044c14685c302aa4d7c19d922e8227024433c87130baa007c069811316322c7c279910521ed044e04886790e26175408981071681044e04886790e26175421283a126022e8400a86d08157024400f828d0156170c0aa833b168902ae55e8a491302024405583df13d902ae048801f0cf244ac896870d018606045ab809f23120cf432f409b83ae376a048c0911642026c5a3802705e60e7c5d58b4a8137024459084fd1586079c00f8091164226145a5809b16522ccc013856d00ee0e7c12a8ae3052206dc157409b95862d2c4c28a4d19c6079c284801f051e0244590871d0e0205d481f8f830302059c5718513022e2d0c82a81550136044a048cac3003e02445a380d313e62d2c0f48a4c8123007c0488ac313e6293411c8d211695024605e8b4a811f0e7c013401f803e13cc444401f8122046442781ed0156007c0c7855f058e0fcc047418f831e22140f680ab003e1f5c21483f3027221b20c7c091109e04641638313034502ae05581838cf21c342be811904060bda055c1190fae158c44280ab03060bfc9e3932b1142030c73783e10b0a1c3438990c71f821754444853f0a261a220c1c1cb030221b4214818e82cb0d548a48b90815b2d749cc8b44812302b404881f9015a02440f180210cf21c347cb816513da4d5455e4165815a02440f180210e3e4c8207dc9f11fee2d12056c82303c60084048899b26722512048c09103c6008433c906519c602b404280fb118a132451a40fb83c600840488085039606042b180fa815b02b40f180210cf21c344878fbf032502b604881e3004219e438985d50e1a1b645ae81df0a160e5c82a882312262b047ec92e90305024605681cf03e6078c01086790e2617543868f9720ca338c1518071121a1ed42648b1903fe050c2db809101864f1c59f820321c6059499241ff8cf21c2c79b8563185a2d02056c0ad03c6008484b86790e1a07fc41185171692006c4c18b450407062c12341ff83c648ac01041f983c60084055c56301f6060405581ca83e7078c01086790e1a338c0f99327067213cc59841f383c6008433c870b1e6e24148e8891283db220c0d18877001e1f5a0f5c197243d07a61e3898483cf27cc4c28a4d1586) (ReplayFast.packedGroup 6 0x3433c87130baa1c347cb8645003e0b1c04d804d04464ce40c3852f259a0784126839900c6043c0bf8900809b0b1c00f8047013619e43868f97009a0b1c00f804702d60214405409b904605ac99c899f010b006c01740838cf21c342ad81d9003e011c33c870d1f2e156c880939909fe013605289be808f007c023808500fa0604284828b27ca003433c870d1f2e06d4026882327161342026c01f001a1424023808500fa060433c870d1f2e06d414593e50022054c10e915d03820fe48804047801a007c32e86790e2e1a0483282c70ab6011c026809b099202a4559404d86a205ac00d8aa0808f197400f86790e1a3e5c163804706a205ac052801b1445011e33c870d1f2e007c0528822801b007c163804d0106009c00680ff0896028c0538015008d029e03e81810cf21c4c2ea8351237e28648968a98808f01f40c08823225a2a8c33c87170d021c4c31b822917d239a48dd81bf07162ebc02340a380fa060433c870d1f2e06d2041c04d234619e43858f370e2617542b182c7004e020c051835102a630b48df92f71381028e00f807d0302208c89689be8107009c33c87130baa088c99c907f10e50136053801e808f011c0b84005803e0eec0028c03005e012c02680f7017901661dd92b91cdd012e17f859f0afa49ec0178d8f015100162b1801f00fa060400a8004803f007c163818310124ce444a401f8306225433c870b1e6e1c4c2ea8563058e060c013801f049e012c3c991cf02a630b41a8832b0456028a025c2c70096016401386790e2617540c1857d06a246fc04188fd11ca4fb4308408389e6156c02582c700b219e401380830e1a0fec008859f01564f94308819d01ea07940a340ab8b3e054c10e835109e619e438985d521ee1c2c79b870d1f82060c06c888f225a142c9b485b1030207049be40838cf21c2c79b87130baa16b48e784f321ee10ac1cc80af08e1016633c870b1e6e012c0c1805909e6474431e890880b3012c0c182c701a613cc48a828b003e19e43858f37058e054c0c1816b169a08743868fc10ab615ec1fd827f00222c8c2cf850b26d20eec0e08048809702ac02c81830106208c0258ac8810702ac163805901ce19e43858f37030615f4068804b010620fa068c6790e163cdc0c1857d00e2020e8e88082809719e43868b571f2e44b4025825681570b1c02c80e70cf21c2c79b87130baa1c347cb91a101a2066c05580e081cf19e43868f97051a055400685c301a20cec070c183104649d44fd40d183062b2499c89bc80b315f402c82c701a203660c1882306a22882068c2c701b219e43868b571f2e012c06840d9858e036433c87170d0208a433180d081b319e438985d503062b9c0838ad881a7060c5a7835115c903460c18ac906a22a7a05ec57d10de072a056c07d18b603e2055c221220102a62be82ff004e006c26d827d1835029e017804d8afa0132052c98d0302059403e409f981a004204ecab1131a28ea04dc8b111be47cc47440998a9e19b2040c415002101ae5ee80108087010c5b7400d8b8600346c781af055e01ac0f8808080d700346c7854d260e01ac048c00100df16540e2406b801a034c03e806a801b003400f814100d50036118829f0019004e0098f2a807f00fc103806f21e24ea2041c4f31672156c00a8513014e3e9c2c2844d208101ee7668ec707fe37d203cc2a5004d01de1729180809b006c0dd404b931a3dd40c080a4807709642a540058afa04647ce8004805f0134017803b0096468c0c08035002a158c0cf8f70809715f413d865d009a00bc01d801f004e13141d5804b0942332a025c3ab004e335c76f832900950136017803b003e15f432e88e702720064379808507e9012e01d818103a6160c2b1909b05aa3f4a017c02f0076007c2be80270cba012c2628015075609ec1fa8cd309423b82025c119005e00ec32e81810afa3b2c061813107ea0a340aa935d00f24a72017c01f0a0e00ec0c0857d004e1974017936f26bd00be17f807b01a6012c01784cd107d012e02582ff07d2161486787130e16107c2ea8f3700220b2c1108822809705a41f4804c8077007c03e8c5b278612b200fc65d03de009c9e0803b009600440f7801f023216143868f9716ae01dc8b28083012210d40c4409193ca026c55b4083809607bc2c2870d0022156c1fd87db0232007c025803b0b0a1c3403b90a901862d5c2be828d02aa04a40719031000901de2e181ef0ab626bc36a8a8b051a055419d8a94809715f40f7800500960a64418404b81061c340f78027278204642be807701c6012a041c1ef004e4f042c2407796ae4abc002404b8776053200fc01f007707bc2be914509ba0fd40a4401f803e00ec0aa85c30516012c061812f01e2003414890bb08560ebc238404b803e19e43868f97007604640f7912b14c2095c899403b82aa170c145850b01d6376403992f327ca4e5c82681991429007e1458119003e00ec28593e50022012c33c870d16ae02640d1404b8232007c145803b0a164f940088423247a440201dc1ef039606047b38a9526ee4f3c268401f83de234448d82370cf21c343858f37046a2d5c2b1828b0ab6142c9f288dd00223f7c78c82991bb6138c1fe40118076213c04180010022007c441842506960f84048401f8282020a008c08300020fcc4368083003e0044025800100ee))) (q (q (ReplayFast.packedGroup 6 0x14012805f02824d6c26c81950116392a02fc005000200941e281c50182162404884d909320bf418285590482001401280010182024426c82ff0b1207141e28141258a06c40028001004a07140608589078a0244962800909b212642ac8b790796005c16191fd134a23041634025800a00040128595028200ce1d98006804f00140a083aa804b01ec00fc01f017e3c0200fc05f19d2029c6784017800a00040128027002e0f8400f8033017e029c00d8104817f3c3c04e8cf8806733a40198f0080df00142e08e5a803f009c21b80050b823d3c0a083ab000a0504223801f051a0db41bc808125d6411402c401f80de01ec00f40a5a58a38f203dc00502820eca037c005002e0504083809e80bf006c019c09b1df5007e0028141002e2e6c07d801e804b00940028027002e17042cc854907a20a342f5814107560db42238c9b0102045403d88fb013a3b52013c005051a00040a085c10b2a02440e2802702220eaa013c00500021654012c017000d007e00f8ce719ee029c677401f803e006c04d8ef8803f3bfc04e8f0c802f00141468001002e30ec0378005051a005c21b8c3a802f0014098801701a2001400b803300020a3409c858d0262169c1e583c5028200b4100802706f6134c096805f003e02fc1638e3d098e00945cd80fb06c1017e06b90d126d9009e0028001078a169c09c858d005a005c019813120121434345806d099e07f200bc005028208040028001027216341e285a7026240249628033004e005c05284a300bd02960028027002e000409c858d078a169c0989009258a00cc016805f9c5a0b1a019c005027200041e5828d058a04ba013c005000204e42c683c50b4e04c480492c505660ad402e82c71c7a128c0214017800a000409c858d078a169c0989009258a0a3406f83cb02820f842e0805f19164b1409d813d02f632e46418c8d04a233e466f801701422a0c1c3813f195a02940a8803302c6009c0b7405f81be169c327852100be094467c816d152104f6645813b1972320c646825119f2337c65d80a115060e1c09f80a502c205447e1807d1bc504ee08280048273001409ac131028208040604131800a02445bc412f825e017496a412b8c9e0eac24e8006806300c400240fb886a03ea094ccc91c7e06e474d411f90b60af475c41179daa0ecc0544051a6e620c4028889481f710bc43c40ef800a06540008233055a38ac2dd848b006e38dc6a880ef194102be7868f1d012a33da00cc00507e616fc00c80af259e11bc61c80f1001a013486c83cc803300142df83f300320f3403c8f43075d006600283f3028216fc00c8fef0096055c08f4019800a0fcc0a085bf022e04a42a78d05094e006407d8bb5149504a60028f7f0b7e0fcc7a0833f01562e4c5fe411f800a16fc0784117800a16fc1f985490a8a3d042534113815e3d02087c56d0b7a10ac21a806a8027341c009842b086a038c0354107822a040e223806a81fb2e6c76e40e7852a168c0ee865b0cd61e9205dc233057a04ac0d1409182820ecc0008595000e000426b81410b2a022405d921f032a024407e80e7194503f60a58c8e8123065404840bb8002135c0a08595078a2da400b885b19a230c472282c7023206e40c581a70bde2232058c3cb000d02460458e44811302440e2854f0b2a0f342ca89230a9a15dc36680a311aa4364044830b0047086c26a401d85da135c2bb921f0176156431085ad051e11d400b801d0b2a0f3c06180b104f209d4109820d03fa03ec01140dd812a3842067cc951932028c64b4023858e04647df80cf0abe124c32d93830b4500762bb85ad0b360f2c00e8271004502ee28585b1226216442c7805b876607ea011c2a1058e015c49b401d8aee16a400e855323e100762d685770b362f1414786cb05160fcc0af84d70b5217cc00e8017004602ec16381190c4241f40fa89a50fb21f4402d87da803b007468e80dc81f70ddc77440a98152335a07cc343009903de8c083cc81eb025466840f385f2090487782d3235903c65c9846e81d7003402691d30799011e3b488a1008d03a628b891c81cf026c72140e1995a397c04d8e5681b333fc6798c9281a7387c70a809b193d01fe0d187dd0f961f3403f87de81a315dc1af9072817b022c8a5811912323452056d0d90df9014e0298556815700341e740978282025a054c09b1dbd02060068080804f0c2401340a7862e009a052c3a5004d028e18e8026813b0c6c013409b863e009a04ac321004d013e0278026810b0c6401340838652009a03ec30d004d018e1fb834480b30fdc07e4011882e0042026c41b0021012e2cf801080570254015404788ba0f32022ce0b0b2a384a01ac1d1004d00be3768026805b05cc00b40218e5a009a00fc0f30021006e1928026800b00140104015a4aa0042006c3bb0021001600f802f00360014008801f002a02b40c0800d0afa06ec33c870d1f2e0114832855b036a2dea00ac02d0cf21c347cb800d003e0b1c2ad8035009602f402380150ac60604022804d1f3a4c9c46d8062806b00b4006801f006a016403e4035801a007c02c8034805b020c33c870d1f2e003400f80bd0302011431e804721e600b2041c6790e163cdc006813b224e473c48e40638ab60b3436a404d8cf21c4c2ea870d1f2e208c980816b0139011e03e81810369003604185a1008e) (ReplayFast.packedGroup 6 0x1c030837b018202c42d8811d017501460e2805b00a23764058811680a3002407b805b07c203840628e7f20fa04f426c84a10446035474f809d1d390126014814b02a23b02019c08f0146052c02a8b24806300c40578051017a045c47384d8806302bc024805b038a00c407e8057005a0f140194057858e41f41068057126d012602482c680a3016c1e58032809302bc05e80bf0092130c02882170416015c7604051823203d41cc80f700ae068c0288e071fc20532024c0af0766012203fc1950116056c7194049815e02f405f81c5000e03f406885ad0b56084402d83c500fe082c02440bf8906039498440bd875602d642d8028815f021c02d40a58a2e0b7a02dc0a5015e08ec014805b09b2042c06385491cde0eba057c12b00b5029607e80c70216016a051c1b3075600a2046c3b30051021614a8067013d01a6034808501aa02740844085810a02346604069997e3a9404a8ea8808b033c041809b0089017e0578037806e33bc0518cfa806f020c04d8f10803b007402f8e2a800b00dc2238004803b171c15680951951001601480a5017e056401b80bd02460014053811f00f20f2446a84bd0082347405a928701024b9410782c701f601a2002c029014a235408f80a702b200dc05e80bf024601e41e492e5000a04c468b80f4800b02fc01480a511aa056408f80a7006e02f40a78079026a0f2468e804105da048c06e81310aaa345c0668005003904d603b855504b204c208fc0bf00f202940148159017a02fc09188d5023e136206ecc9901ba386a08fc1230792029c020849905fa49da05fc0a50052035c05f83cb1e0100de04380a5023e00dc163411f80522354017813500f2056426c804116f21264097812125e100de085802911aa03f40a78123028641e409a80a700f20f2468e811f02c2188413a820d0b764014761803682c3010405a9287173a2daa08fc4a125dd02f60148111015233e478f80951e1d00de0ae80371c710006000811e80a30004028401d800202f2002c01d000901160228004819f033c00240bb800202ea044c0890009025e04b800482bf000442a40d581aa0012086c10d00090576000848a82130424002414f829e00120adc0010579000e002800100050566000892a82af00040ae41558eb600120a9c001119105460008a68829b000468a41498002452a0a3d1630009050e68c80048283340c002413f9a0a001202bc00100ad04f600089a28277000492d41399efe001209ad2cf000904ce8e2800482634534002412fa2620012096d053000904ae7bc80048247165c00241118b220012085c5bf0009041e2c58004820b15e400240fd8aee001207bc001054103d6000815e81db000442540eb8002214a074c00110a1039626b800481c3000411940df8002258a06bc595000903462cc8004818f166c00240b18b1e0012054c5930009029e0008278814b00146d682691b52025464040a18002055a04fc0011099024e2d783828123003407b80aa80cf00043e8800f10a100a60148edb01ea3b42032c37b024500a600280b107e6027c002800107e60574002800100ca3b441f98e0d005203fc464807d10a900a60028e0d0162019476883f3014e00a42b08090805300141f980651da2383405380b119a2019c0498da7005202942c78c33178a04746e585b10256028409982bb018e3b64300891680cf38340498da7005204646bd810b014e049c5e28dcb0346028435b8239018e2b2c30085c9084a17a42ef806725f23f1c0c39002814f0004464807d0fb902960548ed080cb3b7c00280a5078a15dc61984d7058e00b46688e4500ca06e4004820b1d41029600283f30162027e04f80fb01f9024600082bd210500d600283e1006a16540228c95013a3822036c0050002012c6ec8f531ba6003404f8d050b32010c13c804700da31241838e3d04b20b92023c001051e22fa008c005001a0f34048828f019202942d58587014e011c250817d0021029e0068091051e012c065802d002205ec93484d909120732008c205088e418c00840a58122012c6e98dd9001a0f348c1844701010246002804b0b7e0fcc6ec830f01d5021e1f9800480df0a54858405f81460ab2013ce431c820274651402597360b1c07d8190802f4bfc1bc83aa80030014000805f0b2a10dc002800100be009c0488363004a0a2c2c683c5005a165400b8141046205640378086812300140a083b3000a009c000805f0b2a01fe00280d10121009e00280250002017c2ca8141004e01fc21b8201228101fe002802705160004012805f0b2a163413b83c50b8210dc7a092c51fde010c04380050002017c13b8027051617042ca8025086e3d047f7858d008614841e292c522820f2c00b82c503ee034c16380e501da18d4085851301d1009e002805f04ee000401285950b1a0f1421b92c5004e021c03dcbb902e64b4a013c00500be09dc000858d004a0f142ca807b004e10dc00b9211079605040ad82bf014a126c2ac807f10b647f445240a5800a000402f8595012101ee002805f04ee000401285950b1a0f1417f8195014a0dd421b82bf00f502960028001004a017c2ca82ff0123065404580e080f70294163405f804a017c00b809120560bfc98d80c100f61362048c0910009017e002805f01230a2c01281c5026a30ea02fc05f00f70014048900a80bf)) (q (ReplayFast.packedGroup 6 0xbfc8d1851c802b21e4074806f0fb1004e0028023001a007c5c9846f07650046006929700460f3c0598058801b003c002804b001a004c011801b01560f3483c8447002a013461c811b20c60044097804316f201240184015801a008c6ee83cd00960414171836b0482483c0484013801e0414005c13900130ecc002c001001e0014004802f107e008422380d3005e01c4127806b002a038c5e2813710f203a421d8295002631a430b93030056002c6464021801200bc0028447003700340118ddd079a02ac025801f00d6020489f811b05c6010c2d88371012100260028027004600e40554005801e041400480050272006a002c00500462e4c01a4005800a00a400f8021010e2e4c2364021800220fc01280708013001401480010856050c41f8071086a0092002c02f01f600bc0048005173638740108c9d0046020c7104009805e000441f8071004a2e6c0048020804b157c04f897b052a3a644f187a7051e2c4c59a842109ee039a010c02f01f6006e5cd80159e4233fc04d8f14800b003c0008071107e08e45cd801f02a610d40028933002a04cc00d815f00fa3c5200dc13b0076184c0a48fd5029900560a98b9b001100160028009804600d2002cf211e06006c67f40018896015c00283e1004600545cd8001085e388c0a5841f0896054c08c83b70abe014c010840309be0532000c015083e0014011805708960004004802d00c602e4979819501162e6c012402d869200dc01683d0806f038c198801f076a0ef4204917b00821b0c7aa808b1f060402004c00f000a03fc22580151736008c02b824f00122f1401682c701f633fc6eb8e231b5e013c3028226805b032402c4009803e112c02b8001002a00145cd86fd002e0a3c2d780230012049c5aa83d10aa612940ca808b004b03ec7304009803e112c02b8001002a00145cd86fd002e0f2c0928008802f005c2d8400980ae112c00092ff07020eaa000c0050046112c00f84370012374c05c80e100010026002800f004600241e283cb086e015c01b844b002a2e6c082801f005a0094163862d007e0b94022803d023a0c1c02e85b0804b2e6c0124045820a10dc016824f024e01145e289fc806f001400a841f00ae112c198800907960b8c01b80e300820aec022810101f6101c3294045808e022a020c023017245ea01bc2e30796049c1b98342802b00140118057001e041400f804b001a016c022808100120f2c16381a3023200dc00a806d00f618b401f804102ee156402a92870ed20a54180805101d500de002802300b6015c0d182c701a6112c0a9803700cd01162258446806f08a4493400588960ecc00780570896017c00f81050246112c05580c3000a01142298447006d017e5cd842f00bd016e22583b280af112c0ab405581a63bbc2298ef280730074004402f803e021c239401f8072007c08583b3005d014617a80ec800f01a40034049a5ca001a01dc03b000d010612d8006807f096400340398222001a011c0d7000d007e0548006803b007417f82fd1b62007c025917b2695007e020801f003a0bfc01f812105fa0f2407c8043005e00e41a480228087001c0889098807f001c1d78029005e012c083833e803f045489f401d8006007c00e4035886a017a014c0f51726050a00fc01f0792000c1b58f65173a00a4026401f8792000c8c184a7022a013400f803900531364011c1ab01b20254014401f8006007626c802e8007001c07e802701ae039400f8003011200d40218023067e01dc68b80a704b204c4107801c8047001c01380e5000600d45b480d7079e008c96f4035800e009c06b801f00f1000e003801f004e044406b8089001e00d4001803f0192032c03c80e5032a038407e83c901e500fe00380270112044401f85b101ae007c07a8143172601e461c800d06e2013201fc007004e035c0448111006a000c00f800f01ca3eec0ca80e101260f24972801d803a0b1a01ac007004e02240888112803f001c01380d7075e0224088801f01423764783815b00d1007e003802707660ebc044811106ee0dd400f85b102420282019c925119e22f46e3403181de0b1a013c09702ad009607d80311e41000e1e983cf0602000c0328074804700f4001401f800604fa007c0a7000d0026003807901ae007a003c00702aa002401980e500a10026011803f000e002413381a3004a036c3ed888d001e21ea012c023178a046401f80f5131a194c79b80851c0e043c0a940098092001c0048023038a04145e2802d004a040a011c033000e0414013826b0a8e008a013c0bd0066001c0d68117007e039436584bf00b603d40e2929b04de0c048b98027006a036c0a44051a61602f201fc3b3018200fc01940498132001a01fc05b01ca02c40e2803f1bb202d201fc0e100fd00ce02880330a420294074803f0452262403e8ed6807f01c4009883e8067014443c403181b2026c014cf091e2a0ffc6fc4007858e02bc02a8071000e00a4086818101d2094c4174029806602bc018805b005203840ab80b503aa424a014c033005202bc018807f10b60a3c2858073007d00ce05783b2800f02bc00383ab005200cc0048217041608640244007815e00c402a800700e2253c4c480df0a2e02dc19b8f8b035224ba02ac0af00a3052c0464007806202bc0e2805b01ee0144108820b21ba40bc09483b3027a) (ReplayFast.packedGroup 2 0x781050016003400280010046004400183cd079e007400380090032005441f4009803e0a3c0788b9b015a005a001c0130142153c00780130012000c011801f000e051c0964007800a004c0048141001a2dd401180e1000e056c01940078046004c001801f001e04b400280e1028a0e6404f815d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29869 : (runProg 6 (evenMask 217) (s29869,get4 s29869 0) p29869).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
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
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h56 h63 h64 h68 h76 h84 h87 h90 h93 h99 h100 h106 h107 h110 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u23 := (R u87 Z1129 87)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s29869 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4772 u12 12) u76 76) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1125,(R (R Z5315 u90 90) u100 100),Z1125,Z1125⟩,⟨Z2313,(R Z6424 u99 99),Z2313,Z2313⟩,⟨Z3415,(R Z7409 u52 52),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4874 u12 12) u76 76) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1461,(R Z5473 u107 107),Z1461,Z1461⟩,⟨(R u57 Z2525 57),(R Z6743 u68 68),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3619,(R Z7596 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z653,(R Z5008 u117 117),Z653,Z653⟩,⟨(R u106 Z1756 106),(R Z5680 u100 100),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u62 Z2789 62),(R (R Z6883 u52 52) u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3833,(R Z7810 u52 52),Z3833,Z3833⟩⟩,⟨⟨Z864,(R Z5166 u84 84),Z864,Z864⟩,⟨(R Z1975 u110 110),(R (R Z6024 u52 52) u68 68),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7016 u99 99),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R Z4287 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4794 u12 12) u76 76) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1194,(R Z5346 u90 90),Z1194,Z1194⟩,⟨(R u62 Z2356 62),Z6504,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3469,Z7483,Z3469,Z3469⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4905 u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5516 u93 93),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2602,(R Z6795 u68 68),Z2602,Z2602⟩,⟨Z3665,(R Z7692 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z690,(R Z5058 u84 84),Z690,Z690⟩,⟨Z1827,Z5730,Z1827,Z1827⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R Z6899 u52 52),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,⟨Z3875,(R Z7846 u52 52),Z3875,Z3875⟩⟩,⟨⟨Z926,(R (R Z5204 u90 90) u117 117),Z926,Z926⟩,⟨(R u56 Z2044 56),Z6120,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 Z3191 62),(R Z7093 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4443⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4820 u12 12) u76 76) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1277 121),(R (R Z5383 u90 90) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),Z6589,(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,⟨Z3524,(R Z7523 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4940 u90 90) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1644,(R (R Z5562 u93 93) u117 117),Z1644,Z1644⟩,⟨Z2644,(R (R Z6832 u68 68) u99 99),Z2644,Z2644⟩,⟨Z3735,(R Z7736 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5077 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5819 u117 117),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u57 Z2947 57),Z6931,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z3995 u12 12) u76 76) u93 93)⟩,⟨⟨Z1023,Z5236,Z1023,Z1023⟩,⟨(R u121 Z2126 121),Z6240,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3303 126),(R Z7220 u99 99),(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4643⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4842 u12 12) u76 76) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1375,(R Z5425 u93 93),Z1375,Z1375⟩,⟨Z2487,Z6672,Z2487,Z2487⟩,⟨Z3589,(R Z7564 u52 52),Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R Z4979 u100 100),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨(R u1 Z1678 1),(R Z5628 u117 117),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2729,(R (R Z6856 u68 68) u99 99),Z2729,Z2729⟩,⟨Z3786,(R (R Z7764 u28 28) u52 52),Z3786,Z3786⟩⟩,⟨⟨Z811,(R Z5119 u84 84),Z811,Z811⟩,⟨Z1945,(R Z5960 u68 68),Z1945,Z1945⟩,⟨Z3018,Z6968,Z3018,Z3018⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R Z1102 u30 30),(R Z5264 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2242,Z6316,Z2242,Z2242⟩,⟨Z3357,Z7302,Z3357,Z3357⟩,(R (R Z4749 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4778 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z5320 u90 90),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R Z2320 u61 61),Z6440,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3425,(R Z7445 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R (R Z4879 u12 12) u76 76) u117 117),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5481,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),(R Z6753 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3635,(R Z7613 u99 99),Z3635,Z3635⟩⟩,⟨⟨Z661,(R Z5023 u107 107),Z661,Z661⟩,⟨Z1767,(R Z5687 u100 100),Z1767,Z1767⟩,⟨(R u126 Z2816 126),Z6887,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3854,(R (R Z7821 u52 52) u99 99),Z3854,Z3854⟩⟩,⟨⟨Z877,(R Z5173 u84 84),Z877,Z877⟩,⟨(R u7 Z1986 7),Z6048,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3105,Z7054,Z3105,Z3105⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4800 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u56 Z1200 56),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u62 Z2368 62),Z6524,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3475,Z7496,Z3475,Z3475⟩⟩,⟨⟨(R u1 Z398 1),(R Z4910 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5528 u93 93) u100 100) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2610 u122 122),(R Z6801 u68 68),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3672,Z7708,Z3672,Z3672⟩⟩,⟨⟨(R Z701 u110 110),(R Z5062 u84 84),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1836,Z5736,Z1836,Z1836⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),Z6918,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩,Z3879⟩,⟨⟨(R Z943 u23 23),Z5211,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2052,Z6168,Z2052,Z2052⟩,⟨(R u126 Z3199 126),(R Z7153 u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4521⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4826 u12 12) u76 76) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5391 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),Z6612,(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127)⟩,⟨Z3531,(R Z7528 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u106 Z473 106),(R Z4946 u90 90),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1651,(R (R Z5573 u93 93) u117 117),Z1651,Z1651⟩,⟨Z2657,(R (R Z6839 u28 28) u68 68),Z2657,Z2657⟩,⟨Z3741,(R Z7743 u28 28),Z3741,Z3741⟩⟩,⟨⟨Z773,(R (R Z5090 u84 84) u100 100),Z773,Z773⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5828 u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2956 121),(R Z6939 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4015 u12 12) u76 76) u107 107)⟩,⟨⟨(R Z1047 u23 23),(R Z5243 u117 117),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u106 Z2171 106),(R Z6256 u28 28),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3319,Z7245,Z3319,Z3319⟩,(R (R (R Z4733 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨Z269,(R (R (R Z4847 u12 12) u76 76) u100 100),Z269,Z269⟩,⟨Z1386,Z5436,Z1386,Z1386⟩,⟨Z2498,Z6700,Z2498,Z2498⟩,⟨Z3595,(R Z7581 u99 99),Z3595,Z3595⟩⟩,⟨⟨Z615,(R Z4987 u117 117),Z615,Z615⟩,⟨(R u65 Z1703 65),(R (R Z5654 u100 100) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2740 u61 61),(R (R Z6861 u52 52) u68 68),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3803,(R Z7778 u99 99),Z3803,Z3803⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5127 u84 84) u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1950,(R Z5976 u68 68),Z1950,Z1950⟩,⟨(R u57 Z3022 57),(R Z6975 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4145 u84 84)⟩,⟨⟨Z1108,(R (R Z5281 u107 107) u117 117),Z1108,Z1108⟩,⟨Z2259,Z6348,Z2259,Z2259⟩,⟨Z3375,Z7328,Z3375,Z3375⟩,(R (R (R Z4755 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R (R Z5332 u90 90) u93 93),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2336,Z6464,Z2336,Z2336⟩,⟨Z3441,(R Z7469 u99 99),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1553,Z5489,Z1553,Z1553⟩,⟨(R Z2582 u52 52),(R (R Z6769 u28 28) u68 68),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3645,(R Z7625 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R Z676 u30 30),Z5031,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1788,(R Z5717 u107 107),Z1788,Z1788⟩,⟨(R u56 Z2826 56),(R Z6891 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3861,(R Z7827 u99 99),Z3861,Z3861⟩⟩,⟨⟨Z909,(R (R Z5194 u90 90) u93 93),Z909,Z909⟩,⟨(R u7 Z1993 7),Z6068,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3115,Z7063,Z3115,Z3115⟩,(R Z4391 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4807 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1210 87),(R (R Z5358 u90 90) u100 100),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2406,(R Z6549 u28 28),Z2406,Z2406⟩,⟨Z3503,Z7508,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4917 u84 84) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1635,(R Z5537 u93 93),Z1635,Z1635⟩,⟨Z2625,(R Z6810 u68 68),Z2625,Z2625⟩,⟨Z3691,(R Z7715 u99 99),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z707 7),(R Z5067 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1871,(R (R Z5792 u107 107) u117 117),Z1871,Z1871⟩,⟨(R u57 Z2933 57),(R Z6922 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,Z3883⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5218 u117 117),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6188,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z7179,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,(R Z4603 u107 107)⟩⟩,⟨⟨⟨Z160,(R (R Z4831 u12 12) u76 76),Z160,Z160⟩,⟨Z1358,(R Z5398 u90 90),Z1358,Z1358⟩,⟨Z2461,(R Z6632 u99 99),Z2461,Z2461⟩,⟨Z3548,Z7542,Z3548,Z3548⟩⟩,⟨⟨Z512,Z4960,Z512,Z512⟩,⟨Z1655,(R Z5590 u100 100),Z1655,Z1655⟩,⟨(R Z2663 u99 99),(R (R Z6843 u28 28) u68 68),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3760,(R (R Z7749 u28 28) u99 99),Z3760,Z3760⟩⟩,⟨⟨Z782,(R (R Z5098 u84 84) u117 117),Z782,Z782⟩,⟨Z1928,(R Z5843 u117 117),Z1928,Z1928⟩,⟨(R u121 Z2960 121),Z6948,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R (R Z4035 u12 12) u76 76) u117 117)⟩,⟨⟨Z1077,(R Z5252 u100 100),Z1077,Z1077⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6272,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3326,Z7261,Z3326,Z3326⟩,(R (R Z4738 u12 12) u76 76)⟩⟩,⟨⟨⟨Z292,(R (R Z4853 u12 12) u76 76),Z292,Z292⟩,⟨Z1391,(R Z5446 u100 100),Z1391,Z1391⟩,⟨(R Z2504 u110 110),(R Z6713 u68 68),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3609,(R Z7588 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z625,(R Z4995 u100 100),Z625,Z625⟩,⟨Z1718,(R Z5658 u100 100),Z1718,Z1718⟩,⟨Z2772,(R (R (R Z6867 u52 52) u68 68) u99 99),Z2772,Z2772⟩,⟨Z3809,Z7791,Z3809,Z3809⟩⟩,⟨⟨(R u65 Z843 65),(R Z5140 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1956,(R (R Z5992 u28 28) u68 68),Z1956,Z1956⟩,⟨(R u57 Z3032 57),Z6981,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4255 u90 90)⟩,⟨⟨Z1114,(R Z5288 u117 117),Z1114,Z1114⟩,⟨(R Z2267 u12 12),(R Z6364 u28 28),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3382,Z7338,Z3382,Z3382⟩,(R (R (R Z4760 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5341 u90 90),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R Z2345 u110 110),Z6484,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3447,Z7476,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u63 Z1566 63),(R Z5510 u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2589,(R Z6788 u68 68),Z2589,Z2589⟩,⟨Z3656,Z7639,Z3656,Z3656⟩⟩,⟨⟨Z683,Z5040,Z683,Z683⟩,⟨Z1820,Z5725,Z1820,Z1820⟩,⟨(R u63 (R u56 Z2833 56) 63),Z6895,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,⟨Z3866,Z7837,Z3866,Z3866⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5199 u90 90) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2030,Z6100,Z2030,Z2030⟩,⟨(R Z3119 u122 122),Z7074,(R Z3119 u122 122),(R Z3119 u122 122)⟩,Z4427⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4815 u12 12) u76 76) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u57 Z1242 57),(R Z5367 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u63 Z2417 63),Z6572,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3517,Z7517,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z424 65),Z4930,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1640,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1640,Z1640⟩,⟨(R Z2635 u52 52),(R (R Z6816 u52 52) u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3725,(R Z7725 u52 52),Z3725,Z3725⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5073 u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1893,(R Z5805 u107 107),Z1893,Z1893⟩,⟨(R u57 Z2940 57),Z6926,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z3977 u12 12) u76 76) u84 84)⟩,⟨⟨Z982,(R Z5227 u93 93),Z982,Z982⟩,⟨(R u57 Z2099 57),Z6212,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7211,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,Z4625⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4836 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1369,(R (R Z5419 u93 93) u100 100),Z1369,Z1369⟩,⟨(R Z2475 u64 64),(R Z6652 u99 99),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3568,(R Z7555 u52 52),Z3568,Z3568⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z4971 u93 93),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨Z1659,Z5602,Z1659,Z1659⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R Z6849 u68 68) u99 99),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3776,(R Z7754 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R (R Z5110 u84 84) u93 93),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨Z1935,Z5918,Z1935,Z1935⟩,⟨(R (R u121 Z2964 121) u122 122),Z6955,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,Z4071⟩,⟨⟨Z1088,Z5260,Z1088,Z1088⟩,⟨Z2198,Z6292,Z2198,Z2198⟩,⟨Z3351,Z7293,Z3351,Z3351⟩,(R (R Z4744 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R (R Z4869 u12 12) u76 76) u107 107),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5456,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2512 57),(R Z6728 u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3614,(R Z7592 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),Z5004,(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R u106 Z1743 106),(R (R Z5674 u100 100) u107 107),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u62 Z2781 62),(R (R Z6876 u52 52) u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3828,(R Z7800 u99 99),Z3828,Z3828⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5144 u84 84) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1966,(R Z6008 u68 68),Z1966,Z1966⟩,⟨(R u121 Z3048 121),Z6989,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4271 u90 90)⟩,⟨⟨Z1119,(R Z5294 u117 117),Z1119,Z1119⟩,⟨Z2297,(R Z6409 u28 28),Z2297,Z2297⟩,⟨Z3388,(R (R Z7381 u52 52) u99 99),Z3388,Z3388⟩,(R (R (R (R Z4764 u12 12) u76 76) u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4775 u12 12) u76 76) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1126,(R Z5316 u90 90),Z1126,Z1126⟩,⟨(R Z2316 u61 61),Z6428,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3417,(R Z7413 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4876 u12 12) u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5474 u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2535 121),(R (R Z6746 u52 52) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3620,(R Z7605 u99 99),Z3620,Z3620⟩⟩,⟨⟨Z654,Z5010,Z654,Z654⟩,⟨Z1757,(R Z5681 u100 100),Z1757,Z1757⟩,⟨(R u62 Z2790 62),Z6884,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3835,(R Z7815 u52 52),Z3835,Z3835⟩⟩,⟨⟨Z866,(R (R Z5168 u84 84) u117 117),Z866,Z866⟩,⟨(R Z1976 u110 110),(R Z6028 u68 68),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7022,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R (R Z4795 u12 12) u76 76) u90 90) u117 117),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u56 Z1195 56),(R Z5347 u90 90),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u62 Z2358 62),(R Z6508 u99 99),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3470,(R Z7486 u52 52),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z392 1),(R Z4906 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1606,(R (R Z5517 u93 93) u117 117),Z1606,Z1606⟩,⟨Z2605,(R (R Z6796 u28 28) u68 68),Z2605,Z2605⟩,⟨Z3668,(R (R Z7695 u28 28) u52 52),Z3668,Z3668⟩⟩,⟨⟨Z692,(R (R Z5059 u84 84) u93 93),Z692,Z692⟩,⟨Z1829,Z5732,Z1829,Z1829⟩,⟨(R u56 Z2881 56),Z6900,(R u56 Z2881 56),(R u56 Z2881 56)⟩,⟨Z3876,(R Z7849 u52 52),Z3876,Z3876⟩⟩,⟨⟨(R Z938 u23 23),(R Z5208 u93 93),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u56 Z2047 56),Z6124,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z7097 u28 28),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩,(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4821 u12 12) u76 76) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5384 u90 90) u107 107),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),Z6592,(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z3527,(R (R Z7524 u28 28) u99 99),Z3527,Z3527⟩⟩,⟨⟨Z440,(R Z4941 u90 90),Z440,Z440⟩,⟨Z1646,(R Z5564 u93 93),Z1646,Z1646⟩,⟨Z2646,(R Z6834 u68 68),Z2646,Z2646⟩,⟨Z3737,(R Z7740 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z5821,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6932,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R Z3999 u12 12) u76 76)⟩,⟨⟨Z1032,(R Z5238 u107 107),Z1032,Z1032⟩,⟨(R u121 Z2128 121),Z6244,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3306 126),(R Z7238 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4659 u117 117)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4843 u12 12) u76 76) u100 100),Z247,Z247⟩,⟨Z1376,(R (R Z5427 u93 93) u117 117),Z1376,Z1376⟩,⟨Z2488,Z6677,Z2488,Z2488⟩,⟨Z3591,(R Z7566 u52 52),Z3591,Z3591⟩⟩,⟨⟨Z599,(R Z4982 u107 107),Z599,Z599⟩,⟨(R u65 Z1692 65),Z5630,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2732,(R Z6858 u68 68),Z2732,Z2732⟩,⟨Z3787,(R Z7767 u28 28),Z3787,Z3787⟩⟩,⟨⟨(R u1 Z814 1),(R Z5120 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1947,(R Z5964 u68 68),Z1947,Z1947⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6969 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4129 u84 84)⟩,⟨⟨Z1103,(R Z5278 u107 107),Z1103,Z1103⟩,⟨Z2247,(R Z6324 u99 99),Z2247,Z2247⟩,⟨Z3359,Z7303,Z3359,Z3359⟩,(R (R (R Z4751 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4779 u12 12) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5321 u90 90),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R Z2321 u61 61),Z6448,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3427,(R (R Z7446 u28 28) u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4881 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u126 Z1541 126),Z5482,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2548 121),(R (R Z6757 u68 68) u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3641,(R Z7614 u99 99),Z3641,Z3641⟩⟩,⟨⟨Z663,(R (R Z5025 u107 107) u117 117),Z663,Z663⟩,⟨Z1771,(R Z5688 u100 100),Z1771,Z1771⟩,⟨(R u126 Z2818 126),Z6888,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3858,(R Z7823 u99 99),Z3858,Z3858⟩⟩,⟨⟨Z879,(R (R Z5174 u84 84) u117 117),Z879,Z879⟩,⟨(R u7 Z1987 7),Z6052,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3106,(R Z7058 u28 28),Z3106,Z3106⟩,(R (R Z4375 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4801 u12 12) u76 76) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u56 Z1201 56),(R (R Z5355 u90 90) u100 100),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2401,(R Z6525 u52 52),Z2401,Z2401⟩,⟨Z3498,Z7497,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z401 1),(R Z4914 u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5534 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2611 u122 122),(R Z6802 u68 68),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3675,Z7709,Z3675,Z3675⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z5064 u84 84) u107 107),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1839 u52 52),(R Z5739 u117 117),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R u56 Z2902 56) u64 64),Z6919,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩,Z3880⟩,⟨⟨(R u87 Z956 87),Z5214,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z6172,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨(R u126 Z3201 126),Z7163,(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4827 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1312 u28 28),(R (R Z5393 u90 90) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2454,Z6616,Z2454,Z2454⟩,⟨Z3534,(R (R Z7529 u28 28) u52 52),Z3534,Z3534⟩⟩,⟨⟨(R u106 Z484 106),Z4955,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1652,(R (R Z5577 u93 93) u117 117),Z1652,Z1652⟩,⟨(R Z2660 u99 99),(R (R Z6840 u28 28) u68 68),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3752,(R Z7744 u28 28),Z3752,Z3752⟩⟩,⟨⟨Z774,(R Z5091 u84 84),Z774,Z774⟩,⟨Z1924,(R Z5833 u117 117),Z1924,Z1924⟩,⟨(R u121 Z2957 121),Z6940,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4017 u12 12) u76 76)⟩,⟨⟨(R Z1049 u23 23),Z5245,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u106 Z2177 106),Z6260,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3320,(R Z7252 u28 28),Z3320,Z3320⟩,(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨Z270,(R (R (R Z4850 u12 12) u76 76) u107 107),Z270,Z270⟩,⟨Z1388,(R Z5439 u117 117),Z1388,Z1388⟩,⟨Z2500,Z6705,Z2500,Z2500⟩,⟨Z3596,Z7583,Z3596,Z3596⟩⟩,⟨⟨Z620,(R Z4991 u100 100),Z620,Z620⟩,⟨(R u65 Z1704 65),(R Z5655 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2741 u61 61),(R (R Z6864 u68 68) u99 99),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3805,(R Z7779 u99 99),Z3805,Z3805⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1951,(R Z5980 u68 68),Z1951,Z1951⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6976,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4147 u84 84)⟩,⟨⟨Z1109,Z5285,Z1109,Z1109⟩,⟨(R (R Z2264 u12 12) u42 42),Z6352,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3376,Z7335,Z3376,Z3376⟩,(R (R (R (R Z4756 u12 12) u76 76) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4786 u12 12) u76 76) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R (R Z5333 u90 90) u93 93),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2339,(R Z6468 u99 99),Z2339,Z2339⟩,⟨Z3443,(R Z7470 u99 99),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4887 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1554,(R Z5490 u117 117),Z1554,Z1554⟩,⟨(R Z2584 u52 52),(R (R Z6777 u52 52) u68 68),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3647,(R Z7630 u52 52),Z3647,Z3647⟩⟩,⟨⟨(R Z677 u30 30),(R Z5032 u117 117),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1790,(R Z5718 u107 107),Z1790,Z1790⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6892,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,⟨Z3862,(R (R Z7828 u52 52) u99 99),Z3862,Z3862⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5195 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),(R Z6076 u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3116,Z7064,Z3116,Z3116⟩,(R Z4397 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4809 u12 12) u76 76) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R Z5364 u90 90) u107 107),(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,⟨(R u63 Z2407 63),(R Z6552 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3505,(R Z7512 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z418 65),(R Z4921 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1637,(R (R Z5538 u93 93) u117 117),Z1637,Z1637⟩,⟨Z2629,(R (R Z6811 u68 68) u99 99),Z2629,Z2629⟩,⟨Z3696,(R (R Z7716 u52 52) u99 99),Z3696,Z3696⟩⟩,⟨⟨(R u7 Z710 7),(R Z5068 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1879,(R Z5794 u107 107),Z1879,Z1879⟩,⟨(R u57 Z2935 57),Z6923,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z3884⟩,⟨⟨Z971,(R Z5222 u93 93),Z971,Z971⟩,⟨(R (R (R (R Z2081 u72 72) u100 100) u103 103) u120 120),Z6192,(R (R (R (R Z2081 u72 72) u100 100) u103 103) u120 120),(R (R (R (R Z2081 u72 72) u100 100) u103 103) u120 120)⟩,⟨(R u63 Z3229 63),Z7185,(R u63 Z3229 63),(R u63 Z3229 63)⟩,(R (R Z4607 u107 107) u117 117)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4832 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1363 u28 28),(R Z5401 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2463,(R Z6636 u99 99),Z2463,Z2463⟩,⟨Z3563,(R Z7547 u99 99),Z3563,Z3563⟩⟩,⟨⟨(R Z514 u12 12),(R Z4962 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1656,(R Z5592 u100 100),Z1656,Z1656⟩,⟨(R Z2664 u99 99),(R (R Z6844 u28 28) u68 68),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3762,(R (R Z7750 u28 28) u99 99),Z3762,Z3762⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5104 u84 84) u93 93),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1929,(R Z5858 u117 117),Z1929,Z1929⟩,⟨(R u121 Z2961 121),(R Z6949 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4041 u12 12) u76 76)⟩,⟨⟨Z1079,(R Z5253 u100 100),Z1079,Z1079⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6276,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3333,Z7262,Z3333,Z3333⟩,(R (R (R Z4739 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨Z293,(R (R (R Z4855 u12 12) u76 76) u117 117),Z293,Z293⟩,⟨Z1392,(R Z5447 u100 100),Z1392,Z1392⟩,⟨(R Z2506 u110 110),(R Z6715 u68 68),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3610,(R Z7589 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z632,(R Z4997 u100 100),Z632,Z632⟩,⟨Z1724,(R (R Z5659 u100 100) u117 117),Z1724,Z1724⟩,⟨(R u62 (R u56 Z2774 56) 62),(R (R Z6872 u52 52) u68 68),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3823,(R Z7794 u52 52),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z845 65),(R Z5141 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1957,(R Z5996 u68 68),Z1957,Z1957⟩,⟨(R u57 Z3033 57),(R Z6982 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4259 u90 90) u93 93)⟩,⟨⟨Z1115,Z5290,Z1115,Z1115⟩,⟨(R u106 Z2280 106),Z6400,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3384,(R Z7343 u28 28),Z3384,Z3384⟩,(R (R (R Z4761 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4791 u12 12) u76 76) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R Z5343 u90 90) u107 107),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R Z2346 u110 110),Z6492,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3451,Z7479,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4896 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u63 Z1569 63),(R Z5513 u93 93),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2592,(R Z6789 u68 68),Z2592,Z2592⟩,⟨Z3658,(R Z7688 u28 28),Z3658,Z3658⟩⟩,⟨⟨Z684,(R Z5043 u117 117),Z684,Z684⟩,⟨Z1822,Z5726,Z1822,Z1822⟩,⟨(R u63 Z2836 63),Z6896,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3868,(R Z7838 u52 52),Z3868,Z3868⟩⟩,⟨⟨(R Z915 u90 90),(R Z5200 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u56 Z2036 56),Z6104,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R Z3120 u122 122),(R Z7075 u99 99),(R Z3120 u122 122),(R Z3120 u122 122)⟩,(R Z4435 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z4817 u12 12) u76 76) u93 93) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 Z1245 57),(R Z5368 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u63 Z2418 63),(R Z6576 u99 99),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3519,Z7518,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z427 65),Z4931,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1641,(R Z5559 u93 93),Z1641,Z1641⟩,⟨(R Z2638 u52 52),(R (R Z6827 u52 52) u68 68),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3729,Z7727,Z3729,Z3729⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1894,(R (R Z5807 u107 107) u117 117),Z1894,Z1894⟩,⟨(R u57 Z2941 57),Z6927,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5228 u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6216,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7213 u52 52),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,Z4627⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4838 u12 12) u76 76) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1372,(R Z5420 u93 93),Z1372,Z1372⟩,⟨(R Z2478 u64 64),Z6656,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3570,Z7557,Z3570,Z3570⟩⟩,⟨⟨(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R Z4972 u93 93),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z541 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R u1 Z1663 1),Z5603,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6851 u68 68),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3778,(R Z7759 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1936,Z5942,Z1936,Z1936⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6957 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4105 u117 117)⟩,⟨⟨(R Z1098 u30 30),Z5261,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2207,Z6300,Z2207,Z2207⟩,⟨Z3352,(R Z7297 u28 28),Z3352,Z3352⟩,(R (R Z4745 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R (R Z4870 u12 12) u76 76) u107 107),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5457,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2515 57),(R (R Z6729 u52 52) u68 68),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3615,(R Z7593 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5005,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1744,(R (R Z5675 u100 100) u107 107),Z1744,Z1744⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6878 u68 68),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3829,(R (R Z7801 u52 52) u99 99),Z3829,Z3829⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5158 u84 84) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1969,(R Z6012 u68 68),Z1969,Z1969⟩,⟨(R u121 Z3059 121),(R Z6996 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨Z1121,(R Z5299 u117 117),Z1121,Z1121⟩,⟨Z2306,(R Z6412 u28 28),Z2306,Z2306⟩,⟨Z3390,Z7389,Z3390,Z3390⟩,(R (R (R Z4766 u12 12) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4776 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1127,(R (R Z5318 u90 90) u107 107),Z1127,Z1127⟩,⟨(R Z2318 u61 61),Z6432,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3422,(R Z7421 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4877 u12 12) u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5476 u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),(R Z6750 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3632,Z7608,Z3632,Z3632⟩⟩,⟨⟨Z657,(R Z5021 u107 107),Z657,Z657⟩,⟨(R u106 Z1758 106),(R Z5682 u100 100),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u62 Z2792 62),Z6885,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3837,(R Z7818 u99 99),Z3837,Z3837⟩⟩,⟨⟨Z873,(R Z5170 u84 84),Z873,Z873⟩,⟨(R u7 Z1981 7),Z6032,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7024,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,(R (R Z4299 u90 90) u117 117)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4797 u12 12) u76 76) u90 90),Z35,Z35⟩,⟨(R u56 Z1197 56),(R (R Z5348 u90 90) u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u62 Z2362 62),Z6512,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3471,(R Z7491 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z395 1),(R Z4908 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1614,(R (R Z5521 u93 93) u100 100),Z1614,Z1614⟩,⟨(R Z2607 u122 122),(R Z6798 u68 68),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3670,(R Z7705 u99 99),Z3670,Z3670⟩⟩,⟨⟨Z695,(R Z5060 u84 84),Z695,Z695⟩,⟨Z1831,Z5733,Z1831,Z1831⟩,⟨(R u56 Z2888 56),Z6905,(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨Z3877,(R Z7851 u52 52),Z3877,Z3877⟩⟩,⟨⟨(R Z940 u23 23),Z5209,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2048,Z6128,Z2048,Z2048⟩,⟨(R u126 Z3195 126),(R Z7105 u52 52),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4477 u100 100) u107 107)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1296,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1296,Z1296⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),Z6600,(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3528,(R Z7526 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R Z461 u12 12),(R Z4944 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1649,(R Z5566 u93 93),Z1649,Z1649⟩,⟨Z2648,(R Z6835 u68 68),Z2648,Z2648⟩,⟨Z3738,(R (R Z7741 u28 28) u99 99),Z3738,Z3738⟩⟩,⟨⟨Z758,(R (R Z5080 u84 84) u90 90),Z758,Z758⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),(R Z5824 u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2954 121),(R Z6936 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4001 u12 12) u76 76) u100 100)⟩,⟨⟨(R Z1044 u23 23),Z5239,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u106 Z2164 106),Z6248,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3317,(R Z7241 u99 99),Z3317,Z3317⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨Z267,(R (R (R Z4844 u12 12) u76 76) u100 100),Z267,Z267⟩,⟨Z1379,(R Z5431 u100 100),Z1379,Z1379⟩,⟨Z2489,Z6680,Z2489,Z2489⟩,⟨Z3593,(R Z7568 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z605,Z4985,Z605,Z605⟩,⟨(R u65 Z1694 65),Z5632,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2735,(R Z6859 u68 68),Z2735,Z2735⟩,⟨Z3789,(R (R Z7768 u28 28) u52 52),Z3789,Z3789⟩⟩,⟨⟨(R u1 Z817 1),(R Z5121 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1948,(R Z5968 u68 68),Z1948,Z1948⟩,⟨(R u57 Z3020 57),(R Z6972 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4131 u84 84)⟩,⟨⟨Z1105,(R Z5279 u107 107),Z1105,Z1105⟩,⟨Z2248,Z6328,Z2248,Z2248⟩,⟨Z3372,Z7316,Z3372,Z3372⟩,(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4780 u12 12) u76 76) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R (R Z5323 u90 90) u117 117),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2332,Z6452,Z2332,Z2332⟩,⟨Z3428,(R Z7448 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4883 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u126 Z1542 126),(R Z5484 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2560,(R (R Z6762 u52 52) u68 68),Z2560,Z2560⟩,⟨Z3642,Z7623,Z3642,Z3642⟩⟩,⟨⟨Z665,Z5029,Z665,Z665⟩,⟨Z1773,(R (R Z5689 u100 100) u117 117),Z1773,Z1773⟩,⟨(R (R Z2821 u117 117) u120 120),Z6889,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3859,(R Z7824 u99 99),Z3859,Z3859⟩⟩,⟨⟨Z882,(R (R Z5183 u84 84) u117 117),Z882,Z882⟩,⟨(R u7 Z1990 7),Z6056,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3107,Z7060,Z3107,Z3107⟩,(R Z4379 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4804 u12 12) u76 76) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u56 Z1202 56),(R (R Z5356 u90 90) u100 100),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2402,Z6532,Z2402,Z2402⟩,⟨Z3500,(R Z7499 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R u1 Z404 1),(R Z4915 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1633,(R Z5535 u93 93),Z1633,Z1633⟩,⟨(R Z2612 u122 122),(R (R Z6804 u52 52) u68 68),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3677,(R Z7713 u99 99),Z3677,Z3677⟩⟩,⟨⟨(R Z703 u110 110),(R Z5065 u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1842 u52 52),(R Z5743 u117 117),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z6920,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩,Z3881⟩,⟨⟨Z958,Z5215,Z958,Z958⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z6180,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R u126 Z3203 126),(R Z7165 u52 52),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4829 u12 12) u76 76) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5395 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2456,Z6620,Z2456,Z2456⟩,⟨Z3545,Z7535,Z3545,Z3545⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4958,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1653,(R Z5587 u100 100),Z1653,Z1653⟩,⟨Z2661,(R (R (R Z6841 u28 28) u68 68) u99 99),Z2661,Z2661⟩,⟨Z3756,(R Z7745 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R Z779 u12 12),(R Z5094 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1925,Z5838,Z1925,Z1925⟩,⟨(R u121 Z2958 121),Z6941,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4019 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5247 u100 100),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6264,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3321,(R Z7256 u28 28),Z3321,Z3321⟩,(R (R Z4736 u12 12) u76 76)⟩⟩,⟨⟨⟨Z290,(R (R Z4851 u12 12) u76 76),Z290,Z290⟩,⟨Z1389,(R Z5443 u100 100),Z1389,Z1389⟩,⟨(R Z2501 u110 110),Z6708,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3606,Z7584,Z3606,Z3606⟩⟩,⟨⟨Z621,(R (R Z4993 u100 100) u107 107),Z621,Z621⟩,⟨Z1712,(R Z5656 u100 100),Z1712,Z1712⟩,⟨(R Z2743 u61 61),(R (R Z6865 u68 68) u99 99),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3806,Z7787,Z3806,Z3806⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5134 u84 84) u100 100) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1953,(R Z5984 u68 68),Z1953,Z1953⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6978,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4191 u90 90)⟩,⟨⟨Z1112,Z5286,Z1112,Z1112⟩,⟨(R (R Z2265 u12 12) u42 42),Z6356,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3378,(R Z7336 u99 99),Z3378,Z3378⟩,(R (R (R Z4757 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z4787 u12 12) u76 76) u90 90) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R Z2342 u110 110),Z6472,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3445,(R (R Z7472 u52 52) u99 99),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u63 Z1557 63),(R Z5495 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2585,(R (R Z6783 u28 28) u68 68),Z2585,Z2585⟩,⟨Z3649,(R Z7632 u52 52),Z3649,Z3649⟩⟩,⟨⟨Z679,Z5036,Z679,Z679⟩,⟨Z1791,(R Z5720 u107 107),Z1791,Z1791⟩,⟨(R u56 Z2828 56),Z6893,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3863,(R (R Z7830 u52 52) u99 99),Z3863,Z3863⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5196 u90 90) u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),Z6080,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3117,Z7068,Z3117,Z3117⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4813 u12 12) u76 76) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1235,(R Z5365 u90 90),Z1235,Z1235⟩,⟨(R u63 Z2413 63),(R Z6560 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3506,(R Z7515 u99 99),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z421 65),Z4926,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1638,(R (R Z5552 u93 93) u107 107),Z1638,Z1638⟩,⟨Z2632,(R Z6813 u68 68),Z2632,Z2632⟩,⟨Z3716,Z7723,Z3716,Z3716⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5069 u84 84) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1885,(R (R Z5798 u107 107) u117 117),Z1885,Z1885⟩,⟨(R u57 Z2936 57),Z6924,(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z3885⟩,⟨⟨Z973,(R (R Z5223 u93 93) u100 100),Z973,Z973⟩,⟨Z2083,Z6200,Z2083,Z2083⟩,⟨(R u63 Z3230 63),Z7202,(R u63 Z3230 63),(R u63 Z3230 63)⟩,Z4621⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4833 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1364 u28 28),(R (R Z5404 u90 90) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2469,(R Z6640 u99 99),Z2469,Z2469⟩,⟨Z3564,(R Z7548 u99 99),Z3564,Z3564⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4967 u93 93) u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1657,(R Z5599 u107 107),Z1657,Z1657⟩,⟨(R Z2665 u99 99),(R (R Z6845 u28 28) u68 68),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3763,(R (R (R Z7752 u28 28) u52 52) u99 99),Z3763,Z3763⟩⟩,⟨⟨Z800,(R (R Z5107 u84 84) u93 93),Z800,Z800⟩,⟨Z1931,(R Z5874 u68 68),Z1931,Z1931⟩,⟨(R u121 Z2962 121),Z6953,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4059 u90 90)⟩,⟨⟨Z1082,(R (R Z5254 u100 100) u117 117),Z1082,Z1082⟩,⟨Z2194,Z6284,Z2194,Z2194⟩,⟨Z3335,Z7284,Z3335,Z3335⟩,(R (R (R Z4742 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4857 u12 12) u76 76),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1393,(R (R Z5450 u100 100) u117 117),Z1393,Z1393⟩,⟨Z2507,(R Z6716 u68 68),Z2507,Z2507⟩,⟨Z3611,(R (R Z7590 u28 28) u99 99),Z3611,Z3611⟩⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R (R Z4998 u100 100) u117 117),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R Z1734 u42 42),(R (R Z5672 u100 100) u107 107),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u62 Z2777 62),(R Z6874 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3826,(R Z7798 u99 99),Z3826,Z3826⟩⟩,⟨⟨(R u65 Z847 65),(R Z5142 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1962,(R Z6000 u68 68),Z1962,Z1962⟩,⟨(R u57 Z3034 57),Z6986,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4263 u90 90)⟩,⟨⟨Z1116,Z5292,Z1116,Z1116⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6404,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3385,(R Z7354 u28 28),Z3385,Z3385⟩,(R (R (R Z4762 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4792 u12 12) u76 76) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1182,(R Z5344 u90 90),Z1182,Z1182⟩,⟨Z2347,(R Z6496 u28 28),Z2347,Z2347⟩,⟨Z3455,Z7480,Z3455,Z3455⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1574 u23 23),(R Z5514 u93 93),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2598,(R Z6790 u68 68),Z2598,Z2598⟩,⟨Z3661,(R Z7689 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z686,(R Z5047 u117 117),Z686,Z686⟩,⟨Z1823,Z5727,Z1823,Z1823⟩,⟨(R u63 Z2839 63),Z6897,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3873,Z7843,Z3873,Z3873⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5201 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2041,Z6108,Z2041,Z2041⟩,⟨(R Z3123 u122 122),Z7077,(R Z3123 u122 122),(R Z3123 u122 122)⟩,Z4437⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4818 u12 12) u76 76) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u57 Z1248 57),(R (R Z5369 u90 90) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u63 Z2420 63),Z6580,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3521,(R Z7520 u52 52),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z428 65),(R Z4933 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1642,(R Z5560 u93 93),Z1642,Z1642⟩,⟨Z2640,(R (R Z6829 u28 28) u68 68),Z2640,Z2640⟩,⟨Z3732,(R Z7730 u52 52),Z3732,Z3732⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5075 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1897,(R (R Z5812 u107 107) u117 117),Z1897,Z1897⟩,⟨(R u57 Z2945 57),Z6928,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z3983 u12 12) u76 76)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5229 u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6224,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7216,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,(R Z4633 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R (R Z4840 u12 12) u76 76) u100 100) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1373,(R Z5423 u93 93),Z1373,Z1373⟩,⟨(R Z2480 u64 64),Z6660,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3572,Z7558,Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z4973 u93 93),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u1 Z1666 1),(R Z5604 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z6852 u68 68),(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3780,(R Z7760 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u79 79),(R Z5116 u84 84),(R (R (R Z809 u72 72) u76 76) u79 79),(R (R (R Z809 u72 72) u76 76) u79 79)⟩,⟨Z1937,Z5950,Z1937,Z1937⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6961 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4107 u117 117)⟩,⟨⟨(R Z1100 u30 30),Z5262,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2210,Z6304,Z2210,Z2210⟩,⟨Z3353,Z7299,Z3353,Z3353⟩,(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R (R Z4871 u12 12) u76 76) u107 107),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5458,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z2518 57),(R Z6732 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3616,(R Z7594 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),Z5006,(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R u106 Z1746 106),(R (R (R Z5676 u100 100) u107 107) u117 117),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z6879 u52 52) u68 68),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3830,Z7808,Z3830,Z3830⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5160 u84 84) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1971 u110 110),(R Z6016 u68 68),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3071,(R Z6998 u28 28),Z3071,Z3071⟩,(R Z4283 u90 90)⟩,⟨⟨Z1123,(R Z5303 u117 117),Z1123,Z1123⟩,⟨Z2308,Z6416,Z2308,Z2308⟩,⟨Z3412,(R Z7393 u52 52),Z3412,Z3412⟩,(R (R (R Z4768 u12 12) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4777 u12 12) u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1128,(R Z5319 u90 90),Z1128,Z1128⟩,⟨(R Z2319 u61 61),Z6436,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3424,(R Z7444 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4878 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5477 u107 107) u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),(R Z6751 u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,Z7609,Z3633,Z3633⟩⟩,⟨⟨Z659,(R Z5022 u107 107),Z659,Z659⟩,⟨(R Z1761 u100 100),(R (R Z5683 u100 100) u117 117),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 Z2815 126),Z6886,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3840,(R Z7820 u99 99),Z3840,Z3840⟩⟩,⟨⟨Z875,(R Z5172 u84 84),Z875,Z875⟩,⟨(R u7 Z1984 7),Z6036,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3102,Z7026,Z3102,Z3102⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4799 u12 12) u76 76) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1199,(R (R Z5352 u90 90) u100 100),Z1199,Z1199⟩,⟨(R u62 Z2364 62),Z6516,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3472,(R Z7494 u99 99),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4909 u84 84) u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5523 u93 93) u100 100) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2608 u122 122),(R (R Z6799 u68 68) u99 99),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3671,Z7707,Z3671,Z3671⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z5061 u84 84) u100 100),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1833,(R Z5734 u117 117),Z1833,Z1833⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z6911,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,Z3878⟩,⟨⟨(R Z942 u23 23),(R Z5210 u100 100),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u56 Z2049 56),Z6136,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u126 Z3197 126),(R Z7132 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4479 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5390 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R Z6604 u99 99),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127)⟩,⟨Z3530,(R Z7527 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z4945 u90 90),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1650,(R (R Z5568 u93 93) u117 117),Z1650,Z1650⟩,⟨Z2652,(R (R Z6837 u52 52) u68 68),Z2652,Z2652⟩,⟨Z3739,(R Z7742 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z762,(R (R Z5081 u84 84) u90 90),Z762,Z762⟩,⟨(R (R Z1922 u69 69) u117 117),Z5826,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2955 121),Z6938,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4003 u12 12) u76 76) u100 100)⟩,⟨⟨(R Z1046 u23 23),Z5241,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u106 Z2166 106),Z6252,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3318,Z7244,Z3318,Z3318⟩,(R Z4715 u117 117)⟩⟩,⟨⟨⟨Z268,(R (R (R (R Z4845 u12 12) u76 76) u100 100) u117 117),Z268,Z268⟩,⟨Z1384,Z5435,Z1384,Z1384⟩,⟨Z2497,Z6688,Z2497,Z2497⟩,⟨Z3594,(R Z7578 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z609,Z4986,Z609,Z609⟩,⟨(R u65 Z1695 65),(R Z5639 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2738,(R Z6860 u68 68),Z2738,Z2738⟩,⟨Z3801,(R Z7777 u99 99),Z3801,Z3801⟩⟩,⟨⟨(R u1 Z823 1),(R Z5125 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1949,(R Z5972 u68 68),Z1949,Z1949⟩,⟨(R u57 Z3021 57),Z6973,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4139 u84 84)⟩,⟨⟨Z1106,(R Z5280 u107 107),Z1106,Z1106⟩,⟨Z2250,Z6340,Z2250,Z2250⟩,⟨Z3373,(R Z7322 u28 28),Z3373,Z3373⟩,(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4782 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R (R (R Z5331 u90 90) u93 93) u107 107),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2334,Z6460,Z2334,Z2334⟩,⟨Z3430,(R Z7466 u52 52),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4884 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 Z1546 126),Z5488,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2581 u52 52),(R Z6764 u68 68),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3644,Z7624,Z3644,Z3644⟩⟩,⟨⟨Z670,Z5030,Z670,Z670⟩,⟨Z1787,(R (R Z5698 u100 100) u117 117),Z1787,Z1787⟩,⟨Z2825,Z6890,Z2825,Z2825⟩,⟨Z3860,(R (R Z7825 u52 52) u99 99),Z3860,Z3860⟩⟩,⟨⟨Z897,(R Z5193 u90 90),Z897,Z897⟩,⟨(R u7 Z1992 7),Z6060,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3114,(R Z7061 u99 99),Z3114,Z3114⟩,(R (R Z4387 u93 93) u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4806 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1203 u23 23),(R (R Z5357 u90 90) u100 100),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u63 Z2404 63),(R Z6536 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3501,(R Z7502 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z405 1),(R Z4916 u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1634,(R Z5536 u93 93),Z1634,Z1634⟩,⟨Z2613,(R (R Z6808 u28 28) u68 68),Z2613,Z2613⟩,⟨Z3689,(R Z7714 u99 99),Z3689,Z3689⟩⟩,⟨⟨(R Z704 u110 110),(R Z5066 u84 84),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1844 u52 52),(R Z5790 u107 107),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),Z6921,(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩,Z3882⟩,⟨⟨(R u87 Z961 87),Z5216,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R (R (R (R Z2079 u72 72) u100 100) u103 103) u120 120),Z6184,(R (R (R (R Z2079 u72 72) u100 100) u103 103) u120 120),(R (R (R (R Z2079 u72 72) u100 100) u103 103) u120 120)⟩,⟨(R u126 Z3208 126),(R Z7170 u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4599 u107 107)⟩⟩,⟨⟨⟨Z157,(R (R Z4830 u12 12) u76 76),Z157,Z157⟩,⟨Z1341,(R Z5397 u90 90),Z1341,Z1341⟩,⟨Z2459,Z6628,Z2459,Z2459⟩,⟨Z3546,(R Z7539 u99 99),Z3546,Z3546⟩⟩,⟨⟨Z509,Z4959,Z509,Z509⟩,⟨Z1654,(R (R Z5589 u100 100) u107 107),Z1654,Z1654⟩,⟨(R Z2662 u99 99),(R (R Z6842 u28 28) u68 68),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3759,(R (R Z7746 u28 28) u52 52),Z3759,Z3759⟩⟩,⟨⟨(R Z780 u12 12),(R Z5095 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1926,(R Z5839 u117 117),Z1926,Z1926⟩,⟨(R u121 Z2959 121),Z6942,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨Z1076,(R (R Z5249 u100 100) u107 107),Z1076,Z1076⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z6268 u99 99),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3322,(R Z7258 u99 99),Z3322,Z3322⟩,(R (R (R Z4737 u12 12) u76 76) u93 93)⟩⟩,⟨⟨⟨Z291,(R (R Z4852 u12 12) u76 76),Z291,Z291⟩,⟨Z1390,(R (R Z5445 u100 100) u107 107),Z1390,Z1390⟩,⟨(R Z2503 u110 110),(R Z6712 u52 52),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3608,(R Z7586 u52 52),Z3608,Z3608⟩⟩,⟨⟨Z623,(R Z4994 u100 100),Z623,Z623⟩,⟨Z1715,(R Z5657 u100 100),Z1715,Z1715⟩,⟨(R Z2744 u61 61),(R (R Z6866 u68 68) u99 99),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3808,(R Z7789 u52 52),Z3808,Z3808⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5136 u84 84) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1954,(R Z5988 u68 68),Z1954,Z1954⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6979,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,Z4203⟩,⟨⟨Z1113,Z5287,Z1113,Z1113⟩,⟨(R (R Z2266 u12 12) u42 42),Z6360,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3380,Z7337,Z3380,Z3380⟩,(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4788 u12 12) u76 76) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R Z5340 u90 90) u100 100),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R Z2344 u110 110),Z6476,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3446,Z7475,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4892 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u63 Z1560 63),(R (R Z5509 u93 93) u100 100),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2586 u52 52),(R (R Z6786 u68 68) u99 99),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3651,(R Z7633 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z680,(R Z5038 u117 117),Z680,Z680⟩,⟨Z1819,(R (R Z5721 u107 107) u117 117),Z1819,Z1819⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z6894 u99 99),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,⟨Z3864,Z7834,Z3864,Z3864⟩⟩,⟨⟨(R Z913 u84 84),(R Z5197 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1997 7),Z6092,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3118 u122 122),(R Z7072 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z4814 u12 12) u76 76) u93 93) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 Z1239 57),(R Z5366 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u63 Z2415 63),(R Z6568 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3512,Z7516,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z422 65),Z4929,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1639,(R (R Z5553 u93 93) u107 107),Z1639,Z1639⟩,⟨(R Z2634 u52 52),(R Z6814 u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3722,Z7724,Z3722,Z3722⟩⟩,⟨⟨(R u7 Z714 7),(R Z5071 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1888,(R (R Z5803 u107 107) u117 117),Z1888,Z1888⟩,⟨(R u57 Z2939 57),(R Z6925 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3886⟩,⟨⟨Z976,(R Z5224 u93 93),Z976,Z976⟩,⟨(R u57 Z2095 57),(R Z6208 u99 99),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 Z3231 63),Z7204,(R u63 Z3231 63),(R u63 Z3231 63)⟩,Z4623⟩⟩,⟨⟨⟨Z164,(R (R (R Z4834 u12 12) u76 76) u117 117),Z164,Z164⟩,⟨Z1368,(R (R Z5413 u90 90) u117 117),Z1368,Z1368⟩,⟨Z2472,(R Z6644 u99 99),Z2472,Z2472⟩,⟨Z3566,(R (R Z7550 u52 52) u99 99),Z3566,Z3566⟩⟩,⟨⟨Z519,(R Z4968 u93 93),Z519,Z519⟩,⟨Z1658,Z5600,Z1658,Z1658⟩,⟨Z2694,(R (R (R Z6846 u28 28) u52 52) u68 68),Z2694,Z2694⟩,⟨Z3775,(R (R Z7753 u28 28) u99 99),Z3775,Z3775⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u79 79),(R (R Z5108 u84 84) u93 93),(R (R (R Z805 u72 72) u76 76) u79 79),(R (R (R Z805 u72 72) u76 76) u79 79)⟩,⟨Z1933,Z5890,Z1933,Z1933⟩,⟨(R u121 Z2963 121),Z6954,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4067 u93 93)⟩,⟨⟨Z1083,(R Z5259 u107 107),Z1083,Z1083⟩,⟨Z2196,(R Z6288 u52 52),Z2196,Z2196⟩,⟨Z3341,(R Z7290 u52 52),Z3341,Z3341⟩,(R (R Z4743 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R (R Z4868 u12 12) u76 76) u107 107),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1427,(R Z5455 u107 107),Z1427,Z1427⟩,⟨(R u57 Z2509 57),(R Z6725 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,(R Z7591 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5003 u107 107),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1735,(R (R Z5673 u100 100) u107 107),Z1735,Z1735⟩,⟨(R u62 Z2780 62),(R Z6875 u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3827,(R Z7799 u99 99),Z3827,Z3827⟩⟩,⟨⟨(R u65 Z851 65),(R Z5143 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1963,(R (R Z6004 u68 68) u99 99),Z1963,Z1963⟩,⟨(R u121 Z3046 121),Z6988,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4267 u90 90) u100 100)⟩,⟨⟨Z1118,Z5293,Z1118,Z1118⟩,⟨Z2295,Z6408,Z2295,Z2295⟩,⟨Z3386,Z7367,Z3386,Z3386⟩,(R (R (R Z4763 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z4793 u12 12) u76 76) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1193,(R Z5345 u90 90),Z1193,Z1193⟩,⟨(R u62 Z2351 62),Z6500,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3458,(R Z7481 u52 52),Z3458,Z3458⟩⟩,⟨⟨Z387,(R Z4904 u84 84),Z387,Z387⟩,⟨(R u87 Z1584 87),(R Z5515 u93 93),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2599,(R (R Z6791 u52 52) u68 68),Z2599,Z2599⟩,⟨Z3663,(R (R Z7690 u28 28) u99 99),Z3663,Z3663⟩⟩,⟨⟨Z689,(R (R Z5057 u84 84) u90 90),Z689,Z689⟩,⟨Z1825,(R Z5728 u117 117),Z1825,Z1825⟩,⟨(R u63 Z2842 63),Z6898,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3874,(R Z7844 u52 52),Z3874,Z3874⟩⟩,⟨⟨Z917,(R Z5203 u90 90),Z917,Z917⟩,⟨(R u56 Z2042 56),Z6112,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7078,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4439⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4819 u12 12) u76 76) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 Z1276 121),(R (R Z5382 u90 90) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2423,Z6584,Z2423,Z2423⟩,⟨Z3522,(R Z7522 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z430 65),(R Z4939 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1643,(R Z5561 u93 93),Z1643,Z1643⟩,⟨Z2643,(R Z6831 u68 68),Z2643,Z2643⟩,⟨Z3733,(R Z7732 u52 52),Z3733,Z3733⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1902,Z5817,Z1902,Z1902⟩,⟨(R u57 Z2946 57),Z6929,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z3993 u12 12) u76 76) u93 93)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R (R Z5231 u93 93) u117 117),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6232,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 Z3302 126),(R Z7217 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z4635 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4841 u12 12) u76 76) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1374,(R Z5424 u93 93),Z1374,Z1374⟩,⟨Z2485,Z6664,Z2485,Z2485⟩,⟨Z3575,(R Z7559 u52 52),Z3575,Z3575⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R Z4975 u93 93) u117 117),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107),(R (R (R (R Z544 u67 67) u76 76) u79 79) u107 107)⟩,⟨(R u1 Z1672 1),Z5626,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2722,(R (R Z6854 u52 52) u68 68),Z2722,Z2722⟩,⟨Z3783,(R (R Z7761 u28 28) u52 52),Z3783,Z3783⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R Z5118 u84 84) u107 107),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1939,(R Z5956 u68 68),Z1939,Z1939⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6967,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4125 u84 84) u90 90)⟩,⟨⟨(R Z1101 u30 30),Z5263,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2212,Z6308,Z2212,Z2212⟩,⟨Z3355,(R Z7300 u99 99),Z3355,Z3355⟩,(R (R (R Z4747 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R (R (R Z4872 u12 12) u76 76) u107 107) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1458,(R Z5460 u117 117),Z1458,Z1458⟩,⟨(R u57 Z2522 57),(R Z6733 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3617,(R (R Z7595 u28 28) u52 52),Z3617,Z3617⟩⟩,⟨⟨Z652,Z5007,Z652,Z652⟩,⟨(R u106 Z1755 106),(R (R Z5678 u100 100) u107 107),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R Z6881 u52 52) u68 68),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3832,Z7809,Z3832,Z3832⟩⟩,⟨⟨Z859,(R Z5165 u84 84),Z859,Z859⟩,⟨(R Z1974 u110 110),(R Z6020 u68 68),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7003,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R Z4285 u90 90)⟩,⟨⟨Z1124,(R Z5308 u117 117),Z1124,Z1124⟩,⟨Z2310,Z6420,Z2310,Z2310⟩,⟨Z3413,Z7407,Z3413,Z3413⟩,(R (R Z4771 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29869 ok29869)
