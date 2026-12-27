import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s38063 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8486313005409049673752) (lf 999900283486847014) (lf 90117)) (node (lf 125906229502117) (lf 8412724202890844700724) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291179273090748661770) (lf 9150666047623862812768) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056403) (lf 134704670769240) (lf 2056403) (lf 2056403))) (node (node (lf 81000834017446539126980612) (lf 7527046286976412385308) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 1080990361923141686) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 1130496974353940492) (lf 14698569875) (lf 14698569875)) (node (lf 3260685) (lf 7010510420318724866056) (lf 3260685) (lf 3260685))) (node (node (lf 1237015) (lf 8486511165991677591580) (lf 1237015) (lf 1237015)) (node (lf 134152768102578) (lf 8412697187890150195264) (lf 134152768102578) (lf 134152768102578)) (node (lf 1826911) (lf 1130507970409906202) (lf 1826911) (lf 1826911)) (node (lf 3293515) (lf 76972793528332) (lf 3293515) (lf 3293515))) (node (node (lf 1286298) (lf 1008900881645305900) (lf 1286298) (lf 1286298)) (node (lf 106115624272048) (lf 8412724216084984234060) (lf 106115624272048) (lf 106115624272048)) (node (lf 66528037642341) (lf 1130514568553513002) (lf 66528037642341) (lf 66528037642341)) (node (lf 12885426187) (lf 6493992586751244533782) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 1204359) (lf 9150449835259330035736) (lf 972881985465417790) (lf 1204359)) (node (lf 11208532105) (lf 864793387331960886) (lf 11208532105) (lf 11208532105)) (node (lf 5167939596) (lf 9150666050922397696102) (lf 5167939596) (lf 5167939596)) (node (lf 2023655) (lf 828739306377019400) (lf 2023655) (lf 2023655))) (node (node (lf 647185) (lf 9150395794262824747036) (lf 647185) (lf 647185)) (node (lf 12819226795) (lf 1035930175722291258) (lf 12819226795) (lf 12819226795)) (node (lf 14967054487) (lf 137999044263956) (lf 14967054487) (lf 14967054487)) (node (lf 3293463) (lf 7231979435594699227144) (lf 3293463) (lf 3293463))) (node (node (lf 48929945346057) (lf 810742494550982700) (lf 48929945346057) (lf 48929945346057)) (node (lf 136901614280857) (lf 12885770304) (lf 136901614280857) (lf 136901614280857)) (node (lf 6510280736) (lf 134703328296992) (lf 6510280736) (lf 6510280736)) (node (lf 3219847) (lf 792716001010696212) (lf 3219847) (lf 3219847))) (node (node (lf 12819095707) (lf 98960878780468) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 136353133035596) (lf 1613893) (lf 1613893)) (node (lf 15906676941) (lf 134701986414640) (lf 15906676941) (lf 15906676941)) (node (lf 1008922873824018516) (lf 855768595756744730) (lf 1008922873824018516) (lf 1008922873824018516)))) (node (node (node (lf 4630814725) (lf 8265096191712208519192) (lf 7969876249829001691198) (lf 4630814725)) (node (lf 58827026571307) (lf 125351037042742) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731143) (lf 1130493675550572552) (lf 7449731143) (lf 7449731143)) (node (lf 2056429) (lf 972852292208459784) (lf 2056429) (lf 2056429))) (node (node (lf 927837191354318982) (lf 102265050841116) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 132503030849709) (lf 1008908578226700346) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769417) (lf 138002265882644) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162407) (lf 675616911396077580) (lf 3162407) (lf 3162407))) (node (node (lf 32437539397651) (lf 94565113970732) (lf 32437539397651) (lf 32437539397651)) (node (lf 1126004372998078634) (lf 1026940568519524424) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 57181383442500) (lf 1130500274499485732) (lf 57181383442500) (lf 57181383442500)) (node (lf 10201653272) (lf 118753161642004) (lf 10201653272) (lf 10201653272))) (node (node (lf 87046201075363972919820304) (lf 864790089333997620) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1026937276964839618) (lf 8855473099850629562452) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131957436039342) (lf 138004682702958) (lf 131957436039342) (lf 131957436039342)) (node (lf 1117018060974129252) (lf 96761721258016) (lf 1117018060974129252) (lf 1117018060974129252)))) (node (node (node (lf 9739988966106397196292) (lf 1026904285038542872) (lf 972888577166475338) (lf 9739988966106397196292)) (node (lf 24741897609229) (lf 1080980466318344246) (lf 24741897609229) (lf 24741897609229)) (node (lf 123159128408208) (lf 1103500665089097736) (lf 123159128408208) (lf 123159128408208)) (node (lf 3227907) (lf 792708304429383688) (lf 3227907) (lf 3227907))) (node (node (lf 1812111379) (lf 1116978477548503068) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 1080969471201968192) (lf 3959857203) (lf 3959857203)) (node (lf 1117015867454554264) (lf 1103489670912180246) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3244351) (lf 6051207673089068548108) (lf 3244351) (lf 3244351))) (node (node (lf 120409073868947) (lf 1035922479140896812) (lf 120409073868947) (lf 120409073868947)) (node (lf 105565935583406) (lf 126450951569480) (lf 105565935583406) (lf 105565935583406)) (node (lf 65428391780391) (lf 1130511269750145062) (lf 65428391780391) (lf 65428391780391)) (node (lf 1116991672695062580) (lf 107756837699604) (lf 1116991672695062580) (lf 1116991672695062580))) (node (node (lf 29140078338083) (lf 8412634130898297126964) (lf 29140078338083) (lf 29140078338083)) (node (lf 57730333745223) (lf 8855473103149164445786) (lf 57730333745223) (lf 57730333745223)) (node (lf 974931) (lf 138001863475268) (lf 974931) (lf 974931)) (node (lf 702645111867277336) (lf 6979895328) (lf 702645111867277336) (lf 702645111867277336))))) (node (node (node (node (lf 548871) (lf 918817891968008216) (lf 882796793409601574) (lf 548871)) (node (lf 30239724199971) (lf 123157382692916) (lf 30239724199971) (lf 30239724199971)) (node (lf 120410416455883) (lf 8855473108646722584676) (lf 120410416455883) (lf 120410416455883)) (node (lf 1728691) (lf 138003608305758) (lf 1728691) (lf 1728691))) (node (node (lf 112711552868493) (lf 774704904928591900) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449485359) (lf 1117024657037197366) (lf 7449485359) (lf 7449485359)) (node (lf 48933972254741) (lf 138001058463756) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244303) (lf 747672311913824264) (lf 3244303) (lf 3244303))) (node (node (lf 10256632915856673923078) (lf 8486529180390187106332) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 34638307680279) (lf 8486511185782886891584) (lf 34638307680279) (lf 34638307680279)) (node (lf 1576312102422429726) (lf 1130514567479771162) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3277145) (lf 765688909446594572) (lf 3277145) (lf 3277145))) (node (node (lf 1302559) (lf 1026915280154820652) (lf 1302559) (lf 1302559)) (node (lf 140750441873584) (lf 123158993305676) (lf 140750441873584) (lf 140750441873584)) (node (lf 13282196226605860044900) (lf 1130534359763107882) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 119855827861576) (lf 6494019608349008805910) (lf 119855827861576) (lf 119855827861576)))) (node (node (node (lf 1597587) (lf 1008889885857742872) (lf 972885284000301124) (lf 1597587)) (node (lf 12416589989) (lf 1035930175722176566) (lf 12416589989) (lf 12416589989)) (node (lf 112713566560397) (lf 16107044970) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121139304) (lf 7969624018563054534664) (lf 8121139304) (lf 8121139304))) (node (node (lf 647215) (lf 954848888547098652) (lf 647215) (lf 647215)) (node (lf 16040583343) (lf 12482838586) (lf 16040583343) (lf 16040583343)) (node (lf 122060287918230) (lf 134701314785300) (lf 122060287918230) (lf 122060287918230)) (node (lf 3244315) (lf 882780298453483528) (lf 3244315) (lf 3244315))) (node (node (lf 48930482233353) (lf 8043591158634331406380) (lf 48930482233353) (lf 48930482233353)) (node (lf 16711622809) (lf 1026932871938015304) (lf 16711622809) (lf 16711622809)) (node (lf 140752589668568) (lf 134703730999328) (lf 140752589668568) (lf 140752589668568)) (node (lf 126452897726475) (lf 82470351585300) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 14966841503) (lf 1035926877187260468) (lf 14966841503) (lf 14966841503)) (node (lf 55531042054213) (lf 8412724220483030745172) (lf 55531042054213) (lf 55531042054213)) (node (lf 1957999) (lf 134703329247300) (lf 1957999) (lf 1957999)) (node (lf 14228185172) (lf 828753601236353050) (lf 14228185172) (lf 14228185172)))) (node (node (node (lf 11074117765) (lf 8855392002071987912728) (lf 1071961172301643838) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 136347495497782) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1958095) (lf 1103478674856214536) (lf 1958095) (lf 1958095)) (node (lf 140754267570412) (lf 6124994647185017716744) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 3288473613) (lf 8412580074508629049372) (lf 3288473613) (lf 3288473613)) (node (lf 12953460909) (lf 125356808634426) (lf 12953460909) (lf 12953460909)) (node (lf 12691792317210304249880) (lf 16442523668) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3309863) (lf 747674506507747340) (lf 3309863) (lf 3309863))) (node (node (lf 50031738707987) (lf 7084387488397454164012) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227823600260169882) (lf 14630469704) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 125909316706469) (lf 137999715713060) (lf 125909316706469) (lf 125909316706469)) (node (lf 1035913685262712860) (lf 792723697592205332) (lf 1035913685262712860) (lf 1035913685262712860))) (node (node (lf 2885984291) (lf 918833285130944564) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172895966150788) (lf 14227947604) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856913457) (lf 1130514569895690302) (lf 62129856913457) (lf 62129856913457)) (node (lf 1117019160485757030) (lf 12348604448) (lf 1117019160485757030) (lf 1117019160485757030)))) (node (node (node (lf 9740205143287027277830) (lf 8855473066865280729112) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 24741830492172) (lf 1117012562409111606) (lf 24741830492172) (lf 24741830492172)) (node (lf 131956429389968) (lf 134699302060040) (lf 131956429389968) (lf 131956429389968)) (node (lf 3293443) (lf 74771488571400) (lf 3293443) (lf 3293443))) (node (node (lf 14161207443) (lf 9150503880653881835548) (lf 14161207443) (lf 14161207443)) (node (lf 12148170915) (lf 8412634137495366893632) (lf 12148170915) (lf 12148170915)) (node (lf 50033349713947) (lf 1130514567211335702) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195205) (lf 675616914617319436) (lf 3195205) (lf 3195205))) (node (node (lf 981886983818403986) (lf 11543314476) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105015844126878) (lf 131948912394312) (lf 105015844126878) (lf 105015844126878)) (node (lf 135255904018658) (lf 1130522264866586662) (lf 135255904018658) (lf 135255904018658)) (node (lf 102258474139655) (lf 122052099489812) (lf 102258474139655) (lf 102258474139655))) (node (node (lf 11611185315) (lf 112162266251316) (lf 11611185315) (lf 11611185315)) (node (lf 48933166948361) (lf 14630600794) (lf 48933166948361) (lf 48933166948361)) (node (lf 679987) (lf 138003205521478) (lf 679987) (lf 679987)) (node (lf 7084324427007554584600) (lf 792723701350400036) (lf 7084324427007554584600) (lf 7084324427007554584600))))) (node (node (node (node (lf 286739) (lf 10200989720) (lf 855785095679164458) (lf 286739)) (node (lf 10847144912193109417990) (lf 125356405981236) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 119860593524939) (lf 1117018059967381604) (lf 119860593524939) (lf 119860593524939)) (node (lf 2007253) (lf 630578715964833800) (lf 2007253) (lf 2007253))) (node (node (lf 112711552966797) (lf 810733698457960476) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243495) (lf 7527136375461634375738) (lf 4228243495) (lf 4228243495)) (node (lf 48384216432660) (lf 137998105100300) (lf 48384216432660) (lf 48384216432660)) (node (lf 3178773) (lf 7231916385199915925512) (lf 3178773) (lf 3178773))) (node (node (lf 10671546515) (lf 1035913683316555804) (lf 10671546515) (lf 10671546515)) (node (lf 65425170161687) (lf 1026926275271098432) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101321423) (lf 1130534358689366042) (lf 15101321423) (lf 15101321423)) (node (lf 3228009) (lf 101164465848332) (lf 3228009) (lf 3228009))) (node (node (lf 6375612447) (lf 126455380754476) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 125358016593996) (lf 5033746499) (lf 5033746499)) (node (lf 61030076604459) (lf 1103489672657010736) (lf 61030076604459) (lf 61030076604459)) (node (lf 131950455947336) (lf 882787995034877974) (lf 131950455947336) (lf 131950455947336)))) (node (node (node (lf 872488965) (lf 1080947480969412632) (lf 130854232637510) (lf 872488965)) (node (lf 101166882275492) (lf 105557948629046) (lf 101166882275492) (lf 101166882275492)) (node (lf 15906480269) (lf 1130480481410842632) (lf 15906480269) (lf 15906480269)) (node (lf 141303956054201) (lf 693629111150739464) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1433745) (lf 85769020948508) (lf 1433745) (lf 1433745)) (node (lf 35737416605713) (lf 8265096210403906191418) (lf 35737416605713) (lf 35737416605713)) (node (lf 135254830104726) (lf 138000520839188) (lf 135254830104726) (lf 135254830104726)) (node (lf 3178785) (lf 882780300735184904) (lf 3178785) (lf 3178785))) (node (node (lf 119309428007063) (lf 9150395803058917769260) (lf 119309428007063) (lf 119309428007063)) (node (lf 34638576115739) (lf 13690830920) (lf 34638576115739) (lf 34638576115739)) (node (lf 7181492323) (lf 138003608223776) (lf 7181492323) (lf 7181492323)) (node (lf 981868290710913048) (lf 882790193923571732) (lf 981868290710913048) (lf 981868290710913048))) (node (node (lf 53328528777241) (lf 7084387492795500675124) (lf 53328528777241) (lf 53328528777241)) (node (lf 97926681115941660810297348) (lf 9150593983432754987092) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129856897103) (lf 138002266783818) (lf 62129856897103) (lf 62129856897103)) (node (lf 1026943869403299936) (lf 972862187813519386) (lf 1026943869403299936) (lf 1026943869403299936)))) (node (node (node (lf 73735) (lf 9150566928849641881624) (lf 1071964470836248644) (lf 73735)) (node (lf 837765199746654370) (lf 1035940071326974006) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 15101190349) (lf 1103486371437723656) (lf 15101190349) (lf 15101190349)) (node (lf 17248952545) (lf 675614715594063880) (lf 17248952545) (lf 17248952545))) (node (node (lf 9731940489) (lf 105563585773596) (lf 9731940489) (lf 9731940489)) (node (lf 132503030833297) (lf 1116994970223198266) (lf 132503030833297) (lf 132503030833297)) (node (lf 14564368537) (lf 137998775877654) (lf 14564368537) (lf 14564368537)) (node (lf 3244331) (lf 855760899175251980) (lf 3244331) (lf 3244331))) (node (node (lf 85232590957989897410068490) (lf 102266124582956) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576148527) (lf 1080987063388209224) (lf 34638576148527) (lf 34638576148527)) (node (lf 9003074083391570215076) (lf 137999715991588) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 10469212171) (lf 792726996127137812) (lf 10469212171) (lf 10469212171))) (node (node (lf 11476967587) (lf 1026919677798449204) (lf 11476967587) (lf 11476967587)) (node (lf 12027628456416746422278) (lf 8412724223781565628506) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7584153648) (lf 138001460822078) (lf 7584153648) (lf 7584153648)) (node (lf 16644104312) (lf 12348882976) (lf 16644104312) (lf 16644104312)))) (node (node (node (lf 352267) (lf 10201415704) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 123152416636982) (lf 97318390243469) (lf 97318390243469)) (node (lf 1745107) (lf 137998104690700) (lf 1745107) (lf 1745107)) (node (lf 3211529) (lf 74773770272776) (lf 3211529) (lf 3211529))) (node (node (lf 46732801122323) (lf 954848890023739420) (lf 46732801122323) (lf 46732801122323)) (node (lf 837768498751226002) (lf 112163071557696) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122610245066907) (lf 137998776467478) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211591) (lf 7231817308207136849932) (lf 3211591) (lf 3211591))) (node (node (lf 18143888236557) (lf 8486457131592242069548) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362584112) (lf 16107044936) (lf 4362584112) (lf 4362584112)) (node (lf 135255904018598) (lf 1103512761730449446) (lf 135255904018598) (lf 135255904018598)) (node (lf 442379) (lf 122052770775060) (lf 442379) (lf 442379))) (node (node (lf 125906229436579) (lf 954862084163272756) (lf 125906229436579) (lf 125906229436579)) (node (lf 50033081294923) (lf 8486529217773582450784) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007267) (lf 134706147213382) (lf 2007267) (lf 2007267)) (node (lf 774702705905336344) (lf 7010528451209908797478) (lf 774702705905336344) (lf 774702705905336344))))) (node (node (node (node (lf 1106053) (lf 7822284261949826400280) (lf 8781505956480817807402) (lf 1106053)) (node (lf 15503581351) (lf 12080463924) (lf 15503581351) (lf 15503581351)) (node (lf 42336231399437) (lf 136354743648356) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147447) (lf 6051162634893771505672) (lf 8121147447) (lf 8121147447))) (node (node (lf 918828892453707908) (lf 8264952078723155656732) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879702695) (lf 105565599039546) (lf 11879702695) (lf 11879702695)) (node (lf 134154714497220) (lf 134699570495500) (lf 134154714497220) (lf 134154714497220)) (node (lf 3162391) (lf 855785093397463048) (lf 3162391) (lf 3162391))) (node (node (lf 13745439023113) (lf 10469851164) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288703129) (lf 8855473088855513284672) (lf 106115288703129) (lf 106115288703129)) (node (lf 1008928926708908190) (lf 138000520839200) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3285391) (lf 76972793839628) (lf 3285391) (lf 3285391))) (node (node (lf 4228112407) (lf 9150666019036560490540) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 1117004865827848268) (lf 15235326147) (lf 15235326147)) (node (lf 58830449360938) (lf 1130514568956166192) (lf 58830449360938) (lf 58830449360938)) (node (lf 1026932874287022156) (lf 972859989864153110) (lf 1026932874287022156) (lf 1026932874287022156)))) (node (node (node (lf 1409392645) (lf 8265060162915189489688) (lf 118759604682840) (lf 1409392645)) (node (lf 101166882259080) (lf 112155286896694) (lf 101166882259080) (lf 101166882259080)) (node (lf 5302214727) (lf 1130485978969063432) (lf 5302214727) (lf 5302214727)) (node (lf 1153058410180837560) (lf 101164196724744) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1695879) (lf 8043618171436002656284) (lf 1695879) (lf 1695879)) (node (lf 91882494649641645491191824) (lf 116560715481146) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332287332377) (lf 138001460477972) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178789) (lf 74773770584072) (lf 3178789) (lf 3178789))) (node (node (lf 118759605084310) (lf 954857684640120876) (lf 118759605084310) (lf 118759605084310)) (node (lf 34088820228122) (lf 116555346772040) (lf 34088820228122) (lf 34088820228122)) (node (lf 15504007363) (lf 1130494776941264932) (lf 15504007363) (lf 15504007363)) (node (lf 1080947482513244184) (lf 104457765650452) (lf 1080947482513244184) (lf 1080947482513244184))) (node (node (lf 53330676293657) (lf 8412553066105004310580) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377247941) (lf 8855464092651374805076) (lf 125908377247941) (lf 125908377247941)) (node (lf 132507192058031) (lf 138003608961118) (lf 132507192058031) (lf 132507192058031)) (node (lf 1117015860944044043) (lf 91264163037216) (lf 1117015860944044043) (lf 1117015860944044043)))) (node (node (node (lf 1122439) (lf 8855446045267516456984) (lf 1071964470836527172) (lf 1122439)) (node (lf 102266259726498) (lf 981901273039798326) (lf 102266259726498) (lf 102266259726498)) (node (lf 15101173905) (lf 134699301781512) (lf 15101173905) (lf 15101173905)) (node (lf 3162371) (lf 693629114103578632) (lf 3162371) (lf 3162371))) (node (node (lf 1187977) (lf 1026906483658915868) (lf 1187977) (lf 1187977)) (node (lf 132504104607889) (lf 954868679756546112) (lf 132504104607889) (lf 132504104607889)) (node (lf 136904298930389) (lf 1130500273559961622) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211569) (lf 972854491231715340) (lf 3211569) (lf 3211569))) (node (node (lf 102814874558611) (lf 9150449846254446313516) (lf 102814874558611) (lf 102814874558611)) (node (lf 11732412989545260630046) (lf 125351439925320) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 61029942616135) (lf 134702523793446) (lf 61029942616135) (lf 61029942616135)) (node (lf 918833285130780683) (lf 104465953177620) (lf 918833285130780683) (lf 918833285130780683))) (node (node (lf 12013887651) (lf 1116991671688036404) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106338197510) (lf 1026940568922259546) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175177905) (lf 1103500669115629636) (lf 16175177905) (lf 16175177905)) (node (lf 702645109585575960) (lf 104460584468512) (lf 702645109585575960) (lf 702645109585575960)))) (node (node (node (lf 42333143932933) (lf 6641602571436743295004) (lf 42333143932933) (lf 42333143932933)) (node (lf 1062946280693907620) (lf 125351439925302) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1794259) (lf 1103472078054785036) (lf 1794259) (lf 1794259)) (node (lf 3326217) (lf 7453223270889304653832) (lf 3326217) (lf 3326217))) (node (node (lf 46732801187861) (lf 8486484144393913319452) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557179412) (lf 8486457142587358347328) (lf 3557179412) (lf 3557179412)) (node (lf 1126021967331868826) (lf 1130494776270176282) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3342663) (lf 855760899175350284) (lf 3342663) (lf 3342663))) (node (node (lf 17594132414476) (lf 981879283881033772) (lf 17594132414476) (lf 17594132414476)) (node (lf 106115691389105) (lf 954875278302806092) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731273498697) (lf 138001058709546) (lf 57731273498697) (lf 57731273498697)) (node (lf 105562176831552) (lf 82468069965846) (lf 105562176831552) (lf 105562176831552))) (node (node (lf 12148056197) (lf 8412697181293080428596) (lf 12148056197) (lf 12148056197)) (node (lf 58829174300739) (lf 1035951066711900256) (lf 58829174300739) (lf 58829174300739)) (node (lf 2023651) (lf 134703731245130) (lf 2023651) (lf 2023651)) (node (lf 7527082313574408159256) (lf 882806693175001126) (lf 7527082313574408159256) (lf 7527082313574408159256)))))) (node (node (node (node (node (lf 155653) (lf 9150395792063801491480) (lf 101166210678822) (lf 155653)) (node (lf 125905692565637) (lf 8486511179185817124916) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385855918090) (lf 131956428636256) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056371) (lf 138003205652568) (lf 2056371) (lf 2056371))) (node (node (lf 81000834017453136398098442) (lf 7822194192156302082076) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288719403) (lf 15435874358) (lf 3288719403) (lf 3288719403)) (node (lf 1744981) (lf 1103478675124649996) (lf 1744981) (lf 1744981)) (node (lf 3293453) (lf 7231871349203642138632) (lf 3293453) (lf 3293453))) (node (node (lf 84022336846697872777953286) (lf 1008892085552283676) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 134152566751396) (lf 981890278997311552) (lf 134152566751396) (lf 134152566751396)) (node (lf 53332690034767) (lf 1130511268944838682) (lf 53332690034767) (lf 53332690034767)) (node (lf 3342667) (lf 738667311682322444) (lf 3342667) (lf 3342667))) (node (node (lf 10537353356) (lf 9150593961442522431532) (lf 10537353356) (lf 10537353356)) (node (lf 1153027620231119024) (lf 8486511192379956658252) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 62129454227529) (lf 1130522265135022122) (lf 62129454227529) (lf 62129454227529)) (node (lf 112159246352456) (lf 828753600967917590) (lf 112159246352456) (lf 112159246352456)))) (node (node (node (lf 1335431) (lf 105563317338136) (lf 104465953521726) (lf 1335431)) (node (lf 12416589991) (lf 102259413696566) (lf 12416589991) (lf 12416589991)) (node (lf 13758980293) (lf 131956831289446) (lf 13758980293) (lf 13758980293)) (node (lf 2039929) (lf 7231754255613330292744) (lf 2039929) (lf 2039929))) (node (node (lf 385031) (lf 98966515908636) (lf 385031) (lf 385031)) (node (lf 16040452267) (lf 102261695512634) (lf 16040452267) (lf 16040452267)) (node (lf 16577667223) (lf 16844587028) (lf 16577667223) (lf 16577667223)) (node (lf 3326231) (lf 855758700689211400) (lf 3326231) (lf 3326231))) (node (node (lf 18143619751945) (lf 810742495758942252) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526425) (lf 9150666030031676768320) (lf 12953526425) (lf 12953526425)) (node (lf 15101321433) (lf 138001863180320) (lf 15101321433) (lf 15101321433)) (node (lf 83571943604235) (lf 101165136265236) (lf 83571943604235) (lf 83571943604235))) (node (node (lf 14966579355) (lf 918833285130797108) (lf 14966579355) (lf 14966579355)) (node (lf 42336097181763) (lf 981901274113589332) (lf 42336097181763) (lf 42336097181763)) (node (lf 15906676909) (lf 138000521297968) (lf 15906676909) (lf 15906676909)) (node (lf 1026937272333533268) (lf 882790193923620890) (lf 1026937272333533268) (lf 1026937272333533268)))) (node (node (node (lf 9463472261) (lf 8412670144302153367576) (lf 882809987549134910) (lf 9463472261)) (node (lf 58827831877675) (lf 126450682888246) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449862223) (lf 1103473177297993736) (lf 7449862223) (lf 7449862223)) (node (lf 2105589) (lf 999873890375335944) (lf 2105589) (lf 2105589))) (node (node (lf 1187857) (lf 864776895194464284) (lf 1187857) (lf 1187857)) (node (lf 12953460911) (lf 123157785346106) (lf 12953460911) (lf 12953460911)) (node (lf 53332287234073) (lf 134704670638100) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211559) (lf 693631310173995020) (lf 3211559) (lf 3211559))) (node (node (lf 50029725442067) (lf 1080958476085542956) (lf 50029725442067) (lf 50029725442067)) (node (lf 1126004372998078618) (lf 1035947767908483144) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 57181383442468) (lf 138001058660388) (lf 57181383442468) (lf 57181383442468)) (node (lf 864776894657298439) (lf 122052099178516) (lf 864776894657298439) (lf 864776894657298439))) (node (node (lf 87046201075363972919787536) (lf 864790091615698996) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 954875284410613892) (lf 9150621005030519259220) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1080995317645164718) (lf 1103489673596534846) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 15301640199) (lf 96764002959392) (lf 15301640199) (lf 15301640199)))) (node (node (node (lf 79791760533807327459983364) (lf 8855464059666025971736) (lf 999917871512141912) (lf 79791760533807327459983364)) (node (lf 26941055082509) (lf 1117009263874179126) (lf 26941055082509) (lf 26941055082509)) (node (lf 131955221430416) (lf 1130522262853320712) (lf 131955221430416) (lf 131955221430416)) (node (lf 3252619) (lf 101164196823048) (lf 3252619) (lf 3252619))) (node (node (lf 1812127763) (lf 10469572636) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 1116998268757803072) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 1130511268676403222) (lf 1794139) (lf 1794139)) (node (lf 3277119) (lf 6272568601973985820684) (lf 3277119) (lf 3277119))) (node (node (lf 837756402579759250) (lf 94565114118188) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105565935583390) (lf 1080990361923141704) (lf 105565935583390) (lf 105565935583390)) (node (lf 61029808136231) (lf 134701315047462) (lf 61029808136231) (lf 61029808136231)) (node (lf 1116991671687872523) (lf 107759119400980) (lf 1116991671687872523) (lf 1116991671687872523))) (node (node (lf 55528894341157) (lf 8486421107193269551156) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964745) (lf 126458467762266) (lf 48933166964745) (lf 48933166964745)) (node (lf 974899) (lf 1130534361507938372) (lf 974899) (lf 974899)) (node (lf 8855139800492854706200) (lf 130849266532384) (lf 8855139800492854706200) (lf 8855139800492854706200))))) (node (node (node (node (lf 155659) (lf 954846689523843096) (lf 91266445000742) (lf 155659)) (node (lf 10846928735012479320070) (lf 8486529193584326639668) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410282221763) (lf 9150621013826612281444) (lf 120410282221763) (lf 120410282221763)) (node (lf 9224480056518695862450) (lf 1130534363252768862) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 95118293049477) (lf 8855211860285916020764) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154468903) (lf 16107044918) (lf 3154468903) (lf 3154468903)) (node (lf 48384216547396) (lf 1130507969470382092) (lf 48384216547396) (lf 48384216547396)) (node (lf 3260687) (lf 6494019600652427411464) (lf 3260687) (lf 3260687))) (node (node (lf 10256632915856606773254) (lf 1026906484061798428) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 30239992635415) (lf 9150593972437638709312) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101321435) (lf 1130522264061280282) (lf 15101321435) (lf 15101321435)) (node (lf 3211615) (lf 792710504929165324) (lf 3211615) (lf 3211615))) (node (node (lf 2214846491) (lf 9150611975841031946284) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 8486529206778466173004) (lf 1597507) (lf 1597507)) (node (lf 13282160193960349040712) (lf 134702523875376) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 123154362794056) (lf 855785094336987158) (lf 123154362794056) (lf 123154362794056)))) (node (node (node (lf 1597603) (lf 1026904284635660312) (lf 107764488405060) (lf 1597603)) (node (lf 11879620745) (lf 102261695397942) (lf 11879620745) (lf 11879620745)) (node (lf 130305886871693) (lf 16643981418) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121139288) (lf 8190984947447971807240) (lf 8121139288) (lf 8121139288))) (node (node (lf 81605370723245044590002182) (lf 1008892084880850972) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8781505959783715651750) (lf 8043699252721969889338) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1108007568621060246) (lf 137999849668628) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3277083) (lf 7453367386077380771848) (lf 3277083) (lf 3277083))) (node (node (lf 396334361072533512) (lf 8412526040109193527340) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 1116998273120764056) (lf 1035940071326974024) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1859683) (lf 138002265882656) (lf 1859683) (lf 1859683)) (node (lf 702645113813434392) (lf 84664543035412) (lf 702645113813434392) (lf 702645113813434392))) (node (node (lf 999903581552459926) (lf 98963160481844) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 55531042086981) (lf 8486511196778003169364) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129856929895) (lf 16443179078) (lf 62129856929895) (lf 62129856929895)) (node (lf 1117012563415990362) (lf 792718203792261146) (lf 1117012563415990362) (lf 1117012563415990362)))) (node (node (node (lf 13221601413) (lf 9150539907251877609496) (lf 909834881834991684) (lf 13221601413)) (node (lf 102816082665643) (lf 589878) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972619) (lf 1130500272620437512) (lf 14966972619) (lf 14966972619)) (node (lf 17249018097) (lf 6493929528659879837704) (lf 17249018097) (lf 17249018097))) (node (node (lf 2214731785) (lf 8486367050803601473564) (lf 2214731785) (lf 2214731785)) (node (lf 11879686289) (lf 1035930175990972474) (lf 11879686289) (lf 11879686289)) (node (lf 12691900403601361141784) (lf 16845176852) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3326247) (lf 765688905285664780) (lf 3326247) (lf 3326247))) (node (node (lf 85231410240267290920763402) (lf 837764093523214380) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 1026943867054456904) (lf 1564735) (lf 1564735)) (node (lf 1099008066820260036) (lf 1130514568150859812) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 85770967531548) (lf 101166210138132) (lf 85770967531548) (lf 85770967531548))) (node (node (lf 2886000675) (lf 954862082686779444) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276964839556) (lf 9150666041026793046100) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7584202856) (lf 1130522266477199422) (lf 7584202856) (lf 7584202856)) (node (lf 15436144742) (lf 111063023042592) (lf 15436144742) (lf 15436144742)))) (node (node (node (lf 684626317392527492) (lf 126454038577176) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318390292645) (lf 14630469686) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 137997836943368) (lf 1728595) (lf 1728595)) (node (lf 3318163) (lf 909801896485847048) (lf 3318163) (lf 3318163))) (node (node (lf 12013756563) (lf 112160655638556) (lf 12013756563) (lf 12013756563)) (node (lf 12148170899) (lf 918839884214009920) (lf 12148170899) (lf 12148170899)) (node (lf 51683154083914) (lf 1103500666028621846) (lf 51683154083914) (lf 51683154083914)) (node (lf 3227973) (lf 675616916899020812) (lf 3227973) (lf 3227973))) (node (node (lf 981886983952621714) (lf 9150503889449974857772) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1581121) (lf 136347495776328) (lf 1581121) (lf 1581121)) (node (lf 1108016365720846502) (lf 1130525563401519142) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 9060286518) (lf 6979895316) (lf 9060286518) (lf 9060286518))) (node (node (lf 12148056227) (lf 8265096207105371308084) (lf 12148056227) (lf 12148056227)) (node (lf 57729259970569) (lf 9150666044325327929434) (lf 57729259970569) (lf 57729259970569)) (node (lf 64877763379250) (lf 138003608223814) (lf 64877763379250) (lf 64877763379250)) (node (lf 774702703623634968) (lf 855785095276511268) (lf 774702703623634968) (lf 774702703623634968))))) (node (node (node (node (lf 548883) (lf 9150422813661565763608) (lf 972878685991010346) (lf 548883)) (node (lf 88859811120685952352403462) (lf 8855473082258443518004) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119860459299010) (lf 15301689444) (lf 119860459299010) (lf 119860459299010)) (node (lf 2007221) (lf 5534653800828964536328) (lf 2007221) (lf 2007221))) (node (node (lf 774704907479523460) (lf 810733699665920028) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7449468967) (lf 8043645209526441345082) (lf 7449468967) (lf 7449468967)) (node (lf 119311307530437) (lf 1103492968776024076) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195157) (lf 792708305905909768) (lf 3195157) (lf 3195157))) (node (node (lf 711652314142883974) (lf 8855473069064303984668) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 531458844581576742) (lf 9150611986836148224064) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 15101321375) (lf 137999715434528) (lf 15101321375) (lf 15101321375)) (node (lf 3309929) (lf 882782497476739084) (lf 3309929) (lf 3309929))) (node (node (lf 2080595991) (lf 1080958476085968940) (lf 2080595991) (lf 2080595991)) (node (lf 5570617411) (lf 1035940071595622476) (lf 5570617411) (lf 5570617411)) (node (lf 60480320979018) (lf 1130511270421233712) (lf 60480320979018) (lf 60480320979018)) (node (lf 136348502523976) (lf 882787997316579350) (lf 136348502523976) (lf 136348502523976)))) (node (node (node (lf 1409359877) (lf 1116976278525247512) (lf 972888582535184458) (lf 1409359877)) (node (lf 96768164659336) (lf 1026926274868150326) (lf 96768164659336) (lf 96768164659336)) (node (lf 130305886822541) (lf 134699301371912) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153058410315284696) (lf 74768938336264) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1695889) (lf 10469425180) (lf 1695889) (lf 1695889)) (node (lf 62126769446957) (lf 8486457139288823463994) (lf 62126769446957) (lf 62126769446957)) (node (lf 1777753) (lf 16443179028) (lf 1777753) (lf 1777753)) (node (lf 3211553) (lf 8781532959386884407304) (lf 3211553) (lf 3211553))) (node (node (lf 119309428007049) (lf 98967589650476) (lf 119309428007049) (lf 119309428007049)) (node (lf 34638576050203) (lf 1008922871206674504) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504023779) (lf 16442523680) (lf 15504023779) (lf 15504023779)) (node (lf 1008889888475185176) (lf 84667093172244) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 35736342732817) (lf 837768491569725492) (lf 35736342732817) (lf 35736342732817)) (node (lf 117111747289283) (lf 123159530176596) (lf 117111747289283) (lf 117111747289283)) (node (lf 110620845065368920025317422) (lf 134704671424600) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 1035951068658057312) (lf 90164651393056) (lf 1035951068658057312) (lf 1035951068658057312)))) (node (node (node (lf 188423) (lf 119856968712216) (lf 972885278631592004) (lf 188423)) (node (lf 95669055742114) (lf 112157300195382) (lf 95669055742114) (lf 95669055742114)) (node (lf 16174932173) (lf 1130507969201946632) (lf 16174932173) (lf 16174932173)) (node (lf 17248952513) (lf 7969669054559328321544) (lf 17248952513) (lf 17248952513))) (node (node (lf 11879456909) (lf 954848888547246108) (lf 11879456909) (lf 11879456909)) (node (lf 12953460881) (lf 12483117114) (lf 12953460881) (lf 12953460881)) (node (lf 16711950553) (lf 1130493676490096662) (lf 16711950553) (lf 16711950553)) (node (lf 3260715) (lf 882782497342128140) (lf 3260715) (lf 3260715))) (node (node (lf 87421711769747) (lf 864785691287486508) (lf 87421711769747) (lf 87421711769747)) (node (lf 96111964126363120197550110) (lf 1117015860944044104) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1099008066820014244) (lf 1130534359360454692) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 94565113888779) (lf 93465468026900) (lf 94565113888779) (lf 94565113888779))) (node (node (lf 12013838499) (lf 1035926877187407924) (lf 12013838499) (lf 12013838499)) (node (lf 98531217785703672605851654) (lf 1008926170412744794) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194349) (lf 1130534361105285182) (lf 16175194349) (lf 16175194349)) (node (lf 16643981323) (lf 882809985133166624) (lf 16643981323) (lf 16643981323)))) (node (node (node (lf 614411) (lf 9150666008041444212760) (lf 614411) (lf 614411)) (node (lf 130304007577741) (lf 1117015860944044086) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698586323) (lf 1130485979237498892) (lf 14698586323) (lf 14698586323)) (node (lf 3227913) (lf 6272631650169745866760) (lf 3227913) (lf 3227913))) (node (node (lf 29139004497941) (lf 9150539909450900865052) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 8043735284817523802176) (lf 1482805) (lf 1482805)) (node (lf 122610245001371) (lf 1130534358420930582) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227975) (lf 693631313126834188) (lf 3227975) (lf 3227975))) (node (node (lf 15944730714125) (lf 954857686116761644) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362584096) (lf 16643981384) (lf 4362584096) (lf 4362584096)) (node (lf 1108016365720846502) (lf 1130534359494672422) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 864793387331960839) (lf 130849266532372) (lf 864793387331960839) (lf 864793387331960839))) (node (node (lf 12148121765) (lf 8855392017465150701620) (lf 12148121765) (lf 12148121765)) (node (lf 58829174317131) (lf 1026943867457142880) (lf 58829174317131) (lf 58829174317131)) (node (lf 2007251) (lf 138004682096710) (lf 2007251) (lf 2007251)) (node (lf 9150359763266782461976) (lf 828759099599880230) (lf 9150359763266782461976) (lf 9150359763266782461976))))) (node (node (node (node (lf 1204357) (lf 8412580072309605793816) (lf 882802290967740464) (lf 1204357)) (node (lf 1035923583015338118) (lf 9150666023434607001652) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5167988804) (lf 1080990361923174502) (lf 5167988804) (lf 5167988804)) (node (lf 7986798647) (lf 6124949611188743929864) (lf 7986798647) (lf 7986798647))) (node (node (lf 139275) (lf 8412526031313100505116) (lf 139275) (lf 139275)) (node (lf 12819243183) (lf 954865381221662778) (lf 12819243183) (lf 12819243183)) (node (lf 134154915848388) (lf 137998105378828) (lf 134154915848388) (lf 134154915848388)) (node (lf 3211543) (lf 882806691161735176) (lf 3211543) (lf 3211543))) (node (node (lf 48929945346069) (lf 9150666010240467468316) (lf 48929945346069) (lf 48929945346069)) (node (lf 136902151184565) (lf 126456722931776) (lf 136902151184565) (lf 136902151184565)) (node (lf 1843297) (lf 16443179040) (lf 1843297) (lf 1843297)) (node (lf 3309935) (lf 1071933684510670860) (lf 3309935) (lf 3309935))) (node (node (lf 6375596055) (lf 131952938975276) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 13691076684) (lf 14161633475) (lf 14161633475)) (node (lf 16175177957) (lf 1103500667773452336) (lf 16175177957) (lf 16175177957)) (node (lf 112157300195339) (lf 999881587628425238) (lf 112157300195339) (lf 112157300195339)))) (node (node (node (lf 2483134469) (lf 8486421091800106762264) (lf 1071975470918910040) (lf 2483134469)) (node (lf 1400875) (lf 116553870278710) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 1130488177992351752) (lf 6375989323) (lf 6375989323)) (node (lf 2056411) (lf 882780298318872584) (lf 2056411) (lf 2056411))) (node (node (lf 1433759) (lf 8264979100320919928860) (lf 1433759) (lf 1433759)) (node (lf 11216124835161333678096) (lf 981886980462428218) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526426865737) (lf 134703328296980) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195173) (lf 909801898499457032) (lf 3195173) (lf 3195173))) (node (node (lf 118759605084296) (lf 981879282806997036) (lf 118759605084296) (lf 118759605084296)) (node (lf 32438948806682) (lf 1080980466318344264) (lf 32438948806682) (lf 32438948806682)) (node (lf 15504007331) (lf 1103475378200330276) (lf 15504007331) (lf 15504007331)) (node (lf 1116976279532273688) (lf 107756703186964) (lf 1116976279532273688) (lf 1116976279532273688))) (node (node (lf 53330676293649) (lf 837768493851426868) (lf 53330676293649) (lf 53330676293649)) (node (lf 117111747289221) (lf 9150611997831264501844) (lf 117111747289221) (lf 117111747289221)) (node (lf 131957436235982) (lf 16443179112) (lf 131957436235982) (lf 131957436235982)) (node (lf 15033491552) (lf 91266444738592) (lf 15033491552) (lf 15033491552)))) (node (node (node (lf 1237127) (lf 9150593950447406153752) (lf 111057654333510) (lf 1237127)) (node (lf 1417261) (lf 1008922871206674486) (lf 1417261) (lf 1417261)) (node (lf 16174915729) (lf 137997836664840) (lf 16174915729) (lf 16174915729)) (node (lf 3187075) (lf 7453178234893030866952) (lf 3187075) (lf 3187075))) (node (node (lf 1450129) (lf 1035913683047874588) (lf 1450129) (lf 1450129)) (node (lf 8855301943827497320592) (lf 1008911876090298432) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123709622493337) (lf 134702523662358) (lf 123709622493337) (lf 123709622493337)) (node (lf 3244337) (lf 999876089398591500) (lf 3244337) (lf 3244337))) (node (node (lf 120407060603027) (lf 105564659515436) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405487) (lf 1080989262411497544) (lf 106115691405487) (lf 106115691405487)) (node (lf 61029942616103) (lf 138001058676774) (lf 61029942616103) (lf 61029942616103)) (node (lf 1008905281637974068) (lf 118759604551700) (lf 1008905281637974068) (lf 1008905281637974068))) (node (node (lf 15235113123) (lf 12080185396) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 9150612001129799385178) (lf 48933166964805) (lf 48933166964805)) (node (lf 17248952497) (lf 1130522266879852612) (lf 17248952497) (lf 17248952497)) (node (lf 7822122132363240767512) (lf 107756837699616) (lf 7822122132363240767512) (lf 7822122132363240767512)))) (node (node (node (lf 42334217805837) (lf 774704901438930972) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693907596) (lf 1117018059967332406) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728707) (lf 1130493675819008012) (lf 1728707) (lf 1728707)) (node (lf 3178765) (lf 738665112659066888) (lf 3178765) (lf 3178765))) (node (node (lf 46732801122309) (lf 981870487788011548) (lf 46732801122309) (lf 46732801122309)) (node (lf 29140413874196) (lf 954868681233039424) (lf 29140413874196) (lf 29140413874196)) (node (lf 1126021967331803290) (lf 1130496975293464602) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162443) (lf 882782497342226444) (lf 3162443) (lf 3162443))) (node (node (lf 15944663597068) (lf 9150566939844758159404) (lf 15944663597068) (lf 15944663597068)) (node (lf 141300197744825) (lf 9150539935839179931724) (lf 141300197744825) (lf 141300197744825)) (node (lf 66528037642343) (lf 1130507971483648042) (lf 66528037642343) (lf 66528037642343)) (node (lf 1080969471201902599) (lf 972859988789952534) (lf 1080969471201902599) (lf 1080969471201902599))) (node (node (lf 15369412773) (lf 981883681927544884) (lf 15369412773) (lf 15369412773)) (node (lf 58829979639883) (lf 126458870415456) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023635) (lf 138002266128458) (lf 2023635) (lf 2023635)) (node (lf 7822230218754297856024) (lf 101166210400294) (lf 7822230218754297856024) (lf 7822230218754297856024)))))) (node (node (node (node (node (lf 286725) (lf 98966247473176) (lf 1071957877524906022) (lf 286725)) (node (lf 125906229436549) (lf 1008905279691817012) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291233317385788735498) (lf 136354475212896) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859795) (lf 1103512765085892696) (lf 1859795) (lf 1859795))) (node (node (lf 95118293082253) (lf 8264916049926136627228) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 136347495776310) (lf 3288719399) (lf 3288719399)) (node (lf 48933972369429) (lf 1130500272888872972) (lf 48933972369429) (lf 48933972369429)) (node (lf 3162383) (lf 747672309632122888) (lf 3162383) (lf 3162383))) (node (node (lf 10256524826167014998022) (lf 9150593952646429409308) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 134152768102564) (lf 119859653066816) (lf 134152768102564) (lf 134152768102564)) (node (lf 53332690034719) (lf 134700509741082) (lf 53332690034719) (lf 53332690034719)) (node (lf 3178841) (lf 828753600296828940) (lf 3178841) (lf 3178841))) (node (node (lf 10537353356) (lf 123156845821996) (lf 10537353356) (lf 10537353356)) (node (lf 140750441922744) (lf 1008918473831350348) (lf 140750441922744) (lf 140750441922744)) (node (lf 66527500738633) (lf 1130525563669954602) (lf 66527500738633) (lf 66527500738633)) (node (lf 116553870278663) (lf 747680006213517334) (lf 116553870278663) (lf 116553870278663)))) (node (node (node (lf 1597575) (lf 918817891968155672) (lf 1071961177267748926) (lf 1597575)) (node (lf 11879637129) (lf 954865381221548086) (lf 11879637129) (lf 11879637129)) (node (lf 15906480331) (lf 136354877866086) (lf 15906480331) (lf 15906480331)) (node (lf 66528440295513) (lf 630578719320277000) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 385055) (lf 837755296490635292) (lf 385055) (lf 385055)) (node (lf 12819226791) (lf 1080966172667084858) (lf 12819226791) (lf 12819226791)) (node (lf 16577716375) (lf 134701180551188) (lf 16577716375) (lf 16577716375)) (node (lf 3162395) (lf 7969849198544423469064) (lf 3162395) (lf 3162395))) (node (node (lf 48930482233365) (lf 7527082324569524437036) (lf 48930482233365) (lf 48930482233365)) (node (lf 16711688377) (lf 131954281152576) (lf 16711688377) (lf 16711688377)) (node (lf 17248821471) (lf 16442245152) (lf 17248821471) (lf 17248821471)) (node (lf 112159246352395) (lf 82468069883924) (lf 112159246352395) (lf 112159246352395))) (node (node (lf 12819095703) (lf 954862082686631988) (lf 12819095703) (lf 12819095703)) (node (lf 46734412161093) (lf 9150566961834990714964) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906480301) (lf 1130534360165761072) (lf 15906480301) (lf 15906480301)) (node (lf 1117009264881107028) (lf 84667093221402) (lf 1117009264881107028) (lf 1117009264881107028)))) (node (node (node (lf 11074084997) (lf 8486457120597125791768) (lf 104460584534078) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 7114129462) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695947) (lf 1130494775062216712) (lf 1695947) (lf 1695947)) (node (lf 2105581) (lf 74773770174472) (lf 2105581) (lf 2105581))) (node (node (lf 1140957193) (lf 7822284264148849655836) (lf 1140957193) (lf 1140957193)) (node (lf 16174686383) (lf 1026922976736215098) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769369) (lf 138003205521428) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227943) (lf 76967961591820) (lf 3227943) (lf 3227943))) (node (node (lf 50031738724379) (lf 1116987273641377836) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004372998013082) (lf 1080983764853276744) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 55531914428452) (lf 1130507971080994852) (lf 55531914428452) (lf 55531914428452)) (node (lf 1008892087498440732) (lf 6979584020) (lf 1008892087498440732) (lf 1008892087498440732))) (node (node (lf 1335331) (lf 9150449850652492824628) (lf 1335331) (lf 1335331)) (node (lf 1026932878448541828) (lf 126458065109076) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407076245678) (lf 1130511271360757822) (lf 131407076245678) (lf 131407076245678)) (node (lf 15301927012) (lf 104465953177632) (lf 15301927012) (lf 15301927012)))) (node (node (node (lf 9740205138888510980100) (lf 9150611964845915668504) (lf 1071975465952804952) (lf 9740205138888510980100)) (node (lf 26391299309604) (lf 14227767350) (lf 26391299309604) (lf 26391299309604)) (node (lf 1080987069697327248) (lf 1103503963624030216) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 3260675) (lf 855758700152094728) (lf 3260675) (lf 3260675))) (node (node (lf 10403111059) (lf 8412634117704157593628) (lf 10403111059) (lf 10403111059)) (node (lf 3959840787) (lf 12885491776) (lf 3959840787) (lf 3959840787)) (node (lf 52232909905947) (lf 134700241305622) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309887) (lf 6493929530858903093260) (lf 3309887) (lf 3309887))) (node (node (lf 981871590655615122) (lf 1080958476085690412) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 864796144299262110) (lf 1117019159478976584) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 131407143526567) (lf 137999849930790) (lf 131407143526567) (lf 131407143526567)) (node (lf 12080701492) (lf 111055641034772) (lf 12080701492) (lf 12080701492))) (node (node (lf 10773132750418740527108) (lf 918833287144243252) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259986953) (lf 1080983764853407834) (lf 57729259986953) (lf 57729259986953)) (node (lf 811091) (lf 138002265882694) (lf 811091) (lf 811091)) (node (lf 9150287705672744402968) (lf 828753601907441700) (lf 9150287705672744402968) (lf 9150287705672744402968))))) (node (node (node (node (lf 286731) (lf 1035911484024471576) (lf 972868785957175334) (lf 286731)) (node (lf 10847144907794593103878) (lf 1026919678201331764) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 981897982156300482) (lf 126459138850916) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2040053) (lf 134706147213416) (lf 2040053) (lf 2040053))) (node (node (lf 112710479093893) (lf 9150359765465805717532) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243499) (lf 16643981366) (lf 4228243499) (lf 4228243499)) (node (lf 48384216547348) (lf 1130511268005314572) (lf 48384216547348) (lf 48384216547348)) (node (lf 3293455) (lf 765686708141637640) (lf 3293455) (lf 3293455))) (node (node (lf 10268893331) (lf 9150611967044938924060) (lf 10268893331) (lf 10268893331)) (node (lf 34638307581975) (lf 123158187999296) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025195727) (lf 1130525562596212762) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277151) (lf 792710507210866700) (lf 3277151) (lf 3277151))) (node (node (lf 2214846487) (lf 125355869110316) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 1026932872340865100) (lf 4765294659) (lf 4765294659)) (node (lf 61030076801099) (lf 138001058758704) (lf 61030076801099) (lf 61030076801099)) (node (lf 125353386082376) (lf 972878684648833046) (lf 125353386082376) (lf 125353386082376)))) (node (node (node (lf 873787397950718084) (lf 1035911484024619032) (lf 118759604551750) (lf 873787397950718084)) (node (lf 12416491657) (lf 1116994970222805046) (lf 12416491657) (lf 12416491657)) (node (lf 15906480325) (lf 136355548954736) (lf 15906480325) (lf 15906480325)) (node (lf 8121024600) (lf 630578721601978376) (lf 8121024600) (lf 8121024600))) (node (node (lf 1187975) (lf 1026906483658768412) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 918836585679126586) (lf 1450033) (lf 1450033)) (node (lf 135254427451542) (lf 138000118136852) (lf 135254427451542) (lf 135254427451542)) (node (lf 3293467) (lf 7969876220142187741192) (lf 3293467) (lf 3293467))) (node (node (lf 101715094462601) (lf 8486313016404165951532) (lf 101715094462601) (lf 101715094462601)) (node (lf 1531963) (lf 112157300195400) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 134704670638112) (lf 6913040483) (lf 6913040483)) (node (lf 83571943997464) (lf 101165404733460) (lf 83571943997464) (lf 83571943997464))) (node (node (lf 18143888220177) (lf 1080962874132054068) (lf 18143888220177) (lf 18143888220177)) (node (lf 97926090784102505085681668) (lf 1008922871877861460) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129856929871) (lf 16845832262) (lf 62129856929871) (lf 62129856929871)) (node (lf 1117012562409111563) (lf 972878684917268506) (lf 1117012562409111563) (lf 1117012562409111563)))) (node (node (node (lf 13221798021) (lf 116558433779736) (lf 972885277557702724) (lf 13221798021)) (node (lf 102815948431523) (lf 954875276826345526) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714443) (lf 134702523547656) (lf 16040714443) (lf 16040714443)) (node (lf 17249018081) (lf 828744803935240200) (lf 17249018081) (lf 17249018081))) (node (node (lf 3288473609) (lf 864776897476165660) (lf 3288473609) (lf 3288473609)) (node (lf 16174686381) (lf 8855473085556978401338) (lf 16174686381) (lf 16174686381)) (node (lf 15101272277) (lf 138004682096660) (lf 15101272277) (lf 15101272277)) (node (lf 3162411) (lf 792710503452540940) (lf 3162411) (lf 3162411))) (node (node (lf 85232590831888008332066826) (lf 8043618180232095678508) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 1035951066443415624) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099008066820260004) (lf 1130525563267301412) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 1116978477548142603) (lf 91264163037204) (lf 1116978477548142603) (lf 1116978477548142603))) (node (node (lf 6644097059) (lf 981883680853655604) (lf 6644097059) (lf 6644097059)) (node (lf 56629748359235) (lf 131955623329876) (lf 56629748359235) (lf 56629748359235)) (node (lf 62129789796400) (lf 1130525565012131902) (lf 62129789796400) (lf 62129789796400)) (node (lf 15435874315) (lf 118759604551712) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 106507) (lf 1080947480969691160) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 1026943867054456886) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 1130534357481406472) (lf 6107603027) (lf 6107603027)) (node (lf 3350935) (lf 972852292208558088) (lf 3350935) (lf 3350935))) (node (node (lf 14161240211) (lf 8412670146501176623132) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 8855355995265201438784) (lf 12550824099) (lf 12550824099)) (node (lf 51683154083866) (lf 1130525562327777302) (lf 51683154083866) (lf 51683154083866)) (node (lf 3342661) (lf 828747003226963980) (lf 3342661) (lf 3342661))) (node (node (lf 1286173) (lf 112161729380396) (lf 1286173) (lf 1286173)) (node (lf 35738356162593) (lf 868424) (lf 35738356162593) (lf 35738356162593)) (node (lf 130857387704486) (lf 134701315325990) (lf 130857387704486) (lf 130857387704486)) (node (lf 119855827861558) (lf 111057654333460) (lf 119855827861558) (lf 119855827861558))) (node (node (lf 15369281699) (lf 8412670159695316156468) (lf 15369281699) (lf 15369281699)) (node (lf 57730333745161) (lf 131956025983066) (lf 57730333745161) (lf 57730333745161)) (node (lf 2023669) (lf 16442523718) (lf 2023669) (lf 2023669)) (node (lf 8264916047727113371672) (lf 101166076461092) (lf 8264916047727113371672) (lf 8264916047727113371672))))) (node (node (node (node (lf 548899) (lf 102264782405656) (lf 101166479114282) (lf 548899)) (node (lf 11745419427) (lf 126455917625396) (lf 11745419427) (lf 11745419427)) (node (lf 119860593516738) (lf 9150666049822886068324) (lf 119860593516738) (lf 119860593516738)) (node (lf 2023543) (lf 5682227753418909384712) (lf 2023543) (lf 2023543))) (node (node (lf 918820095555379332) (lf 7527082315773431414812) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7449600047) (lf 8412580091001303466042) (lf 7449600047) (lf 7449600047)) (node (lf 1098997070630109380) (lf 1130514566540247052) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3227925) (lf 7453277314084833198088) (lf 3227925) (lf 3227925))) (node (node (lf 1253401) (lf 126454307012636) (lf 1253401) (lf 1253401)) (node (lf 531458844581576726) (lf 125357211287616) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 14967070927) (lf 137999849668640) (lf 14967070927) (lf 14967070927)) (node (lf 3211631) (lf 882782499758440460) (lf 3211631) (lf 3211631))) (node (node (lf 4228112411) (lf 1116987273641803820) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 8855473095452583051340) (lf 13624713411) (lf 13624713411)) (node (lf 60480320978986) (lf 134701986136112) (lf 60480320978986) (lf 60480320978986)) (node (lf 1105992) (lf 999881586957139990) (lf 1105992) (lf 1105992)))) (node (node (node (lf 2483101701) (lf 10201137176) (lf 111063023288394) (lf 2483101701)) (node (lf 101166211170440) (lf 1035933474257109046) (lf 101166211170440) (lf 101166211170440)) (node (lf 1062962225558880396) (lf 137997836255240) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1153058410315284664) (lf 747672307484491784) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1302663) (lf 7084387479601361141788) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681342992) (lf 954865382698156090) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287332425) (lf 16845832212) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244321) (lf 909801896486158344) (lf 3244321) (lf 3244321))) (node (node (lf 101165338640520) (lf 94562832269356) (lf 101165338640520) (lf 101165338640520)) (node (lf 34088820293674) (lf 1026937269984591944) (lf 34088820293674) (lf 34088820293674)) (node (lf 15369789635) (lf 16845176864) (lf 15369789635) (lf 15369789635)) (node (lf 1026904286984699928) (lf 96760244731924) (lf 1026904286984699928) (lf 1026904286984699928))) (node (node (lf 53330676293661) (lf 7822257255745224917044) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840311491) (lf 8486529211176512684116) (lf 125907840311491) (lf 125907840311491)) (node (lf 13503521126143398363182) (lf 138003206307928) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 123154362876000) (lf 90166933094432) (lf 123154362876000) (lf 123154362876000)))) (node (node (node (lf 319495) (lf 8412724187497681911832) (lf 8781623064364780814404) (lf 319495)) (node (lf 102266259734699) (lf 1117004865827602486) (lf 102266259734699) (lf 102266259734699)) (node (lf 16175079631) (lf 1103489669972656136) (lf 16175079631) (lf 16175079631)) (node (lf 17248821441) (lf 675614717875765256) (lf 17248821441) (lf 17248821441))) (node (node (lf 1187981) (lf 981870486714122268) (lf 1187981) (lf 1187981)) (node (lf 16174817457) (lf 131953878499386) (lf 16174817457) (lf 16174817457)) (node (lf 15101272217) (lf 1130494776001740822) (lf 15101272217) (lf 15101272217)) (node (lf 3309867) (lf 76970511728652) (lf 3309867) (lf 3309867))) (node (node (lf 102815008792731) (lf 8265006130714777223212) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732417495893935505438) (lf 15033172040) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1892455) (lf 1130496976098770982) (lf 1892455) (lf 1892455)) (node (lf 1116987274648551468) (lf 96761721258004) (lf 1116987274648551468) (lf 1116987274648551468))) (node (node (lf 15235063971) (lf 98963160629300) (lf 15235063971) (lf 15235063971)) (node (lf 12027736542807803314182) (lf 123159932829786) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 17248952559) (lf 134703328313412) (lf 17248952559) (lf 17248952559)) (node (lf 6641530511643681980440) (lf 104458302767136) (lf 6641530511643681980440) (lf 6641530511643681980440)))) (node (node (node (lf 1155085) (lf 131951596797976) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 15033172022) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916739) (lf 1130488178260787212) (lf 14295916739) (lf 14295916739)) (node (lf 3260681) (lf 6493992579054663139336) (lf 3260681) (lf 3260681))) (node (node (lf 46731190542357) (lf 116558702215196) (lf 46731190542357) (lf 46731190542357)) (node (lf 29140480991253) (lf 8265096213702441074752) (lf 29140480991253) (lf 29140480991253)) (node (lf 120410684874907) (lf 137999044313114) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260743) (lf 792710503452639244) (lf 3260743) (lf 3260743))) (node (node (lf 18143888187405) (lf 9150539918246993887276) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738289045536) (lf 8412670172889455689804) (lf 35738289045536) (lf 35738289045536)) (node (lf 62129454243941) (lf 1103478677137915946) (lf 62129454243941) (lf 62129454243941)) (node (lf 12482723851) (lf 792716001010778134) (lf 12482723851) (lf 12482723851))) (node (node (lf 11611185285) (lf 9150539922645040398388) (lf 11611185285) (lf 11611185285)) (node (lf 50032947060803) (lf 9150612004428334268512) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007219) (lf 1130522267282505802) (lf 2007219) (lf 2007219)) (node (lf 94568200896536) (lf 8781442903887011250214) (lf 94568200896536) (lf 94568200896536))))) (node (node (node (node (lf 1335429) (lf 8486367048604578218008) (lf 96764003139632) (lf 1335429)) (node (lf 11879637157) (lf 131953475846196) (lf 11879637157) (lf 11879637157)) (node (lf 5167988748) (lf 1117019159479009382) (lf 5167988748) (lf 5167988748)) (node (lf 16712130791) (lf 6272523563778688778248) (lf 16712130791) (lf 16712130791))) (node (node (lf 253969) (lf 8486313007608072929308) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 981886979388538938) (lf 16040468655) (lf 16040468655)) (node (lf 14967054547) (lf 1130534357749841932) (lf 14967054547) (lf 14967054547)) (node (lf 3227927) (lf 101164197412872) (lf 3227927) (lf 3227927))) (node (node (lf 18143619768329) (lf 131951865233436) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416622745) (lf 1080969471202246720) (lf 12416622745) (lf 12416622745)) (node (lf 53332690018337) (lf 16845832224) (lf 53332690018337) (lf 53332690018337)) (node (lf 3252619) (lf 82465519747092) (lf 3252619) (lf 3252619))) (node (node (lf 6375858207) (lf 136350985551916) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 9150666036628746534988) (lf 15235375299) (lf 15235375299)) (node (lf 16175177933) (lf 1130522265537675312) (lf 16175177933) (lf 16175177933)) (node (lf 13691314252) (lf 1071939182069088278) (lf 13691314252) (lf 13691314252)))) (node (node (node (lf 2483200005) (lf 9150503878454858579992) (lf 130854232637544) (lf 2483200005)) (node (lf 25841543503907) (lf 119852807815222) (lf 25841543503907) (lf 25841543503907)) (node (lf 7449731147) (lf 134699301470216) (lf 7449731147) (lf 7449731147)) (node (lf 2056379) (lf 74771488473096) (lf 2056379) (lf 2056379))) (node (node (lf 1695903) (lf 8412553052910864777244) (lf 1695903) (lf 1695903)) (node (lf 11216124835161333661712) (lf 119859250413626) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 48933972287513) (lf 16442245140) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227941) (lf 972852293282758664) (lf 3227941) (lf 3227941))) (node (node (lf 1269787) (lf 1026915279751790636) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 1117009263874179144) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876069) (lf 1130496975964553252) (lf 1876069) (lf 1876069)) (node (lf 1116976278524854283) (lf 4697882644) (lf 1116976278524854283) (lf 1116976278524854283))) (node (node (lf 87045020344130017658339344) (lf 9150422829054728552500) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125907840311429) (lf 125358553464916) (lf 125907840311429) (lf 125907840311429)) (node (lf 131957436235950) (lf 16845832296) (lf 131957436235950) (lf 131957436235950)) (node (lf 15033171979) (lf 93463186325536) (lf 15033171979) (lf 15033171979)))) (node (node (node (lf 1368199) (lf 123155503644696) (lf 118754235842630) (lf 1368199)) (node (lf 26941055131685) (lf 1035944469373550646) (lf 26941055131685) (lf 26941055131685)) (node (lf 16175079569) (lf 1103492968507588616) (lf 16175079569) (lf 16175079569)) (node (lf 3195139) (lf 747672307484590088) (lf 3195139) (lf 3195139))) (node (node (lf 1204243) (lf 85769021095964) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 1035933474257174592) (lf 1466419) (lf 1466419)) (node (lf 136903762026649) (lf 138001058545686) (lf 136903762026649) (lf 136903762026649)) (node (lf 3260721) (lf 76972793430028) (lf 3260721) (lf 3260721))) (node (node (lf 120409073885339) (lf 954857684640268332) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405471) (lf 1117018059967332424) (lf 106115691405471) (lf 106115691405471)) (node (lf 57731273252903) (lf 1130507971215212582) (lf 57731273252903) (lf 57731273252903)) (node (lf 1026919677798285323) (lf 882809985133166612) (lf 1026919677798285323) (lf 1026919677798285323))) (node (node (lf 8338730055520019054755) (lf 7822338320538517733428) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259987013) (lf 125358956118106) (lf 57729259987013) (lf 57729259987013)) (node (lf 1153054011731837104) (lf 1130525565414785092) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 8412417942723020161048) (lf 107759119400992) (lf 8412417942723020161048) (lf 8412417942723020161048)))) (node (node (node (lf 80999653353768227677749252) (lf 6862963500321660567580) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062944631225090188) (lf 15301640246) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728659) (lf 1130494775330652172) (lf 1728659) (lf 1728659)) (node (lf 3195149) (lf 6494001586253917896712) (lf 3195149) (lf 3195149))) (node (node (lf 83417800140907063963435012) (lf 9150566931048665137180) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3557064724) (lf 9150539929242110165056) (lf 3557064724) (lf 3557064724)) (node (lf 1126020317460381850) (lf 1130500273828397082) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195211) (lf 76970511826956) (lf 3195211) (lf 3195211))) (node (node (lf 17594132365324) (lf 119858310889516) (lf 17594132365324) (lf 17594132365324)) (node (lf 141300197744817) (lf 116561923440716) (lf 141300197744817) (lf 141300197744817)) (node (lf 62129454243913) (lf 1130511270018580522) (lf 62129454243913) (lf 62129454243913)) (node (lf 1116998269764829248) (lf 82470351667222) (lf 1116998269764829248) (lf 1116998269764829248))) (node (node (lf 15369281669) (lf 9150566944242804670516) (lf 15369281669) (lf 15369281669)) (node (lf 58829979607107) (lf 1117015860944126048) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023603) (lf 1130534361910591562) (lf 2023603) (lf 2023603)) (node (lf 8264952076524132401176) (lf 909828290939273254) (lf 8264952076524132401176) (lf 8264952076524132401176)))))) (node (node (node (node (node (lf 548869) (lf 83567715991576) (lf 882796791127900198) (lf 548869)) (node (lf 8412526040113556504708) (lf 9150593965840568942644) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 113813212455107) (lf 1035953265735155812) (lf 113813212455107) (lf 113813212455107)) (node (lf 1859763) (lf 1130534362850115672) (lf 1859763) (lf 1859763))) (node (node (lf 112710479126669) (lf 8412490002516081475612) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228259887) (lf 868406) (lf 4228259887) (lf 4228259887)) (node (lf 46734814781461) (lf 134702523580428) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211535) (lf 7453232278088559411208) (lf 3211535) (lf 3211535))) (node (node (lf 10256632912558071889926) (lf 123155772080156) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 34638307680295) (lf 8412724209487914467392) (lf 34638307680295) (lf 34638307680295)) (node (lf 12913153249393756454942) (lf 137999044624410) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227993) (lf 747674508655378444) (lf 3227993) (lf 3227993))) (node (node (lf 1286284) (lf 8486529189186280128556) (lf 1286284) (lf 1286284)) (node (lf 140750441922736) (lf 9150593979034708475980) (lf 140750441922736) (lf 140750441922736)) (node (lf 66528037642313) (lf 138000118644778) (lf 66528037642313) (lf 66528037642313)) (node (lf 116557292929096) (lf 747680008495218710) (lf 116557292929096) (lf 116557292929096)))) (node (node (node (lf 1335443) (lf 954846689523990552) (lf 107764488126532) (lf 1335443)) (node (lf 12416508041) (lf 981886979388424246) (lf 12416508041) (lf 12416508041)) (node (lf 13758980237) (lf 1117024657037197418) (lf 13758980237) (lf 13758980237)) (node (lf 66528373178456) (lf 7453115184498247565320) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 647199) (lf 85766739247132) (lf 647199) (lf 647199)) (node (lf 16040452263) (lf 1116994970222919738) (lf 16040452263) (lf 16040452263)) (node (lf 135254830153938) (lf 137999715434516) (lf 135254830153938) (lf 135254830153938)) (node (lf 3195163) (lf 855758702970912776) (lf 3195163) (lf 3195163))) (node (node (lf 48929945329673) (lf 7822230229749414133804) (lf 48929945329673) (lf 48929945329673)) (node (lf 136902151184537) (lf 136352327729216) (lf 136902151184537) (lf 136902151184537)) (node (lf 17248821465) (lf 16844898336) (lf 17248821465) (lf 17248821465)) (node (lf 116557292929035) (lf 972859988789870612) (lf 116557292929035) (lf 116557292929035))) (node (node (lf 14966579351) (lf 981883680853508148) (lf 14966579351) (lf 14966579351)) (node (lf 55530505183301) (lf 119860995244116) (lf 55530505183301) (lf 55530505183301)) (node (lf 1080994217999302828) (lf 138001461477438) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 1117009263874179083) (lf 84669374922778) (lf 1117009263874179083) (lf 1117009263874179083)))) (node (node (node (lf 13221568645) (lf 954846691000483864) (lf 972881980096708670) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 131948912115766) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1827023) (lf 1130496974085505032) (lf 1827023) (lf 1827023)) (node (lf 2007277) (lf 675614713043927048) (lf 2007277) (lf 2007277))) (node (node (lf 2214731789) (lf 8043645193033766928412) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607919) (lf 9150611983537613340730) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526426767385) (lf 134705073340436) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260711) (lf 738667307118788620) (lf 3260711) (lf 3260711))) (node (node (lf 50031738740763) (lf 11543167020) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126002723126591642) (lf 1117012562409111624) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 57181383196708) (lf 134701180829732) (lf 57181383196708) (lf 57181383196708)) (node (lf 1026906486007955484) (lf 765702099425329172) (lf 1026906486007955484) (lf 1026906486007955484))) (node (node (lf 2617548835) (lf 105565196386356) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276495052932) (lf 1117009263874359380) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1974385) (lf 138001460543550) (lf 1974385) (lf 1974385)) (node (lf 15301640203) (lf 107764488110112) (lf 15301640203) (lf 15301640203)))) (node (node (node (lf 9740205143286557491204) (lf 125354526933016) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26391299309580) (lf 1035947767908483126) (lf 26391299309580) (lf 26391299309580)) (node (lf 131956429406352) (lf 1130525561388253192) (lf 131956429406352) (lf 131956429406352)) (node (lf 3285391) (lf 882780298318970888) (lf 3285391) (lf 3285391))) (node (node (lf 12013723795) (lf 918820093004709916) (lf 12013723795) (lf 12013723795)) (node (lf 12550840499) (lf 8043699256020504772672) (lf 12550840499) (lf 12550840499)) (node (lf 52232909840411) (lf 137998776188950) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 828744804203675660) (lf 3350935) (lf 3350935))) (node (node (lf 981886983952629915) (lf 1116987273641525292) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105565935485086) (lf 15435874376) (lf 105565935485086) (lf 105565935485086)) (node (lf 135805726941351) (lf 1130514568285077542) (lf 135805726941351) (lf 135805726941351)) (node (lf 12080021515) (lf 118753161953300) (lf 12080021515) (lf 12080021515))) (node (node (lf 10773348923200854310916) (lf 9150503893848021368884) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57730333745221) (lf 1117012562409242714) (lf 57730333745221) (lf 57730333745221)) (node (lf 811059) (lf 134704670638150) (lf 811059) (lf 811059)) (node (lf 85772107743256) (lf 765702103586127908) (lf 85772107743256) (lf 85772107743256))))) (node (node (node (node (lf 548875) (lf 83569997692952) (lf 792726999885283370) (lf 548875)) (node (lf 10847144912192639614982) (lf 9150611980239078457396) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 113263389532354) (lf 1080989262411546724) (lf 113263389532354) (lf 113263389532354)) (node (lf 2007269) (lf 138004682096744) (lf 2007269) (lf 2007269))) (node (node (lf 112711552835717) (lf 94568469331996) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468971) (lf 864793387868880954) (lf 7449468971) (lf 7449468971)) (node (lf 46734747664404) (lf 134699570216972) (lf 46734747664404) (lf 46734747664404)) (node (lf 3326223) (lf 7453250292487068925960) (lf 3326223) (lf 3326223))) (node (node (lf 10671562903) (lf 125354795368476) (lf 10671562903) (lf 10671562903)) (node (lf 65425170161703) (lf 8486529200181396406336) (lf 65425170161703) (lf 65425170161703)) (node (lf 123710025195679) (lf 137999044902938) (lf 123710025195679) (lf 123710025195679)) (node (lf 3318163) (lf 855785093665898508) (lf 3318163) (lf 3318163))) (node (node (lf 4228128799) (lf 8855473077860397006892) (lf 4228128799) (lf 4228128799)) (node (lf 5033730115) (lf 9150611993433217990732) (lf 5033730115) (lf 5033730115)) (node (lf 61030076801067) (lf 1130507971886301232) (lf 61030076801067) (lf 61030076801067)) (node (lf 125351037042699) (lf 855766399552307222) (lf 125351037042699) (lf 125351037042699)))) (node (node (node (lf 1089541) (lf 83569997840408) (lf 12348883014) (lf 1089541)) (node (lf 12416589961) (lf 12482723894) (lf 12416589961) (lf 12416589961)) (node (lf 13758931085) (lf 1103458883646619656) (lf 13758931085) (lf 13758931085)) (node (lf 136905775325369) (lf 675614712372822024) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1302673) (lf 1035913683047727132) (lf 1302673) (lf 1302673)) (node (lf 35737416622125) (lf 112162668904506) (lf 35737416622125) (lf 35737416622125)) (node (lf 135254830153878) (lf 134701985955860) (lf 135254830153878) (lf 135254830153878)) (node (lf 3326235) (lf 8191237149027105013768) (lf 3326235) (lf 3326235))) (node (node (lf 119307280507017) (lf 810742498040643628) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638576115755) (lf 1117004865827602504) (lf 34638576115755) (lf 34638576115755)) (node (lf 7181475939) (lf 138003205521440) (lf 7181475939) (lf 7181475939)) (node (lf 954846692946640920) (lf 855768595756695572) (lf 954846692946640920) (lf 954846692946640920))) (node (node (lf 35736342732825) (lf 12080037940) (lf 35736342732825) (lf 35736342732825)) (node (lf 97926681079912863791333380) (lf 8855446078252865290324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129856929839) (lf 134703731900490) (lf 62129856929839) (lf 62129856929839)) (node (lf 14630838362) (lf 882790194058133530) (lf 14630838362) (lf 14630838362)))) (node (node (node (lf 1105927) (lf 8486484142194890063896) (lf 107759119417412) (lf 1105927)) (node (lf 102816082649251) (lf 1026932871938015286) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040845519) (lf 138001058430984) (lf 16040845519) (lf 16040845519)) (node (lf 17249018049) (lf 7231799291609604079624) (lf 17249018049) (lf 17249018049))) (node (node (lf 3288604689) (lf 9150449837458353291292) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607917) (lf 126456320278586) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711885013) (lf 1130488178931875862) (lf 16711885013) (lf 16711885013)) (node (lf 3195179) (lf 101164465160204) (lf 3195179) (lf 3195179))) (node (node (lf 85232590957989897477251082) (lf 837764095804915756) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356244527) (lf 123152416637000) (lf 35738356244527) (lf 35738356244527)) (node (lf 1099004218327990436) (lf 134701181108260) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 10470088732) (lf 91266444738580) (lf 10470088732) (lf 10470088732))) (node (node (lf 11208532131) (lf 1008905279020531764) (lf 11208532131) (lf 11208532131)) (node (lf 56630151028807) (lf 136353669906516) (lf 56630151028807) (lf 56630151028807)) (node (lf 7584202800) (lf 134702925938750) (lf 7584202800) (lf 7584202800)) (node (lf 1106026) (lf 122058139484192) (lf 1106026) (lf 1106026)))) (node (node (node (lf 221195) (lf 1116976278525526040) (lf 221195) (lf 221195)) (node (lf 95119232770189) (lf 1035951066443415606) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704933443) (lf 134699569807372) (lf 5704933443) (lf 5704933443)) (node (lf 3178761) (lf 999873890375434248) (lf 3178761) (lf 3178761))) (node (node (lf 945853788618670227) (lf 8486457122796149047324) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12550824083) (lf 9150503900445091135552) (lf 12550824083) (lf 12550824083)) (node (lf 50033282596890) (lf 134700241584150) (lf 50033282596890) (lf 50033282596890)) (node (lf 3162439) (lf 7010456379322219577356) (lf 3162439) (lf 3162439))) (node (node (lf 18143888236565) (lf 8412670155297269645356) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738289045536) (lf 1117024657037197384) (lf 35738289045536) (lf 35738289045536)) (node (lf 135255434215590) (lf 137999850209318) (lf 135255434215590) (lf 135255434215590)) (node (lf 123154362794038) (lf 118754235842580) (lf 123154362794038) (lf 123154362794038))) (node (node (lf 125905692565667) (lf 8486457135990288580660) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 136354072559706) (lf 1663051) (lf 1663051)) (node (lf 2056437) (lf 16845176902) (lf 2056437) (lf 2056437)) (node (lf 8486276976612030644248) (lf 828755801064947750) (lf 8486276976612030644248) (lf 8486276976612030644248))))) (node (node (node (node (lf 77978150488493595035746308) (lf 7527136356769936703512) (lf 7231979454286396899370) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 1116991671688314932) (lf 15503515811) (lf 15503515811)) (node (lf 1679437) (lf 131956697071716) (lf 1679437) (lf 1679437)) (node (lf 8121147495) (lf 630578716770140168) (lf 8121147495) (lf 8121147495))) (node (node (lf 918828891648401540) (lf 7822230220953321111580) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879702699) (lf 864793390150582330) (lf 11879702699) (lf 11879702699)) (node (lf 134154915848402) (lf 1130525561656688652) (lf 134154915848402) (lf 134154915848402)) (node (lf 3326229) (lf 792708308187611144) (lf 3326229) (lf 3326229))) (node (node (lf 18143619768341) (lf 1116978477548781596) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953526453) (lf 1035933474525855808) (lf 12953526453) (lf 12953526453)) (node (lf 14967070879) (lf 138000118136864) (lf 14967070879) (lf 14967070879)) (node (lf 3260783) (lf 909804095509413900) (lf 3260783) (lf 3260783))) (node (node (lf 6375596059) (lf 11543593004) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 126457528238156) (lf 14161584323) (lf 14161584323)) (node (lf 60480320782378) (lf 138000521019440) (lf 60480320782378) (lf 60480320782378)) (node (lf 954875280248963148) (lf 82470351978518) (lf 954875280248963148) (lf 954875280248963148)))) (node (node (node (lf 4630585349) (lf 7822338305145354944536) (lf 999917876880851032) (lf 4630585349)) (node (lf 101166882275464) (lf 12885426230) (lf 101166882275464) (lf 101166882275464)) (node (lf 1695823) (lf 1103464381204840456) (lf 1695823) (lf 1695823)) (node (lf 1121531563521802424) (lf 792708304429285384) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1433735) (lf 837755297430192156) (lf 1433735) (lf 1433735)) (node (lf 11216124826914795126800) (lf 9150539925943575281722) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526963769429) (lf 134702925594644) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277089) (lf 972852292208869384) (lf 3277089) (lf 3277089))) (node (node (lf 118757524684936) (lf 918828887084285996) (lf 118757524684936) (lf 118757524684936)) (node (lf 34088820293658) (lf 1035944469373550664) (lf 34088820293658) (lf 34088820293658)) (node (lf 15369789603) (lf 138004682096672) (lf 15369789603) (lf 15369789603)) (node (lf 1035911486239457304) (lf 12348293140) (lf 1035911486239457304) (lf 1035911486239457304))) (node (node (lf 35736342700049) (lf 8264979113515059462196) (lf 35736342700049) (lf 35736342700049)) (node (lf 125908377182403) (lf 1026937270387376212) (lf 125908377182403) (lf 125908377182403)) (node (lf 132507192058063) (lf 134705074077790) (lf 132507192058063) (lf 132507192058063)) (node (lf 1117015861950873696) (lf 101166210138144) (lf 1117015861950873696) (lf 1117015861950873696)))) (node (node (node (lf 581639) (lf 1008889886529028120) (lf 999906876395864132) (lf 581639)) (node (lf 102266125508770) (lf 13690830902) (lf 102266125508770) (lf 102266125508770)) (node (lf 16175079629) (lf 1130511267736879112) (lf 16175079629) (lf 16175079629)) (node (lf 1157561459784024256) (lf 693629111553441800) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 11879456905) (lf 1008892084880998428) (lf 11879456905) (lf 11879456905)) (node (lf 16174686353) (lf 136351925076026) (lf 16174686353) (lf 16174686353)) (node (lf 16711884953) (lf 1130496975025029142) (lf 16711884953) (lf 16711884953)) (node (lf 3178801) (lf 909804095509004300) (lf 3178801) (lf 3178801))) (node (node (lf 120407194837147) (lf 864785693569187884) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732417495893667069982) (lf 1035953265466703944) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 61029942616163) (lf 1130500274633703462) (lf 61029942616163) (lf 61029942616163)) (node (lf 98965106786356) (lf 96764002959380) (lf 98965106786356) (lf 98965106786356))) (node (node (lf 11476983971) (lf 1080962874132201524) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106405347334) (lf 8486529214475047567450) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16175194289) (lf 138001863196740) (lf 16175194289) (lf 16175194289)) (node (lf 7084252369413516525592) (lf 972881979022753824) (lf 7084252369413516525592) (lf 7084252369413516525592)))) (node (node (node (lf 24740152582149) (lf 136349643374616) (lf 24740152582149) (lf 24740152582149)) (node (lf 792728653582860428) (lf 1035953265466703926) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14295916691) (lf 137998104789004) (lf 14295916691) (lf 14295916691)) (node (lf 3293449) (lf 7231862342004387381256) (lf 3293449) (lf 3293449))) (node (node (lf 46732801155093) (lf 8412697168098940895260) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557179428) (lf 8412670166292385923136) (lf 3557179428) (lf 3557179428)) (node (lf 1126021967331868874) (lf 1130493676758532122) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293511) (lf 101164465258508) (lf 3293511) (lf 3293511))) (node (node (lf 17594132414484) (lf 116559775957036) (lf 17594132414484) (lf 17594132414484)) (node (lf 4362469408) (lf 8486457149184428113996) (lf 4362469408) (lf 4362469408)) (node (lf 66527500755045) (lf 1130500274902138922) (lf 66527500755045) (lf 66527500755045)) (node (lf 1026926277217255488) (lf 101165136347158) (lf 1026926277217255488) (lf 1026926277217255488))) (node (node (lf 15369347237) (lf 116560312827956) (lf 15369347237) (lf 15369347237)) (node (lf 58829979623499) (lf 125359358771296) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056439) (lf 1130525565817438282) (lf 2056439) (lf 2056439)) (node (lf 810731500642664472) (lf 855785095410728998) (lf 810731500642664472) (lf 810731500642664472))))) (node (node (node (node (lf 1597573) (lf 8855301930079440338968) (lf 882809992917844030) (lf 1597573)) (node (lf 12416508069) (lf 136351522422836) (lf 12416508069) (lf 12416508069)) (node (lf 42336164282380) (lf 15435907174) (lf 42336164282380) (lf 42336164282380)) (node (lf 2040055) (lf 6493884492663606050824) (lf 2040055) (lf 2040055))) (node (node (lf 385041) (lf 810733701947621404) (lf 385041) (lf 385041)) (node (lf 11745452199) (lf 1008908577555415098) (lf 11745452199) (lf 11745452199)) (node (lf 16577716441) (lf 137998775795732) (lf 16577716441) (lf 16577716441)) (node (lf 3277079) (lf 1071957875511640072) (lf 3277079) (lf 3277079))) (node (node (lf 48930482233367) (lf 136349911810076) (lf 48930482233367) (lf 48930482233367)) (node (lf 16711622837) (lf 1116998268758081600) (lf 16711622837) (lf 16711622837)) (node (lf 6510329944) (lf 138001460477984) (lf 6510329944) (lf 6510329944)) (node (lf 3187075) (lf 747680004065902612) (lf 3187075) (lf 3187075))) (node (node (lf 10671579287) (lf 837768490630168628) (lf 10671579287) (lf 10671579287)) (node (lf 1017928978064244931) (lf 131955086458956) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 16175177901) (lf 1130525564072607792) (lf 16175177901) (lf 16175177901)) (node (lf 13690830859) (lf 101165404782618) (lf 13690830859) (lf 13690830859)))) (node (node (node (lf 4630683653) (lf 112160387203096) (lf 882809985267433534) (lf 4630683653)) (node (lf 32438747504683) (lf 123151745351734) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989319) (lf 137997836353544) (lf 6375989319) (lf 6375989319)) (node (lf 2105595) (lf 909801896485748744) (lf 2105595) (lf 2105595))) (node (node (lf 1695919) (lf 837755299711893532) (lf 1695919) (lf 1695919)) (node (lf 11879702701) (lf 8412724206189379584058) (lf 11879702701) (lf 11879702701)) (node (lf 66526426865689) (lf 16844898324) (lf 66526426865689) (lf 66526426865689)) (node (lf 3309861) (lf 1071931485487693832) (lf 3309861) (lf 3309861))) (node (node (lf 50029859676187) (lf 1035922479140749356) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015911211163) (lf 14227767368) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731139018789) (lf 1103478676735262756) (lf 57731139018789) (lf 57731139018789)) (node (lf 10200743943) (lf 111055640723476) (lf 10200743943) (lf 10200743943))) (node (node (lf 87046200935750735069642768) (lf 102266661453876) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377182341) (lf 1035944469642133588) (lf 125908377182341) (lf 125908377182341)) (node (lf 1080995317645164718) (lf 134706147819630) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 1035953267681312868) (lf 93465468026912) (lf 1035953267681312868) (lf 1035953267681312868)))) (node (node (node (lf 1122313) (lf 8486529178191163850776) (lf 130849266532422) (lf 1122313)) (node (lf 26941055131661) (lf 116555346772022) (lf 26941055131661) (lf 26941055131661)) (node (lf 131956429406412) (lf 1130514566271811592) (lf 131956429406412) (lf 131956429406412)) (node (lf 3219847) (lf 765686706262507528) (lf 3219847) (lf 3219847))) (node (node (lf 1543675923) (lf 1080949679992668188) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 105560230395968) (lf 3691421747) (lf 3691421747)) (node (lf 136904298930329) (lf 1130507970141470742) (lf 136904298930329) (lf 136904298930329)) (node (lf 3309873) (lf 1071933684510261260) (lf 3309873) (lf 3309873))) (node (node (lf 120409073901723) (lf 1008900880974020652) (lf 120409073901723) (lf 120409073901723)) (node (lf 864796144299262110) (lf 15301640264) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 61029808365607) (lf 1103489671985922086) (lf 61029808365607) (lf 61029808365607)) (node (lf 98963160465419) (lf 104460584468500) (lf 98963160465419) (lf 98963160465419))) (node (node (lf 1351717) (lf 8265060178308352278580) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 1035947768177016922) (lf 40136939708425) (lf 40136939708425)) (node (lf 974947) (lf 134703328591940) (lf 974947) (lf 974947)) (node (lf 8486204919017992585240) (lf 118753161953312) (lf 8486204919017992585240) (lf 8486204919017992585240)))) (node (node (node (lf 81000833945388945089052676) (lf 774704902646890524) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693858444) (lf 126450951569462) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569923) (lf 1103475376589717516) (lf 14698569923) (lf 14698569923)) (node (lf 3244301) (lf 828753600028393480) (lf 3244301) (lf 3244301))) (node (node (lf 83418980732527781374738436) (lf 8412724189696705167388) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1098979476296319140) (lf 116561118134336) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9224371956382669815962) (lf 138001058578458) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260747) (lf 999876089398689804) (lf 3260747) (lf 3260747))) (node (node (lf 10537353356) (lf 8486511174787770613804) (lf 10537353356) (lf 10537353356)) (node (lf 141300197695665) (lf 9150566957436944203852) (lf 141300197695665) (lf 141300197695665)) (node (lf 66527500755017) (lf 138000118366250) (lf 66527500755017) (lf 66527500755017)) (node (lf 1116998268757737483) (lf 6272631657866327261206) (lf 1116998268757737483) (lf 1116998268757737483))) (node (node (lf 99517413499013) (lf 119858847760436) (lf 99517413499013) (lf 99517413499013)) (node (lf 99739700883462732043010058) (lf 15033253984) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056419) (lf 1103503968992739416) (lf 2056419) (lf 2056419)) (node (lf 8412526029114077249560) (lf 972878685722574886) (lf 8412526029114077249560) (lf 8412526029114077249560)))))))
set_option maxRecDepth 524288 in
private def p38063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18f44bc8368a2b70374071911919f5456603080030205450e8a180aaa2af19f48aac7210db1454e22280c08013002410f91518c7e18f48a7c38906c145168a280aaa29b1c7434e514b8c8218fc2ee51498d3a451e38e8688a28b1a2c8538102a2871a3415c91418cd61b7a89fc00707a544f614490eb00a644ee02b8ce6a27301bc0388cfaa26f350c12e8d78a26b1c7c34c513382de329a87fc053006a032c08e90f380c2439605590e50cdd0026152800900ba2f962ff85f70ad2086a4bcc1a1034a06a40c48d7719f6335c6c28d17051201bc0298443019e02ac342865b0dae0a2431e836106d60aec355c5c91b0d090638c86aa8013009c88c802b003a190415290e304f2050431f863d0c760d8486d836906d6025c04980bd031206a40d2841702da10541c482270bba00241208cd919a6333c6748ced04ba164427389788483014c8798591132e164421e863b0482097467b8d4d1aa2139c2e48be48483346467e8c4b023a032c12040098012335a879c28f00e236646a58d2b1bee0974067844321d5002668b8d7719f636146c080cf051201bc071844309ce0022871c63d22650506320863d21c6050487982a521fe09e4899c1d704b144be2aa83d8a22f18f488b50f3a1e644ba898c2a106d144be8978da521ff18f487f8360a25f05046b990e304b6190431e82ad04f20a8412c802722323444037912f0d4a033c69b512f8c7a0a8412c802321b610dc86f80c10352382a352c28500aa18f46e090ea828305040c486a521c609bc6c4807104e2369414181a91c16437c0d28cf300a634dc06780ab0d0a196c36b825b056a44b631e8dc186d60d820a0c63d02820f3e152836882831a9487182711b4a370463680cd04de36246b981cb00aa0f3c0b691211a22012486d8095050601c412d863d06c20dac15a86d70cb610bc21386590d9a378c6fe8245006e0e3c0a08016879f34dc1e78dc118d90f3e35290e304de362488382a51ae6072c1388da5050601c431e836106d60f3a6e0c22d1b8143be38f86c08d4b327487191291a6e031c03686410d4a362413e912d035206940d08e0b19e63444877811d225d43be02990df21de4474055828b043a35ca896d0e322520a6c31e912ca25f08ac636512da1fe0d92895c7210d4d1a9664e90e3225234dc06390ef053601b412d863d0c7609ac12c8d53004e00ac01d91191a2205c403e867b0cb61a948958365017a06a40d284151c1633cc6fe80e309ce0532895d0e321fe44a6320863d04f609fc1509124a24f09fc892c1d104b11bfe38f86ee8ccf1c843434009829a1a9c355865f0cce1a1c37f80ab00120ffa871d0e31b81090602980710c7a4474055823f04822b4a891c6b1037d447607180532239448631e863b02cd438e31e90e31b4a445e1bc8360a1c743d46c490e304ba354c88b8d37045a31b402880cf21de0a0c0389107035206940d08e0b19e6344486f811d01c6447e055911d8d12446e331869d020944660d090d4a22f438c87a8d8900e218f40588281054a0a6c6b98da50396097412f8d53193a0124049816d06c20dac69b83cf045a31b21e7c3cf024633321e7c0cf21de01540de86b10d6a196c33186850d8219cc055820d00d20f3c6f951158416444e34f87190d8d44460818061221f1a6438f866ea21b1acc885c7210d25438e87a90e31b1143fe1bc8dc0a1c743e41b590ff21e601c488380bf05020a9414d8d731b4a01548715109884e1042883c63d06d1438e8718d36a20b1a840e5820b220719ac36451018a5e164a87fc6010bee06a40d284b0a1fb1b2487dc0ab0cd61a3287cc63d06c143de31e863b21d943d631e82a104a943ce69b90ef831218f431d818b031a43ba878c1cb041543be6798d1121db03940b550eb856a43a605590e78dae439638f8684a1c718f431d80cf056a1b5c36e865b0cce1a1435b80ab21be382c28c851b038205b487081671a2143860b78ccca1bf10fc6f950dd8c7a02d405b8368a1b718f405790d981620da286bc1fb215d435631e863b02d5434e30085f709590d8e2ff85f70ad50d861b180bb06c1434631e82a90b8a02f41b250cf8b0e189a866c2d30711432e30b857f0c4d4326306864b0c6918ce306864b0c65431e3068471099e125a862c46d09d9430e0dc837286431834173832106014306308847109a2125a85fc1b506e542f618e861105ce0c0285dc60d0c650b6631e8343068a0bb412942c785b20b1c0604087810e060a85cc5ff0be2192285bc2a104a111a614f825288bf117c0598468a16b006c01483c283a7074c0e88346a1670d0c1a381d121630a8412950af8c260c5c17f46398c9a18e2856c6c121571c7c36b43478c7a0d1a854c6f5214f1c6434f50a585ce0bfa851c0b9005907560e981d50c1542862258414a13f187c319509d889e030284dc61d0c6d42663068638a12f111c23350958c7a2b4a257c4af0bf612a2849c5250c91424662f84e718cd423e30981fb0aa5423632a8648a10f0e54843508b888e1462844c05901b201aa843c423210b11142065083840a07c401650818c321314315507f8be6192283ec3f709d541ee30085f30b4a192283cc3f709dd41de0768164a0eb1864315507388ea11dc01650718c56178c17b506f8b5a16bc055506d85661742835c2e3069a0cd2834c1d7053e086a833c2b304c9) (ReplayFast.packedGroup 6 0x35fc6408d870ac603440218c09012e14fc2148d7c8cc718f431d91b88cb7071c02a8289236637ec331820d0b921b0432d86d722620ada331c25b04ba43d46c0430b9226197c31e863b0616198c67491b919ad198e18589130cbe010400481410c7a18ec3318cf11aaa46e61508259005610548c1c0bd06d133c631d8053051233c405f82a1082a35fc68b8029071611042b180cf031a44641ec86f32272460a678c63d0c0217dc352c369035212c2331c63d1b02359c150825504b2096c0138d2b2232033c0c68d0906d201bc0d486a5088637da185d15100e2197c02080090282190431f85ff0bee17742b591bf19e246e4331818d019e0c2c2208deea38318ec2088427192146fe6b785c91aca156460d51a7819e033461f4913808200240a091a7122616448df80cf0cc546fe0a089130b2246fc8a891a7087a01cc020800906160634331519b8c7a0c8c1b046638c8218fc2ff85f70bba15ac8dc8d3486170154144863d0d4a02ac12e86890cc61b14878830b06c22e5618b82f71431244e8df9151234e01540a0843d00e60104144891321ea2e5468b818d01561a2433186c52336311c1168d871a7a156c0e3820ca33701540c680ab0d12198c36286850cb619bc08e8061000a361c2ad820c97c302ac34486630d3a042a5cad0f52335244e8df9151234e01540a0843d00e60104144864104b6244c13c822d1b0e311c2e480cd21d2063468b4913a252096c8df91a7028210f403980410012190431f863d0c7617fc2fb82a104b2009c88c91c10d4a033c67a85dd0ad634d42e4855b17c2244c60d83f701222e528e0c18d032633d28dfd1a7028210f4039865f0082002431e91bf19ae0a8412a825904b6009c6689119019e333c0c586a4a37f164467851bd8d9e46ee8aa82b699e3190431f85ff0bee17742b58cf1237317242ad8c1aa36f097463d51b5806601828d3c0091a2a050400480410cbe3354029843d00e60a2431e80cf031a02ac342865b0dae35bc2e491a6a367359c8d5c5631bc9197e32f91ab2365455e8ab80808cfb1c8433e50e9a1d20ada8d9c009028246c66b285591add46be06491ada2ea31f28d5c65f028246a62b1855b1bdd469e6e082baa34b33e48d1c55b1a1d46860678d14a33f03548cec0490125466e0678d16a33306048c4519780e201540e5809b048e1b0c8cac7210d9d451e8a386c4a297015404d5131819e34aa32fc0090bfe17dc2b991310cbe461c1218c1e972718f48b98c1a8cbf465489880710012458c0d290f7028201041448b9319f2072c04d86c30cbe1b3c123859122ea34225c9c641226208ec8cb827903be07dc8ca80090bee17fc2b981a521ee0504020917522962e4c8cc8181122546662e48dfa972718f431d859116c22b2c5ef8c1b180e05142e4854712220e9c0488b92a32f00242fb85ff0ae626428cad1310012458c2fb85ff0ae6069487b814100820a248949197232a01c463e8c7518ee026c067818b21f9465e2208c91232b097c4c85193831605c4055807f23231a1438f867aa31f0354217918d8096025a8c5c181012944c60d2863d226200242fb85ff0ae6069487b81410082190431f8cfb03021aac2ee8912a313010c04951878c7a2b3a489c63d0c762f845668145122546160218184a2eb11148ba513f887a11046f2466d8df202ac336868e8cd71b04364865b0cd619bc37b913ea307198c8c0c689015545fe05586850d12196c331866f0de644fe89f8064a2fb02ac1e9868922f71c74379516f834a441a8b2c6c90e1e1bda8b1c05500ae35928afc20d0807071412c409b83960832020c0090282355c8b191650136030c02081a522e235dc8b780430396069487b8cfd0526457c36186c90cbe19ac20186f71b3e45e6223916100aa45d46cc91779b2e45a62b1916ca2bf0a4c02a91688807458436786fd22be45d46cc859109ce091c201825b082e025a8bac63b221101068b2804122df312c0658d18808300240a09163008245c48b280c31b1a010c6ab8d770c8217fc2fb85ef045a15ac6d18d410a9a09e42ad916f012d45ce1218acca2df10bc2138d931b3214fc2c88c06808333648b280c30136458c0a091610012355c14980bb017a068467e8d1901c6032c6259151045a368c2ad804300aa190431e8d41038e083436186c90cbe19ac32e86f722de00ac1c58259002e09e40208097085e364a8b7c63b082a36646cb916d87220f628b2c14122c200246ab829300aa18f48b280bb0312068467e806f01561a2433186c51b46156c10681c5039609646bb51658012355c0a0916f22da45928b8c63d226145be31e806f00e233f46bb90d5054245ae0138258a2cb458414980550c7a02ac34486630d8a0da41508d77039645a28b1c14122c200246ab829300aa44a464290f500da35dc8b1916b22ca02ac8b6cd190316063467e90f719b145ae0e5829300aa1a2433186c522d308348b3c55b1b45458e8b18c84a2cb01b40c480ab22c7031c68c51618882365a8afc443088a36646cb914f8b220e44273840492f3158c1eb40098c7a0a94004818906d100260a08979001218fc31e914f051e01c4152863d043e089c1b0836906d606a40d2915f22c6458463b8c7318f643fc61851639a32350462590ff19b14586038825f019244f28afc44322bb11046f54979801244a487a82a50282)) (q (ReplayFast.packedGroup 6 0x48b621f8ce6a457363c1868cd8a45318f414d8b94a44f038c0c9807106660c340a5920d244b453435452238c7a35048928d76a43f487c688521383a2484a910c0bf08cd487e1998d88a43b10546cc46eb8e3a1baa90dc2971aa91be637386f8a43318f41368254a323464405552178d0e02aa90acd770666363a644c16d02e209c464452138c7a09ac12b52118666052a907c9910cfd4836071810297af2f5c1fb8b8aa41701c412251f9a3f202aa904c29704b1481e31e9202a40b0144065818d037a040c8a686b4a33b12cc294427181a609c48ce520383ae0a7c12c47e18fc203cc07b88f08fc3211c07c87e0a4030f7c68146d58daa005c8ffc70f0cd147f600d804323f7061c0b451f98e321a2a8e4c5d70b8146ee2d48572a32f11b425f848ca1c71a340554b179a0243dc66f495789aa14a2366c2e105f10b9631d863d05ca255c58b86cd21ee47246c78cdf00a6347c067818d232e02ec05e81a31b9a46ec6bd825921c600ac6ae8415050a3724039843b21d2171c2e091f5a3ea374a8ddc0cf00e20a0c8dd8dd30b82171c87491f7887e371a8ddc44323ed465e87b91c919be347c0c680531b1e18ec31e816b02ce009c0108029030e47ec6bd91972376374c8fb8437087a10546e451f7850601c406791f6a37717dc30091bb089e12c28ddc0d50181465e6c78d7b050601c4067863b017e10546e491f9054e35748cb81cb0aaa091c2dd86cf0b8e46ea8fccd8f1af60a0c03880cf23f2374a8fdd0f719be063406780530c7618f41978259012202fc14082a30822374c6e4807323f310f48fbd0e923eb17246e851f3843e369a8f8c2591af5472631f90ab070e47b2366cb171a021b34855c36b13264252366c2e5162e34044cb895719fa0a1c31f864123da0e0c8f88cfb2272472413c8cf9045a072c61d8247019a1b3485582b4a3e318fc4ab8b171a0247b41c183170476425450c91ef85c20cea8f6c63d16394726320899704f2087c67f516f80aa18f4878820b080633ea58ec993152d2c5e4ab82e5008233f458b830b23d2472258bc2bd23d21904871916f043e09e24abc2e512ae010417289570c7a0d841bc8cfe92af42544ab91ef13272a1c1a68b2092af47b41568dd106e217fc2f782290c8215344c982230bee255c58882cd163a15d42b78b1693270b2419282d5132626242c08994a3db47b48f7c2c9132d47b659090951b4e0d3454342e585ca42528f1cda7043e088c6a2825d1b1d42be8e08dc8865f18f41974d5183a2095a5cac1a106d10cbe12b8255004e02ec86a42e585ca0cbc19d82e3150d0cbe197834b0bde180c2ff863f0c822a1c1a68b21172a42bc50c91e3064a30ac1c382d51852153460981e30b0235428f1c63f07092e5631f838503be2e52349c5770c510b9619b833905ca0b8c170823f0d26478c0208c3b19fe08bc1168cfd04ba33da8f1c25b1a02314c87b8cdf23c6322c65c8d1f022e43dc66f8d1f031a32e402981030d321a7c38f87190d221b1c8f690f1007a35741108d44a3c7098412f8d450456363a349d1e31a02347c87b8cdf0196047434950f7833e43da349d1eb00a2096c030866f0ce21c7c39086c10d2643c46ae91ed1916098412f8d45043a363a8f6c63b0c7a32e407e816d02ce05a4057801b012547ae0198cb8a3c70144038863d23d201048f18365017a06240d281a9199e343467a80cb023a040c34c869f0e3e1c64337868b015610fc21d91b91a11478e67f8317135501068f4863d0342478c0208364a3d30aa48f3c29b061501060d0863d00820b0c1b44041834201048f2c2a9220d478e0d0863d055a0c2c1548368a3c310bc04b51df8d261c8433851dd85c20cda8edccfb0b223422848d09118750af615e916ea3b317fc2fb91c4a3ab112406051d385060a146aa51d1889e14628b7c2ad22a10af687a82ad0c7a0c2c154916f220e02f40c481a1035217142e091390b8e474411391a706c20dac15e86db0e3a19cc8ea8cd718723344676828300a2474c87451d5a34e014c8ea8d171a62349c141843f21d1475602991d7050643a48e98deb18ce475470451d780a6311c6c38d7f23ab04741f28068a3a710fc21d8c5b237237928e8c5ff0bee15ba8e7c0d1231147368e691cf18e205bc63a51cf82ea05c465051cd994633d40b98c76a397033c63b4ca7994e045c66951c98bfe17dc88391c7817a47162b785c4a387016c0d281128ccf02ac33386cea36f1c7c3664be197c246dc64051bf8a4612b28dcd1c119ce00c408e8060a36b18ec20891c1082e46be018807ea3371c74362513d99ae32b462391318232040a5f0c26304be34f25c9c6b513231c74339491380aa46d2331c11d0379197e2208d648cb7014c5f0430b8c7a0d8432d80091226359c0a080410cbe198c6aa80711aca11042fb85ff0ae646bc66a830b0c8218fc31e836b1a2a063489e85dd1ade090c2e485591599196e8a8830b1226197c0a080410012190431f85ff0bee466c32d822d0bba15ac4c88ce918be37ec2e4855b10d204746954991a3522e4c4c89175225133c617082f6972746a43318c230b92461c1218d868cb70c2c489804100120504320863f0bfe17dc2ee856b0cb6352c6a886630b92156c13c8d3d1726264232dc5ff0bde19042a682330cb6198c13c8cf10b9216ac6c3825d132133c64cd825d04c6) (q (ReplayFast.packedGroup 6 0x335c1998354880749140d38ccf00de334406580bb0c7a095490c825b24ae31ca1b7c06f0522062405e80bb0c7618f420186c90d821b14387871f0e3a1a3436b86e101560d4c1998cd704b20954015825b082a0ad46748cd9087a48c21abc4411a4d083e1078c8906de48dc148830d19420d5a856c0bd017617142e085550b8e42b41084357852249140c480bb22de1b1438e86e106ad49a605e80bb239148de91b820f1a3d496e1498051019a02ac34286890e3e1c7436b86c5057608342d58b20a4770a1405e80bb0b8a17042aa85c7041a42b685682baa46f02ec107836f191202f487c9237050a0a2c1498d191a2e34dc87a82cf0b8148de05e80bb00a218f468e83791a3203346a18d370b8a17042aa85c705761b6c38e86c5041a026c91d520584b2345a6a1c5a906150dbe10792451a8644741b78cf4a23b06a468f436f817604041078d431a620dac64480bd0c7a43e488e836f050a0a2c149920524550dbe8f88051246e0834364870f0dee496c6e4843b06dd496e05e863b082a371c1c5843f07b148de05e80bb0aaa17146e9855b1ba10dbe037818900a21a3405580cd06dd44768f880e30312014491b911d041548de05e80bb0c7a0a1414582931b1e48166bd8dd304aa0b342e0511d8d921c3c350810a9a873224107924519ea0c341488ca181c60624028810b0d3e1c64363923c9913083c68a45b18c7618f491b834d15790d4631d8b04841f083c1a885b11912445c6ad4c8986a202f405d85ff0bee471418545b1823a032c02885b10d6a1c74339869d00c204740c48051000604122d8cc89023a032c0c48051037a05b465086990d3e1c7c38c866f0dae1a2c3638061005e00040028031006e350c0c480bd015e02ec14282b5057602ac106825b0b8e16c404985c11939350e0578c8524d2364a650c189023a49140288d43020a037c6504d438312038c0824c898352047406592450312014488b8cff1b72038c6448d4324de46ba644d24519fe01bc08e80cb031202f40289213191235e40de911d05161adc0558719087610fc34091b51b6146be028925a86a3083c08e80cb248a0624028835124da49949388d011b1e038c90692050d3205b40b8871f235e322c337806304e200d46a2527183120d44936811d01960a44888526d86a24914107811d19f2038c1a79204a2b30ccc1a94351a48a083c8ac8cf91aba0d3c1a8526793221b6a1a8d26718fa491467c820f023a032c0c480bb00a218f40de925d0d6e0d4419987191aaa1b7412a921904b60ad46ab5267a48a33e4037820f023a032c0c480bb00a218f40b881bd24ba1adc19987191aaa1a0412a825b006201f292ec0e300de49728acd245023a032c0c48051061a34040719159223705b488d81bca2b30c34936420f8c7a0dac107836122b20c34933926da35e491468080e3023a032c0c4805124da018c937c66f0e3e1a64082526d815e00bc0188037191649a46e251f1817618f40e281cb23e146be8d78dc507be371a8d7d2451a02038c037811d0196062405e80af00a2041434c871f0cf61ac493581bf0a36118420b842f235e322a935c16f197149a62178094a4cf491431e8361061a3404071811d01960624028816d24ce06fc88dd11b0d69499e92281830c7a0d841868d0101c604740c480bd015e014428d81050d321c7c33792671b8e0f7c230842f1b89499e08e80cb24c30144034515986d618f41078361023a49140c4805119f2357403780e3069a45640b6925d8296474e88d86a8a2b3491467c863d11820d3e0b78caa841f04740659245031201441a7820f19f201bc90686990d3e1c7c38c866f0d16456405591d31a72496e01a8060a3a7032c057805100c200bc0188c7d04e2024c6ab826f23a5495e0189260a2b302f405d85ff0bee197c8e28d72841f047406592450312499492b8cfd041e33dc909925b19f5083e08e80cb248a062405e80bb00a2071c888915905261c3c68886c9041d495e0c4926524ae04740658051241a1a6438f866f24ba32140188060a4cb0474065828522214976028811d0312483434f87190d8e1a6438f866f019602f405d925d222201841498005006a497c107c20f24c715542e2526182e201f292fcd892426354a92ec11d0312032c92dc28b222149662e28da4869f0d3c922818324af014408e818924ae483434c871f0cde1a7c38c86c7023a032c0c480bd017601448888061050a0a2c1498005006a488c10792190aaa17146c45257823a032c922818901764444142828b19fa486467d434fa48a060c0b6811d019606240288cf900de038c906869f0d3a1c6438e868b0d52052c0a6834f22ea359a1a7c06f0312139c6b581a91aba42ac1a783fb0155495602890f2a4a70a341418d8ea4a310e46f5524f806632aa926c051006e0fac031524b852a3622924d2070b8e35fc6cb8d271b8e0a34066924786da0aea922c1a3248743dc920c5f70c0212c2897c0bd017602d431d8dc9082a371c015838b225e086a91fc3df07a5100e05d863d21e2082c2018cd6a47b02ec31e90f1041648ee2018d16a22301448ac870f0d92082c00880052221456602886770d42456291cc44321bd451e8a38210a46f18ec53552358e321b8a919d0f719a2068466f836d034633b491681890c7a43ac12d832f19ae090c54c5231a39233ca917d21918e5) (ReplayFast.packedGroup 6 0x6240288673228637bc8968c9b087245d46fd467385721b6412f8283041e171c922920722720624028866f0ce61c7c38e86850db602ac92492470872322c8ebd1751b9145be08e8cd3043e33728a1c0af00a201a4926806107ca375c01791e119211b661078ccf0b8e481c02f8d850352069c8ad8d7b19ae491c93391d6857319041078ccf0b8e49149039139031201448f8827b22ea0ae46c28d7f1b0206a421c915b21d10ae6320820f240e47c413d9175199e171c92291390312014414186d9035245bc15c836d1a0e342421c91428db3083c9229207227206240288deb1bee10e487442b9850618fc320820f240e47c413d9175199e171c92291390312014431d863d070e45bc1b6833322860ae45498a970db61b641fd871d0e4237ec6f286730d9e0f94122800500c947c61078ccf0b8e481c31f82bd070e456c8b7836d12b545be0288dcd1ba2371c0d383e519be0adc08e86df00d21c3c33b494986da0ccc4a44ccf841e481c92280bd0c761904667843b087e45bc6bf8de51bde45d484391c1030609ec6eb817104be0fac43f4ccf8b8e49141079207227206240288ccf22b602ac87c86850e3e1b5c92391f2a2b7494c1438d7aa1f302ac87486850e3e1b5c9238d7b04ba3512667c20f248a481c89c818900a243e41b5915b0506333c055515b841e0694903818900a2017c66b915b023a49bc8eb512da40e361c14180ab0d0a1c7c36b9247057644b46e851a3a27233ec0e590fca2df10fc68350e7819a175c68c50e1817618f40e281cb2409083e05e80bb23b2083a86fc0ab06da333e87382ba86df0b3412a420f841e06941b786838d060a4c14a8d5c8d0735cc1488dd286df1a0c10781a506de49140c480bb00a218f46678d731a2234dc6e98e0b21be01bc05586850e3e19bc35c90e11b12096412a81c503a2096c6a9803521fa01940f385791c1d43869228d1100de062402890df01561a1c39086a7017a18ec19990e10296053c00184e71bfa104420b919322bb45d464e4ccf8d06083c0d2836f248a333c6b58dcd1a1a45bc6c2833322ba45bc6c281cb248a34340378189017a014431d80ab0d0e1a24390871d0d9e1bcc12485911bee10546f5838b072a158c91f8ddca2df4914686806f031202f405d80510c7618f412c802b038a10546fb843d21fa158c6f54ccf8d06083c0d2818900a218ec31f844323460e1c667923100de02ac344871d0de645bc8f88d151aba359c92b8d56a4470db458251f1a46e18fc0d28387017618ec31e81c5038e47c412c92231a2e360492bc36d09ce2c1291bc4430312014403780ab0d161c64386863f034a0e1c92d923724ae34ac27385b0a4b7110c0c4922f1b9148de92b836d246e16c292bc06f088618ec582925b246f139c6cc52318c7e083c0d28387088649140c480bb0c7a33e46808cf519fa33ec1b682590f02071492d4ccf8c7e083c0d291a3070e110c922818900e2333c67c8d0119ea33f40e5836d24b5468e2218683248a062405e80510c7648c41728cf9234644e48ed80ab082a1a248d28d0707160e5438e8d030de648fa8d1d245031202ec028863d04b248640e28c7500da468c87e523188861a0c0c4805100de02ac344868b0e3a1c64379870d199e45bc918922f1a5548c622186830312014403780ab0d121c743798ccf22de1a2c38c870d0d0a1c7c33d80bb0c7a48c42738d8104aa486412d9257192948c60c48508a45f139c284522d8c7636042738be2a2df02f405d80510c7618f420a802b07160e5412c8d7d1aaa41bc6bf4ccf88861a0c0c4805100de02ac34587190dc61a2438e86c50de61a1438f867b041e069405e863b199e104420a841707160e548ba916f245e48b46488171236948be0378d6118fa00dc0b8807ea45b01448dcc563013545be0288d151a4e348c837c563247d333e0c4863b199e32846e44ccf8c7618f41998abd06b22b4c27384e50b1e359c370c30f060f0c1c2f544038c7618f42018d1e8d07083c0d2836f248a02ec31d863d019603340628cf51a3e34c469b8d1918ee48648ba8d17080734ac199859109ce2aea107c36f041e49140c480bb00a2333c66a8ced00de100c91686e119ae41bc67982930d0643f406680c5245e3362837c20f248a333c1b78ced017a18f405d86e119ae335412a922d080601bc0c480510b8a17042aa906f21fa0a141668cd8a1fb43f410646e1841e0dbc676922d19aa100c9228ccf00de062405e80bb00a20a2c3708cf30b8a17042aa820d0d921c3c34680ab20df03342eb8cd88dc3083c66a828b06de33b49169245199e18ec3708ce91943139c644c59117d11b869228ccf00de062405e80510c761054673838b072a158c67183df07a61bcc38e86890156032c668436f841e069c66a81a919be334405e80bb06de0db485585b119b248c42019245199e01bc14880cb031202f402886e10d921c3c346867701560fec22091b919d11b86148868304190dbe10781a719aa100c0d48cdf052202f405d805106de08342aa85c519e61a0e2b18ce6880702ec31e81c50396096466b436f80a2083c0d381a919be49146678cd519a2032c1b7806f0522062405e80bb0c7e1b24360870f0e3e1a3436b840324560e1c15d91ed0b8e41bc2e08cf28807069c1079245199e33540d48cdf05220624364870f0d8a1c7437086830806)))) (q (q (ReplayFast.packedGroup 6 0x19b633682b9248a06ac88b81491b5919b610782b9029219cc9038d7f248a44e40c48051034a371c199828d015619b434387210d4e1b3c897814b00060044122825b248a083c903913903120144055868d0e1e1c6c34587190dc61a1438f866f02920ae405780bb0bde17fc320863d1be60d541b582db043a48142e380650a9a16d42bc8ac88ce702f405d91c9247237aa336c20f240e05246bf81a51b8e0a34922913903120144055868b0e321b8c6e3828d06660d54693863f0c7a05bc0da81af15862054294813119690526922820f240e44e40c48051225e450c0a48d1119f648c414780aa82933234897820f240e18ec31e81490cda2aec33981a91af6374c92885911b9119ce8a792408cdb05248a78c8d0312014433686730352447489f8cde8ce7453c8a1912f248a083c9039139031201440d581410ce602ac1478dc101c6335a339cce30cdb453c8a1912f028648fc0d48dc124950526926914f191a450c8979245041e481c89c818900a2052433680ab24b24902336d14f191a0ae4922820f240e44e40c486870e421a9c0a680e30cda337a0a4d24d229e32348a1912f248a083c9039139031201440a486730156370492cc1a924af35ec1478dd29b83083c9039245031202f4028863b035605041478d1719ae361427391331b021a7c20a871907160e5437a83d107be35f2339cc8d03121a2438e869d19c614040d4911d226619ca671c6850e3e1ac48a782b9248a062431e81ab222e3474671811d1b8206f2671d14f017a18ec67684e719d210548f0839519c5453e6469143225e49141079207227206240288101034a19cc6bd8dd3051e02ac34387210dfa49448a78dc8a4a3491410792072272450c0c48051191a44bc6e98d7b051e02ac05e863b082a47841ca8dc4a49b48fc0d4923f034a4902925d23f034a0ae410791172286491490391390312014405586890e3a1a7468e913319b948fe646926b1a3d48de05586850e3e19bc0325231a25e491405e863b240210548f083951a0548be20b8410a3e30464082513380a204740824c8da48a083c903913922860624028912f23c602ac34587190e1a1a2438e869d0d0a1c7c3588c8d240244cc6c08d1723e2083c903816f195944ce8978c8d24020ccc10782b9226648761f29205844636f2899d245041e481c89c91430312014489791e301561a1c39086a70d0a1c7c33782b9043a01940018035029644cc6895201841e481c92291f585ca476c68851f38b2210128f8d1f1248a083c9038cfb031201440d38cd7023a483492e834d037947c69178d84a3c70a349254c8da28644bc922820f240e44e40c480bd00a218ec208842322ea105c6468d891afa0a548f080aa991b450c922820f240e44e40c48051051a02ac8f08d03191a00c48c98d22a3c31a1438f866f00a245fe01b83df00c9450e897820f240e49140c48051088210fc36c8d111b12050470591751ba6069c64e83331a6e33cc0b8913f823a4972897d269057144b688b8db88cdb445c66e42b9841e49140c480bd0176014415c8cfd0cda363c0d281a90012346466c8d9f0b8a047407185551b46365c1f2843f020a42a41eb466d841e481c15c8d77248a33f431e83330cda368c6cb83e5087236648ba8d190306321445bc171116d19b615c866d1b2d42be2c88ad2999f0a341998013002a05441fe82488cdb4914107920722720ae46bb828d0312014405586890e3a1bcc05e863b1b460f9433683d307160e4490e466d817a02ec2aa855924b10c461f286aa857319b414380bd01760c44320820f0b8a155415c9245240e44e40c4863d19ea345c69a8d2706660f9435584391a5645d413d8c7704be252a355c05122fd19b6188820f017a02ec2e285550572491490391390312014488e8d171a6a349c698828307ca10fc33683d686230ae4922820f240e44e4028863b0012456c3558311041e481c00482b9248a18fc31e8cf51a2e0e1c650c33315310c4615c83111a6d222e1e883df1bc50c460289245041e0ae4004920722b6222c89c8189017a18ec8558d170b220d5c05586890e3a1bcc1888d09082a341c592c38b072a48041e8431186660ae410792070c8218f468e821f1a2609e412e895086130c4418485ea9117481c89c863b0d5744746808dd31af63734650818923ee02ac344871d0de644ba15cc20f017a02ec15c85c10012222c355836d23e91aae15c820f017a02ec2e080090c7e0e1c44586ab240e456c92291390312014431d86410c7a333c5928d111b12487c4a48a93152e09ec87583fb22ea37f2592d245041e481c89c818900a22c92667d245041e481c89c818900a2374c592d0eb0b5b16b459046ab817a02ec2e091f5056647b4159863d153202f405d85c1248a083c903921f04861aaa445c63f041e02f405d82b90b8200241c3888b164a481c1b691e31af5222e1079207017a02ec15c85c10012456c31f8387248a1904592836d199e340403a8171030609ec4454ccf817a0db46e98ccf087a11048574ccfa48a083c90391390312014487446d9a27e37cc21c8dfc8ce737340d38cde8573333c922820f240e44e40c480510572096c36c828304ba097c89686730352382464b914322ea19bc6fb871f24a245be34280aaa25b083c8b781a71a9a087c6dc467385721b6412f825b041e171c92292072272) (ReplayFast.packedGroup 6 0x1b3c122858f1b4a45fc12f8395193a10a4209458f8c760524198c44501b648c420a4083829218f40418331240e0f3c6bd43319bc2020c272830f2472065c037863b0662163c05f828105420a5c20a8dc71aba363c1ca8563019a496c6e2458f86620c3c31d863d24ed13960a08dd28663020c6bd8def1bc236246aa8293061e18ec05f8415072a4972041c30f1bc248e40cb806f00a218ec2c780bf050210541ca8083240e0a646bf8d7d1aee00dc1ef80cd246d020e187863b0b1e02fc20a802b050218f4370829704ae020c0e6d17524d9020e12d8de10c760c3c20a839509ca48e40cb806f027a014431e80ab0d0a1c7c337917f22ea020c0c191cd1181020e037805101561a1438f867b0c76104420b81450662020c8da8c7d0ac607328bfc0511be645fc6f146e19bc2362437080c50805163e1878de12472065c03780510c7649e42c792071afe478c055908723c235f293cc1490c7a030c062840304b2008c8a9458f9bc20d2c341863b061e48e40cb806f00a218f405586850e3e19ec2c786e124ef09640159275888a1052897c03101011b866f0923900de065c1a5868300a202ac342871f0cf617dc31d830f0bfe15cc31e8d7f1aaa158c567814508061114018922f00fd163e037863b0c7a362412a825904b600ac0e884131aa6105c213803501023272187c4e7225e49d4273830f1b0244bc1408de12472065c03780510666163c14c8d99019a02ac34587190dc649da2c7cde109ce37f41878d81225e0a0491c819700de014493c84e71ace18f41998ad30b1e13940cb868b0e321b8c3708358861f44bc1408de109ce48e40cb806f00a20a8414b8dc91b320334055868b0e321b8c187927786aa0db4695430f9bc248e40378197225e0a0402884e7052e366406692071ace37f41508dc909ca0cc48d581cd81561a2438e86c521fa08440e6830f0bd544be6f084e71bfa44bc6c0828f2472065c037805124ee49e605580cb1a5549de6f084e7225e36040a4863d240a1a34387871b1bfa0a3c91c83331bca37f493b85c70b6a15646fd52778c7a2b4c2ff85f715aa16ac2b48acea4e737f42ff85f70c7a49ca897cde109ce37f491c819700de44bc06680c51b32486464a5275a3d23722939c57323662b3a91fc5610abe17aa897c0510c7a481c12c8d67038a0a4c8d990fc9bc301bc0a480510c7644bc6f0923f089a464c20a8deb1b0a0e546ee803707be45d464b80c524d60a0414e82a71b3e35ac12f81cb048a0194938c9910da149ae22692118c76105401292110b8148fe6f0806f00a237dc91f8281053a0a9c15482a31b3e35ac6e68d85019a072c0ca926b1bd549be1fd9094a4d710e487e855d1c1148fe2248de11bee01bc0a4863d0b82175c6cf91d71c12361491f82830b8a15546f59259819a10e4188523f832a48fa92bc3791b7137be0a491069bc3495c05f84e7032e44bc037863b24d6104421192591bc2375c1f58dee9bc30f941ef8de0a4db03340628c84a4bb065c0378051080635fc6be80c5006210fc92e526b854e0a741408d991ace37ec6f29269819a10fc2ae8310a4bb0f7c91b525b87be1aaa92bc4e7032e01bc0a480510c7a495c22485c10b8e175c8eb92511b9236046cc8365019a0a0c1b582bb0dbe1c3c34680ab087e3792928c63b24a1496631e8aa8a4af139c0a4863b089217049259251882a0094908524b829211242e085d723ae492c060805d23b1475e31e82590046475a926c0250829492e6cc8d81069618fc320863d01aa34ac1c38c9504f6491612f8948a42318ec9008410a3af190431e825504b203040e891d2a25f44bc90880b70552475c6e65211829218f4908923f86d23732908c63d0666475c6c2802304b144be0a2814700de0144897921105020a7415482a30daa35ec8fb8d8f018a00c412f919100f9484622481490c7617049088411082a116c918c0250181484689784e7029218f4902c3691b91475e0a486410c7a0ccc6c282a304aa09640e8844923ad480622d80c0a25f139c199912f1afe464c6f251d78b8203042eb91d381aa09fa8c9c63d05460964015863b089a10528a7c55521f944be199843f09ce01bc028863b0892439c6c08d17080610440658031082e464c140828705721702873c4490bfe17dc90382a32389083e1518258829302ec05e924502920334062820f19fa31d48ba91c92401337e2e085d71b2d32268ba8c968dab373464584e723ad100e6c28c8109ce45d46c042b98bae35da107c149019a032c68c820f222e3472107c1490196031463b91751a56083c9038d17057234dc2c8863b0c7a347c2018333071e2aec69183f5085e2ab2201c1490196031463b91751a56083c9038d17057234dc2c880cd1a32027c92291391a3e100c1998d31034e334407186d5043a344a36ac051006a072436a82488573052406580bd0176439c2e04149a48a052415c8d068cdb32246e442b98cda337c8978149017a0ae48a1cd270db205c48e0513f8a36118288ecdc721ff18ec31e8dc186662af2347c68f0155338e199863d215d337e0d381a9029249141079207227206240288d2719ce337c071811d23a5337e6738d7f1b8e038c9084c8d8e3a198215cc66d034e06a415c4673a3c6495a15cc16d02920ae4922820f240e44e40c48d2719ce35fc6e38171051a324413890ff1a91)) (q (ReplayFast.packedGroup 6 0x95c14b825b0d7237cc6cb8dd7006e47048ab91e68d7311046f1915d22fe00dc90780808abf18ec2258415072a05241a5813d0c7e35fc6be844107be36248ba926b1902060c14e8d17070e05c46bb836d11850ae631d844b082a0e541c5802500560d2c028863d0572481c8c982590d060a5c05586850d121c7c38e866f0de645fc2af92191ac9157e02883d107b20f7c2b18d60857318ec0a4844b082a0e2c0288d7f0abe1bcc38e868901560a0493591e2839b020c15c86d91bc20a540ca808300de014405586890e3a1bcc0e692071b0235fc9038391088e157e0a480510c7614641e883e31bb907366f08295032a020c70481cd0abe37940ca806f1aca13a414a805101561ae405b92198d121c7436286850e3e1b5c33782950292014431e8d9723ce096c12b8027038a07441058d49061a46bc67381150225479e14a82b506da349a35cc63d04aa096412d81c503a21a2438e86c50d0a1c7c35c829500a2352401a81e5041a082c16f923e8abf0a54037819500a202ac344871d0d8a1bcc2af8d672366083400a83d88abf01bc02880ab0d121c7437981490c760e442af91e1017e14641e883e31ad3148c6b451e18d0e1c8432e806f00a218f412c81c503a234e401a801701c232aa2afc39100a202ac344871d0de6157a187c1c521f907360378051015618f414b92130daa095412c825b038a07341878de498f7036c060430f8d0e1c8432e86850e3e19ec03780511a92324401a830e839b01bc02880ab0d0e1c8432e86850e3e19ec63d80351912359c63e8391039932260288c8898f71a1c390865d0d0a1c7c33d806f00a2352c63d8391006207360e6807c9c130a54037819500a202ac344871d0de636046aa8d7f00a245a26f0c083057237f436c8d89240e0d2c341819500de014405586890e3a1bcc6f981490c760e446f083e31c0e111c29185189bc301441e849798d121c7436286850e3e19bc6c492071ae60d2c341814900a218f492f8297038e46bc12c820b022a008c013830d022633ca15cc19500de01442278979240e0a9c2e08d7f22e23784379871d0d1202ac14382b892f325e48af91711c1146b61869110a2e3374c8738d7e9ba710e46e9515f850e0a446ab4e09889e0654037805101561a2438e86f30d8a37846bf8e09225b0a8c931506f8546475a704c0510c7a35946bf82a322bd378631d8149089e14640288dd307220f641e8855507c617141518ddd8a46360a6e9d0e71b0125e622786e1853a47221fac0e3060f0c3432d40839bc2020c1838deb07ea25e42c78dcd0dc2062c69846e19c161b84147844100de01440e58c898ac643f22c7c97900de06542c74979818a32222c7ce0b051e18ec6f5844100a202ac342871f0cf6163c6cf9175088a222c64b458f9ba6382c6f58441051e014405586890e3a1bcc2c78e0b1bd6110402889791ad50fd66f080831c160c1c6f5844100de36149038d6b0526158c70483f51b9a06546ee4e098106361418380cd24f20a5c6cf4ddd9ba61aac6f54dd38c7637ac1ef90871bb90c1e0418307019634c26e2c55915952b562b18aca8dab0a5c90c4307810637dc18386d51b991b866b5912d00111b566f080830616052431e829b24ae0d921fac14922e10c1e6f080831c160c1c9038ce31b090c1e6f080831c1610f4037819500a20a5405586870e421b3c6b583071b0a164419981cb04910c1e0418d6b1bc2382c21e806f032a014414a80ab09d20fd46cf83070b9238222b0c71d0de645a22afc56307b10c1e14a80ab0d121c74362863d21d2096c12b81c521fa082c2b0855f060d0fd634387210cba1a1438f867b010601bc028863d052e486412a8259192e096c0e28031061f44bc03e83f5039b050c00b40839bc2052418780830dc2073456a80c50daa0a94198800895ab020c6f0830f0dc20734272828f2472065c03780510c7602ac342871f0cf62b540048d8f1b8a1b52445c25f11152b5618786e10b1f05241aac299066107360cb806f0666163c14c81cd0c76163c05f8415072a0e2c14c828d047648e402886410c7a02ac83786890d161a3438e87190e1e1bcc371871b06aa45d413d895115aa16d46e982b31b2d2b5631e864115a618fc2d585dd15a9374e02885b507a60acc1ef8d928b1f163c0a4805d0186454a2c7c28d047618ec91c814900a2190431e80ab0d161c64371858f06aa45d48438dd304f62b544a882b31b262aa41ef8d96a0df48e4146805101561a1438f867b1b4a18ec8ae8dc584be1114445d22f225d1b86041830f1bc21b844458dc5018a1b5414d81cc9b8b378418780830dc2222c31d80bf082a0e541c582812472065c037805101561a2438e86f323ce378427280511b8e35748378dc4911718ec05f8415072a0e2c14085f70bfe15cc11d9239032e01bc028863d06960ccc155888b015603148e0915d159e158c8d6488b8bee17fc2b9863d11162b3c56985ab058a2b52445c6890e3a1bcc91c8051111637ca370c30f02921b8419881cc8dc3020c6f086e123c248c491c806f032e1394147805101561a2438e86c523720c2c6ae52318616371a8f0c58f061d0cc631d83308dc337841878083032e01bc19986e10c7a2b4c2fb85ff0ae62b3c2d58ad50292374e22292508dc31b84062915c8dc335cc0e5828d0c7648e402880ab0d0a1a1c38f87210cde) (q (ReplayFast.packedGroup 6 0x1ac4337863b0a32146c2918d271bd204a40df91af02da05c46a482711921020e31d81490a3201446f985230d72020a15cc009029218ec31e82b912f2036c55e87af01820ccc90d4979832a01bc02882b90dc21a0c4bc80aaa36b036c6f75157801214224bcc009029218ec2ff85f70ae6350c8bf89788573112434182b9032a01bc02880ab0d161c6438680090bfe17dc2b98cdf001218ec8ab917f8ac62f8a8abc19500de01440558979801218ec31e8dc112f138263788dfb8e421bf26f7c2970181350e31d85ff0bee18f46f9857317c62af45f487af0b560ccc5f68d7f052e350a6f0c05101561a1438f866f00ca001487e4d438c7a0954168c2d10181337e2848d6a86df012c04a42b9817e002431d85ff0bee18f46f98573157a2fa45f183330b5635fc1b78bec8287355436a8c7c81070f441eb838b072243748d98dfc8013052404181430012030c06580cd1a3e346414d84471c05002666f80091a8600240a482b899bf050c00484e506ab0aa46f74009828600246e342b98c7a04fe14d83688013020c31d81491bc214640a1806f00a204fc15c8cdf09ca00242208d8f06aa347c14483e3031604a46e5c0ab0d0a1a2438f871d0cde1bcc031800707a1337e0a4814300de0a9c2e28e090aaa49ac8ae91e51b1e494c6e892591b910ae609f8de10286020c0378051057213942208d6919be1bcc38e86890156062c1858d1e857318ec04181491bc214640a18d61057210e46e583e31bf60d5415492109b97378409f8d61057210e40a1813d0c82476415482a31b1e37246bd9175191609ec0c18d1f02e2097c43f4d618bfe17dc14091c48573020c31d81491bc214640a185ff0bee0ae41f18355055247121aac5231b950ae66f0806f00a20ae405586850d121c7c38e866f0de635841e842b98286062c8ec82a91a3d04fe0a48de1028601bc028863d027e0d5414c82b909ca1b64704828f22ba02ac8ab9204a2bb18f40c583691a3d455e1c880510d121c74379921d07a13826903863d06d235ea15cc299239104fe6f08143010601bc0a48051155e13942208e091ad21bcc38e86890156062c09f8d2b1a3e0a6c198413f8286378455784e5088201bc0a48e0900a2020c6b486f30e3a1a24055813f028e062c377871f0cf604f431e83ef0572073403a803100fe0fdc0c188be9ad3110431d81490a3201446b4838b072243748d98dfb07ad437631d84149c130a0434180db1c0743740604d69888218ec0a4851900a20f441ec83e30ac635a266fc2890526355a0a1c1430196337c6934de3861a376e2c88a2a99bf050c06580c518ee033468c81cd0666030c0a48de107e245d415c43f180ba0a6406042b98bfe17dc31e8aaf0ae634ac69b8d150b222b520e6cd170daa31da0a1c0830292190431e81cd04760ccc15c844b02860fc466f83551b2e470403a825f04f6254266fc083089608ec09e86410c7a337c5578d97238201d412f827b1a4e060c0b8887c99bf112c09e863d238201d48a1818311810fc60a1808302920ae40e6833308820fc445b894b854e49aa45bc63b089610541ca81490a321044199823b069618fc320863d155e45d4291845704f60e1c45b8aad154a252c1598a8e955b0f8c1ef8dda916f04f40c1863d1b26321468c83df116d0fc631d8083089610541ca8411027a18f46f1842722ba0f7c69b8183116d050e31d808302920ae42258519082a0e541c58411082e0734146819500de014405586850d121c7c38e867b0de60fc46eb8037028635941aa8d972382097c0404143857218ec041844b082a0e540a4851907160734146806f032a014405586850e3e1a2438e86f307e2375c01b86870e42197433d81cb002e050c8da43f180a20f441f183df0a46376a15cc08305720e4c6f28083039a0ae41c9863b029210dc28c83330c7a10f41f883fb155a380c36c82a719bd380e21b8e03155e37ca701c34b0c7e18f48558387152d37d61a5863f0c7a365c69383871bbb0db454b4cdf88ae1702557c5ff0bee37721c9c63b029210dc28c851b032a014421c86d91bf6148c9258d2b1bea0a740948d9906da01a45c981c28573073415c839319c637921c9c2b9039a0a34037819500a202ac342871f0dae0d2c04183931be6337c5578de499bf0a9c2e0924905320ab466f4aaf8c76020c0a483930a320734146806f032a014405586870e421b3c199863d1aca072c12483f71be6380c2dd8457155d380e028914e87eb065403783f48727113c6f942b9839a0a34037819500a202ac344871d0de6020c28081490c760ae46718de10a3237ec1c983d09bf70f8c2918df487270e4c2754de1888e020a6b0c00700c9333e02480988573378415c8dfd054e492a15cc1cd051a01bc0ca805101561a2438e86f30d0e1c8436786a70106052431d8ccf057202fc1538d610a3137860e6828d00de065402880ab0d121c743628de11ace026c2ae8dfa9bc30734146806f032a014405586890e3a1bcc34387210d9e1a9c04181490c76333c223851907a20f941f185231c050ae60e6828d00de065402880ab0d121c7437986870e421b3c3538083199e0ae26eec29d238935861e885230d730f8c70342b98292014431d84470a320f441ec83e30aaa17142918e06839b0654041806f0c7618f40e6844b0822105420b802b072a0ae42af919304b2) (ReplayFast.packedGroup 6 0x16441988de4955702fc0a483310012020c1b18683017e0b940a4863b0c7a322487b816b004e037412c835501962aac69b85911a552aae2fb85ff0ae62f7c5554c89886e02fc00482e50c7a344467c8d0923b601cc36a825918ea07140628c8886ab10dc00482e500a20d5403880ab0d121c7434e8d690b22359c6748c8b198135a60288cf3199a322c6b94355886e02fc028805f06aa355466b8073061a02ac8a4913c99db06646798ce919bf164466b4c8b861a44c25efcd890ac63552555cd5519ae0c345414a9da1ee12c24bcc2911aa923562ae8d0e8cdb44840b580210cda030245bc0330dc30464030466d81a6061a2afc6ff0cdd0d8e22486e0839b00240a4863b0c7a34040e68d7a86ab00240a4863b0c7a34246c081cda2d605aa041c199033a33b487b8d0c8013052404180c30012073418582a90892380a0e6c0090106032c54e4009839a002404180c506aa18ec1b18c8b09ca45d433643f39aba139431d85ff0bee15cc6e3856317bd0d8e31e863b001237040e6c009010603341aa863b039a36946bb92071aae0d8c8b38be286c7020c06681cd06aa35dc9038362839b020c06280cb03990d5604180cd08921b848e0413fa2561bc2041c13f01060c2c1aa8083801218ec31e855f1b82020a1c9c36d1525020e0418393247213946e6844112f10e4e2af808302920e4c02e82a724d60fcc6e384391b910fce21b85c1029249ac004863b0c7a0ccc9258abb07e6030422d8aaa87270e4c66f8dc6872747142af8083086e002409e81490c7610e421f83931b9a372428c8d1f22ea421c291818319162ab40b888d48727020c21f8439027e00241998d69116e0e4a6b4c23b0c76190431e8df722ea09ec64b825f12990d462d883508abf020c09f80090abe48e437e8d61088225e46f54d618c7e13941c38d3711170db41a846fda2c236922afc083027e05240a78d7b1afe10fc6e9855f1b09053e21b906e810704fc041830b06aa020e0048d69223a35a40a78d6100de01446eb813f0106481c8ad80ab0d0e1c8437e86850e3e19ec004863b228613946a48dc922ea11144458c8aa287450c6b450e78b922fb26b4c083240e35ec66fc13f0012326e31f8abd8b620e1c1a8414f9ac201bc0288dd7027e020c903915b01561a1c39086cf0d4e0a9c0a78abd089217142aa8dc70622374255ec2a700ba0024037814906660544008824504be112493585c50182492c2aa80d519364964648414f854e481c22485c50aaa35fc1888d868107020c8ab80831b8e020c6b280831ac201bc028814f0d06375c09f80090c7618fc3208cdf157a37cc5f485ab0bba2fb266fcdd7027e002431d863f070e488c68b4abd81561a1438f86d70c7a43f40e285b104ae096c15a40839ac201bc028814f0d0602ac344871d0d8a020c55e83331aba46e42724abd801218ec31e8abc8b1f035404940838bee053c2ff8573001218ec0418d5d22fe1392041c009029e358403780510d0602ac34587190e1a1a2438e86f3010635cc6aa858f1ad2337a2c7c0bf088a47841c88d668107053c6b086830b1e17dc2ff8573001218ec8bf806f00a202ac344871d0de6375c0418e0b24d2383a2c7c14f0bee17fc2b98d6100de014434180ab0d0e1c8437e8dd70c7a02fc22384450b1e451c12a458f9b12163c2b1922c829f35840a790e722af371c8a1c00921fd439e6b0814f089204fc8ab8d7e9ac306540c58d1e829f358409f92531bae0024037805101561a1c39086a70d9e439c6ae833302a2053c008816d048a096c12f825d18fa467c69c50e78d121c7436286850e3e1b5c2248051013615542ae85bb0b8e0aec2d88dd09ac3375c22490e71ac235ec0ca914307ca361a8a3c25b22b9375e09f8dd706160d546ebc13f1b2e04fc8e28009228e481c6eb8d76a38b04fc8e0c4490012052431d863d20de485455e515d80de014400485b121d5455e0a4906ea28f17dc2ff85730c76355c8bf8da4a28701bc02880ab0d121c7436286870e421a9c342871f0dae19bc0048d551af637840328555000600142dd81510416171c1a682ba9bd318ec5f64dd7a1fe363a339c0650cde1c7c37783d0827f052409f805d053219cc21b8c7a8ce704fc14c81490ce606548ae4673827e0a640a4863d06d219cc09f9207001244746bf4d43889237ca339c13f0532052431e8369027e0a64339805d029231ea339c13f240e01bc0288d43089219cc0558dd7088e37326ebc6870e421bf4224813f240e111c2c74d43827e481c224867300de01446a180aa8b1f00240378e0b1b0a163c6fb8d49872247ca6a1c68b0e321c348ab42b9832a065c6e6413f829218f409f82b8953b052414d863d06ca0de468e46b9a28e02aa15cc00905721ae421b8a9c8d730ae400486b91b9a111c54e46b9857200240cb86b9153b1b846e387af89ca357431d85ff0bee158c2b98be28d730ae46ae806f00a211142248dc91b8e1a0c27283910ac602ac344871d0de60f4c1f28dd0857300240a482b9086e1ae455787af12f318ec21b81490a32002409e86d922ea421c29181831bae450c6f483e911a91ebe31d843702921464004813d0c7a110436c8331210e148c14b8aad243e2a7235cc4370d7248e470584411a851ae621b86e085730ae4223819500de01440a48aaf0d0602ac344871d0de6020c6b486850e3e))))) (q (q (q (ReplayFast.packedGroup 6 0x17fc2b983330f96359c6f28dfd0ac6461a45bc2c501811f2e19985f70bfe15cc31e87cb094222dc2c88acb235246c245bc5f70bfe15cc31e8d731be6381c70783e10aba2a823e5c3330c7a42bc70584e721fd1b86565814503022442339c009188e08bc6bc435586aa0a341458d5c86ab25e46bd433189ce36e20e6cd6b0293139c1a84107848a00440e581511ace139c6b54069889e2aba004c00923d218f40a48369001300240a4863b0c7a01a4680816b00520cc40048069162e32e408c81070f9647ac03981cd1aba481c33685b106aa49522d8c4391b8d07360048069162e07341aac18d1a3d0736083806900122c5c680863b0c7a05240b58cb902321f2c489866f0e3e1a6406e8051020901a60838009029201a40e692070cda252c1aa818f155643dc67a43558c7600240a485f70c7a18041aa86e11a0d0d5631d81490bee18f430086730b62002402883548ce7002402890f706ab33f489c8d11019a110405586890e3a1bcc2228b2521b90736034800900a2073404e80a70106112c86e8aab07160e5487b84a11a06341c55680370ce50736083915f00120d546cb8d071aca033487b81cc86ab041c034863b029217dc31e860106aa1b8687b85b182d600a420a844b09610d568af8355001201446888cfd19f2469422080cd088a43741ca8d0307be3784335800d04190d56004814900a211348c990dd00520e5486a8d0319fa341c67c8cfb006e0f7c06680650cde1c7c36088d5013501a600482e500d216c49038be521ee33b41aa8de500d216c49038be5020e1f2c87b91e300a201cc37086d901551b8600482e5240e327c02886850e3e19bc3708591116e32b2370c6850e3e19bc02888b7199916c61aa8a9d21ee2aac083806906aa1a0c54e87cb21ee342c0348683020e0d5454e800905ca2af42d886fd087a0fec6b045b1865e01cc31d863d029205ac06e87cb21ee014405586850d121c7c38e866f0d3a35a464585b1249e33543708caa8b6301cc02880ab0d121c7436286850e3e1b5c33d825b00120b9415b90eb0b5616c487e821107ee00140e3830d0102334c1378c729917014466c8cb11916355a55ec63b0c7a05240b580dd21ee350c6e0435580d2041c00482e506aa481c5f290f70f9633b48f18abc997f0db40de4abd97ca18ec31e814902d6037487b86d900120b940288abd00e602ac344871d0d3a327c65f859123e2333265fc05123e232b264fccdf19e52af60288d8119d233040388119223d1bbe6cc8d770b2236921aac069020e1a0c37790f71556041c03486830dde18ec31e814902d6037401385f721ee1f2c3008355157a46fc28c4abd80d2041c34192430ddd0d5631e80bf04b20d52377c6d9001234446848cf90dde158c039800919fa03341888d0e80d300240a4844900d22af402e82a71a0e34348904abd80d22a7487b8aab020e11240348a9d21ee052489087cb0c7618f40b58021193e0a8c06e915f00a232fc6aa8cd51956359c0388119020a1a7c38c868b157a02aa65fc10700d22a7487b87cb22be073255ec10700120b9431f83fb1579327e0a48d0c839b339c64f8cbe80d311240a4863b0c7a01a4890816b004207341538d0d818203540c341cd889201a487b8aab020e1f2c8af91d905460734685cd6719d2330464fc30d02324442555c199031e33423e5c0cb019a34620e6c391087201cc8af863b0c7a05240b580dd21ee014405586850d0e1a2438f87210e3a19bc32e869d0d8a07343e58cd523e232aa3e5c63b0c7a05240b580dd21ee01440e580170066327c18690f0839b43dc6568cd7039a3552034c449020e002467e8d09050e01cc03482a70b8a155468792590ddf063c67a4069872210e4083800919fa03340a4863b0f96146403485231a1501a6004805107c60f44377871f0cde01a40948cf48f97002467c8073050e020c68692691a1d19b6929915b1aed073608c8912820f002417281490c7618f41b181071a0213940b58029039a1644198d2751b91073608381cd052e35ea083c36302922aac0839207053219b41984107955600240a4863b0c7a1f2c08384151a0e00a40b541078f960d8c3418aab00120b940a480510c7618f454e90f702d619b406e82971b82374c2c88d6719d233040e5830d0232041c34f87190d8e46ac1094dd3a1ee360466b81991a8537060288cf31b1235cc0cc830d220a35a26a1c63b0c7a05240b580dd21ee0024172805100e610f42c88d55195a335c08c830d02061a7c38c868b0156032c68b4a9d8012341a3e5c3630d062aac004814900a218ec31e87cb082a00ac014838b21aa344467c91a508820f6437b870f0d9248240048051013633ea3e5caab0c7605243e5851906c61a0c2fb8601153a43dc8df4a9d8db200240288d1119f234245f285630722484c1ec8cf70dee071c38786c904191f2e2fb83630bfe15cc3418aab00120524028863b01061f2c20a802907160e5486a8d031a2246941ef844107a61f34379871d0d1202ac062917518e91f2e2fb83631556180454e85f70bfe15cc00481491a2233e45f280db0ac60a5c3e580c08cdb18ec31e866c97cb00248fa4aab955602fc05c8363240e0cc431d863d029205ac0138be4991301c432d433180120b940a48d110662476a555c009088e02fc17281490c7618f45558d431a0e05ac01382591afe) (ReplayFast.packedGroup 6 0x51c31f8387029e190431e827b0306199c34381070c7e01a41c3915f0c76111c28c851b0571199e68b8c8106da09160b888d08367002431e8c6d188e30fc2c883331bb9053e37792152129051e0348147054617fc2fb91c70c820a8c31e825504b2074413f802304b6053c8af819500de09140d98009188a30fc8d3805506da43aa122c009189606ce06891d4828f01a40d981471ace36040e580551b3234ac1b680cf2475051e0d980bd017617042e385c50aaa02bc05a806922be0654037863f0c7a0e1c08381a706a2051c33383330ce6010c03581150d4e091468a91a119aa0db49238053152e1b7c1fd90fa848b0ccc0ca806f00aa072c04d86c90d8a1c3c38e868d0da2092412283fb04b602ac8c480cf02da489c66846a7a2be06546ab8cd92456015404d9113241919ce004863d188a312c61f8c3906da0c345104667834e199a0a3c63f00d20e1c0d980bd0176171408381a706a215548af819500de190431e827b0306199c19981470ce61a1e68a924518f919ce02a809b0396015436486c50e1e1c7434686d1049209141fd825f239602aa0a3c63d1aae346491581471909199e8af8d771aaa345c66b805506da033c18690ac869f190413d8009188e1a9c625410780d2041c6b584e7193506ce03481b3036d070602c806a836f36041998d990c7e18f41c38d2b06da2a620a1c059028506ce224806922be0654037863b0c7e18f41c381b31aaa355c68a833306da033c3b98a9715260fec27380ab1ad61a1428c871f0a361ac41a781c0836718fc03483870892457c0ca806f0c76190431e8055020e146428d8523057203543338333039606cc0db83510d0e34bc93786730db20ac468e8951045a09e236cc63d152e0fdc548842f1a462a3c1f38d348d0f0154224863d06da033c54b83f707f62a4422b914f0b7506de29180090c7618f461f8c6306da2a5c54983f7152210bc62b8a8f07b6316a0d9c06900aa041c8af863f070e112431d85190a360ae4333833301aa148c0048c4b1a32367402c804306a249bc34386d9036e06cc6c6922719b21b86096806a8db318f454b83f7152210bc6c98a8f07ce368a343c009189619ce0e5833300aa065403780ab0d0e1c84367824504b64662333c63b08921464291851b0c7e0e1c8af863d1aee345c6c1836d019e0d443338a9707ee2a442178d7f1afa0f6c5474667832a01bc0a281c10d6e1c6434580ab07f6264a15cc055032a01bc320863d04f6060c339833303960ae436c86e118ee097c064894f048a0fec33346e18666060c31e836d239a22d2353c0090c7a30fc9228c3085730ccc004863d18963464642817110fa098415c8d408ce70654037863b1aee320468b817101920db4201c1c1119a231c35b83fb23f10e4e34580aa820f015431f8069070e457c0ca806f0c7a0e4c339840306661b4c64d84e71a620db40678a9707f602ac34387210d4e1b3c083825d1a9a08b46dc46d38292367a201c0750c7e0e1c6bb8d170806222a339c6410c7a09ec0c1867306661b4c36c84e71a62491464b46d98c7618f4549894d06da097c63b46d38c7618f468c8c851b3e05c427388b88ce718ec6bb8c811a2e36140b8836d09ce231a1c9c0090c7618f46238c4b187e42441998392857308b46c6414389aa01aa034c63d00d202ec05780bd0312050c6808d0919f201cc02a829106c647d468892130daa095421e8cf718ea096c01d82b900ee031c67a42b9882e0b34231414782e222920a1c14300121f2a0a1c069028602f45578dfd236617dc2ff85730c7649cc5f18333028a360448a86d50305050e03480bd155e1a0c2fb85ff0ae61b648b1806f031202ec31e82b90dc219cc11d92130daa095412c818304b6071436987691aca335468a81431a720e4407181710076031c00b814700f91da61868ce719a231cc2b180c721f91b4e36991b123521b4e31d863d1452299c0a288ae8ce717dc2ff85730c7a19cc3698d651aaa35bc19985911b891b862fb85ff0ae618ec31e8d7319e637cc1868e0f0aba28a4533921f028a1b540c188ae857301a405e8aaf0c7e069c15c822f070a0cc41a846d3861a2aac1998cd68ce718f446a80838666376a034c63d00d20a5c12c802307e6490431e8069052e0964011808307e7036c1aac4470181020e1b1863d00d20a5c12c8083057317dc2ff8573001218ec6228c6d18b642448bf4147991a19fa041c027004617dc3008113025e129a03bd191010101a62ff85f70c7a01dc03491f5032a37246ae8d7b09ca16442b98dc707e6158c0a38aca80d30ae4680806901050ae603482b880ef44e400486730dc247d44bc87cb0c7a0ccc03b8d6719d20c34517407786aa0ccc54e80d700ee1b4c6718d728da70c341178cdc80ef0ccc31d863d0ed2289c51583fb193e16441fe80e31ae6072c1fa810b0d3e1a7438c871d0cca1b4c3548017048a052c017807704b605b40498c9c8f971f2c6294aab8c7a0c346738cf3193e2b5254ec0090c7a311461c8de318d925e637091f50ce60d540048c471af6355466b805501c60c34085869f0e321b1c115894b9a7a071c10548d58bfe17dc6bf857317be2a0a370c6730dc11f2e1178da68dc317dc3008069096119ce33983630dc247d23d7c2c301811b862fb85ff0ae618f43e58dc91aba371c27287af0ac6164437047cb8bee)) (q (ReplayFast.packedGroup 6 0x43ac342825b0e3e0cbc8c486b102da100a01dc309036600ec1b68be121d500ee6428d411aee098401d807689d343dc0a3915f06ae18ec31e816b01ba13a468a8d1319460c340e3803d0416158600b91ff0d9113a6890816d0332457c87b814706c6033c1b680ab21d61a1412d871f065e1ac4201c1bd022e329c12e8cac86c7051c6ab8cb11a8248ac0e39115061d0d5e87b8cd119b2334c0c780cf06da43ac12d825d065e335a1a7c00918a6312c143807321ee002462591a7187230fc029819906da30d406f8117069e068c633843b223d0d3e00490f71872014c88d9120861f037c08b8102810700240418223044a313a155c1a307e5095601e8016829f053c66e42458012313a041c0090f9601a431d863d01061b5414b8259004e47ea0dbc1b706a1020e0348083045e0d8c115868301ae091408a8db121ee051c09e82e5193e06640a78d5b02121a7c38c86c721e2252a122c1c1039b18ec31e91fc836f0fdc66e8a57029f0c346ad414780a6015466a4083827a0b9487b80090c76311462f8c3f187201541488073031e0c341b18c6d087a1644623832f24261b5412d8c411862031c01d807707ee29aa034c00900d2020c61d822719fd020e04180690012314c1138da6810718fc041838700d2481c31e81471b3234ac6c0836d1941051e31f8083070e01a490386410c7a051c0db81cd044209e40a78ce31a6e354c12e8948839b065431f8387240e19b489c86411aee362468b843d019e0db411085dd1b0e17243bd90f8836f01a4041863f070e051c0ca92070cda44e432082a7089217042e381b70666089c110835104f209541558245039a0c2468c80c918ed0c2606780c719090aae21c83fb1be9095602b8dac848b03648cc41cd81561a1438f867b039a34646a08c8502e200ec130807c839b2f8487441b79aee345c8b88d7f019e015c86f4147a40e002431d863d188e312c61f834f06660db454b8a9318b60fdc5488c6b085e2a3c1ee8c56810701a4004814700d20024041836300d208940048c6d0012481c6718c46828f08946294083844a317a034c08319f20154684807300d234048af8cfd05ca18fc31e838719ea063c1b680cf028e47d4688843d01561a1438f86d721d6491c12d85ab061e095a0a3cd0119f20b940a383fb1115051e067818f00e606dc2e38146836f033c0c7805521bd051e02a84490b8216ec15185552345026e02390888107020c0348dc9013613946c78d5d0bfe17dc31f86410bba15ac0a38dd08137369c6c78d1f1aba06dc2d8800918a608b46a281c7089e033c0c5828500aa01bc87e912d0135052615185c4813735ec067818b050a015403780ab0136033c142805500120524629409b8d121c74362844f013506de68f818b0012314c02c806f0c7a373421d844901b206dc151825923ae007437081aa836f002462984491b1e033c02a828501561a2438e86c51af6026c0a4c22d21f1026e14280550b8e16ec2aa809a828f17242ad8c22820f16ac5f14083828e01a48af863f070e041c0418d671b3234ac02a836d019e07346fb81a719d20c3451b4083820e02ec31f8069070e051c31e81490a02069c1a8808304aa06cc1228d1519a20c3451b90ab07ee06da122c25b06a213a48af819500de09141b680cf23da0fec1ab858d055633541848a3686af35cc155c05521d509161a884e90c7a355c9158a37215641f40dbca2f06a20514459809114ad020e31f838722be18f40a781b71a2a345c69b8cd1061a020a0dbc351032a01bc1b680cf23da0fec64f805301561a2c38c86e3036e16441fa8d54836f06546b98d89061a45620a4c63f00d20e1c0a486d2820f18fc0348387028e457c0ca806f001218ec0838c5f1ace36646fe8d2b00aa0db406781b7039a37dc12282ab0a32100c35b87190d161b7405585ad248d0aae21b8672848b34ac64a8183048907360048c5f00b234ac0ca806f0c7618f491c80ab160a2a6434281450e3e23443589185030606f40688356820f18fc0348387028e18ec08382ab029207342b08d1d088e14640048c3f01a2010c0a180590bee180437084ac8ac3457c0ca806f001218ec1b680cf0ac235cc622865f088e146420186b70e321a2c8b180aa8ac3033c1b6819500de18ec02a8561087a02ac342871f0d62199c33984030a3119ce02a863d017e095412d90ea8ccf065403780cf00aa10f405586890e3a1bcc004916918b5158602a80cf06da065403780090c7631b4223851908061adc38c868b015610e46f944038a360344021805903860d5e08a806a839b457c0ca806f0c76060c0d980bf0a32146c0e68d151a6e0d5c63b8055019202ac344871d0de645a469341cd832a01bc1b680cf080631f40b887430399100e0ca806f00aa07340b88c9d087a02ac34485611921073631d8402829318fc0348387028e199c0a481cc8ccf18fc31d86411a6e34c427385dd21ce34d20a4c63f070e199c0ca806f019e01548af843d01561a2438e86f30c7e0e1c0a4843d00aa45a46f546679c16139c44542ab8c7e0e1c8af8d571a321bf46d281491b3e0aac3338d970ac645e48b282b88ccf18f40e281c704ae09bc6a042b980aa0832155c055032a01bc64280c701561a2438e86f322ed06ce320863d224e0952083c63f00d20e1c0a382ab029e041c0d98059057203441aa42b980d2) (q (ReplayFast.packedGroup 6 0xd92106c60f0419326e3298648992f12342f0862a992b06e429046e78a6e1b9a648c47309ed32360ae8c8b88f213e2168c2c105a132162f68648990313342944c7d896618aa133c2b304cd31de07c817a98eb18443244c7383a2094a636c07300da1072635c07300e2316a1c1c2c90705319e037806d18c706d40bc4c5f888e11740604c5b8a5e166262bc46d09dd2e56150833f1729314e02a86f722f6440c8c0800d0571313e039843d0d15312e33e86f0988f0e441f28c4587a631062af8064987f014c36090a9021530ee89a867a987305d403e4353806e03341f5806480ef438c03b8352986b00dc1ef83d31863157c0314be5808602525f0c29d0bae11242df4bdf8a2a2c9623c84f6962f067c072816295ab169421a4acb89e241da55ec0b301621702489c07d122606fa557c0eb05ce058a374c60b03aa1ba2556c199061a040a555c4790a1613da54ec113094204ea389c25d03921c4a54cc5270c912a5e1cc83c28e3709cc38d4a93a41e01fa548c1a7022528be89a91229457176c2ec8648945303140188060944f02fc2304a2189c605424c9c333032a052a4bcc35d0181253e14d81a907e525362ce8648919b06a4466494b871a0f4212ac1a500b609524a4c1bf00fe244e33e86b291ab0e641e34769889e1da2466c2a92139231e346867e91732e4c0df48b5a26a1c62445c105214e197a43ec66f028d09d613a86488f9700ac1e2477b85c60cda3b9c68b22451da615485c28e87122407f4721865a0d7a38fc1d5040d1c76309860d0655011602281c08e3710c404b47198326038c0824713850646f4123471183260412387c34b06e51c36196836b06bd1c264c880608e0f0184381c66f226a1aea37ed27100c11bee8a681048de7443c030439987320e5c30546ef85520d9a376c64b21311a560f286950da11ba610386e78a6a00b2372c3a509151b8e36390a702151b868b283d28dbf038c08546d980aa43f236ac05524751ae602a86b88da701cc92c46cf850a49a2335c0570cd51b2614392468d8b01cc6a44509888614221fac29107e91b0621d916c8d7f183484f46bd8c7a42ca187c18d061d1aee0c691328d6f063493246a780da44ba34fc00921210196028806480c30144030406780a2019a031c05100c5052e037814a84170154105408180da0202123c071048d0536037814c82a301bc0a843d580ae0f521e9c05707a501f6036807c880301cc20043d180ae0f421ecc05707b10f5e02b83d684270154109421180aa0842085c0530215041602981048213014c084410380a6040a1ffc07307fd01fe036807e849301c4124440580e6101232ec71d0cb91a7638e87108d331c7438346958e3a1af2346c71d0d291a2e38f916e8c731c7c31c46898e3e1bea343c6e70dd91a16387871a8d071c3c38946738e1e1afa336c7190e1919a638c87088ccf1c6435b46598e421962332c7210dd1198639086ba802f19a400b465f8cca005a32ec661002d196632e80168c73196400b414f8316053a31bc60d0c7118d6306909a8a9b183c2a643038c260c0a10dc05d04350d0e31e8342892f184424b44f98c7613e227dc63b09f513f631d84fc89ef18ec27b411380b6044a2a5c60f0a95154e30785528a9f183c2a745518c1e154224dc6110935125630884948933184424c43018c260c02182c61306090bfe30982fe8c03183431a45ef8c1a18da1a4c63d06910d1631e8344868318f41a044ff8c7613fa01ec3ef007916c630e86328b5b184c852458d80ba41a2274c00918cd13960048c628807002462f43fd8012316a1fdc00918ad0fe60048c4a86c700246234357801231121a8c009187d0d3e0048c388663002461a432f801230c2184c00918a50b960048c6a84ab0aa48ea420d8b4219220dbc129037d053e03780e102de052a0a3c0cd122505062d28278820f0a1c067836d056902ae8aa86ce80d7010c02c80d100d5020e38f8699226501de38786e4807b00ec914863b007a2fa401e807705c900f601d911719fe00ec14d863d06d202f41b0863b0bfe17dc03b82d50b8200f203bc03b053618f41b481a9222e0cc2034c6e70e0500f62b58141020e37a201dc03d1b6200f46d38069010600f41228073027a0b9431f838306a20fec01d9207044219b403b866d1b1a34740cc8053019e0db489b90ea80ef01cc87b913b06ad00ee034813d21ee00f4172863f01060e0c1a883fb048a01cc31e8147029e457c01d8077017606240db8d8d1a3a449431e80cf06da43ac0558a210d12090c38e8cad0d3a0c3a0dbd0f719a23364067923280ef43dc09e82e5036e07342f7863b0c0617fc320863d224205ac013818706020244103842f0a9500f60348083007a002462f82271ace08b46a581c71b92457c87b8ce900a60c3410586c10e3e1b5c6cc813d05ca18fc31e83871a56033c1b68a21056a090c12d832f1b0100f61a78227045a43dc0a38073027a00ec58b8d5d1a3e363c6e88d45031a0a1406781c7007a435405d80bd034637348fb90fd0aaa156c2e284e4807b071c1428073027a0b9406e8cb9007a01dc87e820d07f2158203bc55d1b8d00ee31f838721ee051c1a78073027a0b948af835107f60ff41fb835709d202ec057803b1a2a344c18690e1247a1b2438786691946037c12a403b8332457c87b814700760d8c067836d0156) (ReplayFast.packedGroup 6 0x100a3c1c7830f2e0e9c3d14f69804a00641e385a107853a6e74e83dd1d353d9e75683dd1d7938261f2862c8f670fac82e47a58bc60be22b8c5710f4a1eca3dbc47109311ece02c8e3d1ed23dac1f68f670a4613a43db857f21f515c602c83310f4a02e4056805d22420f7c1f283e3205e3dbc7b18f4f1ee2148c2338461215a105c2118f6d1c121ecc2b185711ee5449638191aea243448469384e8a243016402e8e351c861e9489091250f6e39142ae90fb8b0a1ecc87d87b0a24b016c02c84d5026d448602c912107c23912890c0591c82148c02c91211c811e963d2851ea2471bd48bd90a72302002c0825121817202b4230841700b2138487e84710932108c71f805900ba38d471e8e451c1215743df87c88f4b146c27480b9016a016c25984c1096a1e942578ce90a313ace75f83dd1d65447e3088570a14b1cec31590cb0c5a185439b858521494476299854c8f7f15fc2c287bea23718142fc84aca22f313c3375115852246b2830c0b9015a0f7c1f1905320c6118420b84231c1241823a0c11d0e8144463298e0e9e3f013c78f818d21e538261c88439017202d42aa851909c638241ec45718baa19222b6c5710bf215b2817c0250032184430783c7197540ae01890f2a04f409c1f583df205d409e81383e52055441600783d89f4b28ac11b48c782ea231a779cef31f4a05cc77e4ef382ea05bc77950ff80b63de408c8f3ca1fb11c466e50fb8c42427a87cc4f30a3143de01280190b3a166c1e24e099c120ffa3e0c39107fd1d86236848a8eab1d543b081e30f8143c61869144a1d738547198e1102e238c270ace151c2e05cc72b4e1582ea05bc70a48c780fe231c07f50e98b3a103a622c015000a3112873c2df1b9143862cd854aa15f016c02c90aea1bf168c32450d58c3e37ca85bc0f7092130d61c68c34929b187c86a44e9a16e187c27480b9016a016c4a68518a1ab016c23884aca16f016c27484ae929b11e425644e9929a13a2857cf23215e38e402d80592167045c72650af80b63c8c02c8e629e4742bc08e81231e4542be79b81191eed1b8e3718212929b02e405a8519093e18344a686310c761924856c0b9015a119c2ce846089d3187c274894d817202b4300864b08cd13a602c84e90c1a02e4056863108ce253423050ab82ba060278fc05d00b604740918f1f1e4a157479450a5a13e1cd2676cced05fd427e02e909d8a6615ba84dc3d1000e018a84cc2850db119ae33582b8a12b0e341ed83d0a123071c844c29305711c0605980b10b8913c6278816a880310042d986850e0141be273815086b3067414a83588dbf064c36f506988f60e743054fa18516084a79cc19902153cbe2048bde9e5b06bc1b94ef9889a0e7420747ff8ffe3be43ee80f711d93be607980f910851ffe3ff889b01ea27b2777c07b02f9383e31e86489c17185c3134e078752380e29785409bfb11e42584df7874e16142a04df58bca121c2a24df3864a37026f5c5330a9537a62bc8de58a5a15026f1c2eb060537862d2809104f5377626d8ce89bb7012c04c4dd79cfe3fe41ef8ffa9ba73fbc7fe8591200937460f982769b9b07cc1824dc98c3614c42f54dc78c9e371630f86009b83193c3004db989a642626d8c3ab091536b62cd86489b4b0e842a74da39e6e3cb40b88ece9b3f03dc17c4d9d81f20be26ccc6190c51365e16f8d9381e60be26c7c2df05f1363629785429b1312dc64b459387ee164a6c3c46d097203dc2464327864e42626bfc031188f10e4623433785c60cda6becd7f1afa3ce40b98ef89aff35fc7d04d858c26192219bc145066d360e23c84fc9b0312dc83a4d7f9e5e05d47774d7d82de05c47684d7b84860cd20ecc1d903b6182a6bcc6430c7e0bb46bbc60b03b60d1a202c43907220f6470484048c7301540e386389ae710f41c8856307b135be2b183d69ad701cc21d868a819303240678e1681a7034c13680969ad3068419f81629acf0a5c13581d104a12d8e2c2858116c5359630b862896b715ec2bf857716b535861d485469abb16042a34d578af618a26aac05b095d354e2668cb89a9b131c83a4799896211ac245478d8a5e15123c1c78d0f060ea43cc478d87560e943c64d4b88da12326a4c2b306e1349e30f8d269a8b30c41e84d438326038c0a54d2789a6349a6a0c46d20f901f6907807c8e8700fc3a14d3d8542030269cc3e90912132269ac3e9091234d40314d3781be038c7614d35a3be03fa698c053223d34be12f81cb241534ae0e482612415349e32690ba81570a0c15a80ab2415348e220855907a50d960d0833f06c9347e19f90b69a3b01ec2104d19899a0f0a139c27301a6025a68bc94f0711345626f86369a2714b42a14d0f863e0c02686c1f305fd0c6618c83009a170a841b34d03899e33a2680c63b0c9133fe325864899fb01b403881e304d10f2e2f3854487830f0400f83ca99ef035404b4cf5809610a41ca83c299e70b7c17b4ced8c0e1542674c473092d339e2398498840308041814ce38122061a66fc15d030933761dc849899b313043154cd78ca60b542ee4cd5896e18aa669c1fb0609334625f862a999b19443244cc18c0a15342a5804d072e0f0a65cc471092d32c61dc8550995b19541c24cab8a6a152a653c15d09f1328e16e82f8994314dc0164c9f80de01cc62b4c9d8ca60b541c443658542)))) (q (q (ReplayFast.packedGroup 6 0x1c0e2b8866f226a037c3818fcf1a5f066c08247038e0615c2682c2090d1521f601280190e13108c8438ce907851bf6114854c87fb0fac6ea43a39c4a15c443e8fc91a0a3f041d186fd1fc2349402c83fd017202b41f68fdf1ed6118237ece511fc10e8e02d8f7901be01747dc90ff0066013c01280191dfa01b406286fd0e1219fc03f841704523ecc8d781c70ce2196488583a301fe3f6c24183c28e133bf406290ff0e111bf677e80c500b63de402e8fb921fe00cc0b68ef30dfa3f540cc91148dfb008405a8163065a35a47de86fd04c208a47d946fd80ba3ee40e5828b018a1bf49054d058ae2016c43e8f7901be01747dc8e2521fe02d40108147050a19bc8db9135155a3f54682816d1cb23bf47798d6902c63ef41968d2e9cb315c4712887d1a0a05b402d8f7901be43fc02e8fb9028e19bc89a8aad0cee450414280cd015a0064049825b06e60ad2728c3eb085e3f6a682c05b1ef2037c87f805d1f72051c338910b0cfa033401980ff090634147ed83eb1fc1341601280190786105c217807f1df9339606f8ce48e0f032c01987068e07037c3814ce58e06051a43ec87d031a016c0c88f9519ca38942b8812300b20ff472890930a46341409b8f630e57061c3954e5180b6048c0658033017202b423084171f2e0fac7c88061085e19c4774867d227121f671285710246032c01980b9015a394423090ad08ce105c742887d1cb23a32384c0330e113a3620b8123019600cc02c83fd009e192451585d51d1a0fac030866f0ce219f489c8f0b1e363c4c1428423189e3c5a746c12300663c6480e9139241e051a72cc05b0c1e1e5c6728dd5191e061c06f8175118e0ea43a3487d817202b423390ad08c210bc213887d1baa0fac6f6487d8246032c019805907fa013c3248a2b0baa3964149887d07d6412c88b806090fb0a4c09180cb009e416c80e8c4f10f93a1605c80ad08c238942b8805d1d0a3c1c217900707d6402a742c05b00ba3e1406f80b9015a118420b8033227219fc8a686ba9cb341441f5905e9ca338942b88123019600cc72887090d69394628d8e250ae2048c06581bf1a0b15c47128d0502ea394482e8f1307d63c62728cc8f00b20ff484986490a4e3552682c16f02da02d405680210032025421784271a0a2aac0b24d0580b20ff46828faf1ed60fa47d84e2580b20ff42b8805b18b2394406f8e591d6e39a408b818d020a453435a8e851d1a031c7124e8d8a36016402d8e51031a045c62c83fd037e05d4712cf6b1c493a1602c805b1ca215c4734818d01be045c08286a122821a6c02c8e69017202b423084670b8e450c7428039007e38942178ea89d0b105c33e805900b6394406f805d1d0a013c89c8e25085e3aa42138e931d6a3a341c7913c9d2702b400c809304b6017402c8e8504da3a4c14280cf056d44e60ba9138a287105c33e805900b6394473480df00ba3a1405b804f004605b4671913b1c4a10bc2138ea91d6a00fc1c7913d04a63a3289ec0710396196289dc0392273031c03f4e59a27212d489e805900b6394408d84b3016a008409b913b0e663964257850b02c944f689c848300b212247548187004a006421783c2a277016402d8e51023612cc734813702de1caa89cc05900b6394408d84b3026e32e4397512f807205cc07f4e3d9ed219224a4c175129138ee2a587418c0a12622b8c0590ae21d0471e8059225e38ea84cc55d050a033c62983d9001e005484c512f80b20f74722502f80b23db6733805907ba39c27b5c5270c923d8e32280b9015a10c481784629ec30174310856e9e4b01640278f250d1e03240638e1e9e4b0a147924f57887e02e405b80590df20f642aa85630b863afa7a9c0b9015a118c2cd87829e9f140402d92409e4b0a2c7454f1f80b60164727ce4f07ba395235bc30d0d6d22e645c80608e833c7c1f587411ed53c7e2b887411ec11ce62bf85870b0a1cdc39c87351c6b166c6f54d19823a3e4a3a0c57107be0f947b14571a25e15c40128019017202b468c84608ae31e5c897805906623c942b887411c6a0f9478f437f86fe192278fce35082e10fc05c80ad00ba016c7a78f29084610bc233819b1eda3b740398391006203147a983d91ae63dcc2eb8f57050a3c7c7a24f53818a01cc02e8f4f016e013c01186f122f619f48c086a70516096c1298f529c6b016420b843f016a017402780211c6a108c2178e3f072239142ae86c10de237ec1ff84e309ce38c40c38164a26f3d542a64fa5848641aa7aac05b1e9b18142fc84b08e8344bc3a0805907fa1e5c792d05d15311d067d2912f0ae202e4056805b08c2108c7928f65033610ec7a684d100b63c9402c8e3d0e823cf27a6c05907fa02e40568461085e3b54036905d0f2e192402d8f2500ba3d3402c8e3d017202b4233804f0c62176c2708f55022a449a7d2c797225e02e4056805d00b2091482e91331f4a119a899c059048a2a62898c5fd096144be2b8912d8a023552893c0cd050a413e3458d310cde000c030504d87c20f9c75447b38f6641341f6904e8f670fa43d9505387be0f941f19052a243072c36c50fb83c60bf26ecc7971bb143de145914aa1a7192482ec0b9015a10b487b84629d733ae41ed8eb0a05f006467b8f718b3e19227b3cf671d6d3dbe02c83db07c23ac23d1c05b21a51e5e01280190c22183c1e3403d807a) (q (ReplayFast.packedGroup 6 0x1cea03fc00900321ce412284b30c590066004824504120e8c2b880b9015a017402c801900fe04640408103099e032472e855d0f921efc1dc8d5308c1032602e856d028e41740644147817202b429385d508cd032606487970c91040e06487971ed21924318852709c1032602c835081030164738407f848a01fc2678209048a01fc31783a1001212cc02d872f09a613a4280879880ff002412284b3214900660048245096615c408b90a50032146c3cb8245041218c42748f4f099e38f200cc571022e0024122873309a615c408b80090e66009400c873b1aa60f1c03f86150c2e427c39b407f801209142b8811718fa1cea027c039129100261d18571048a002404081030bb215843cb83a1022a1c1c20b8147007212cc06f805d00b2013c72e8e87018e44e421c8391118e19ec344876107fd013e01c807501be016432c8e611cd603241428439072213940c981991cae399402786f107b21574738404f80b2013c010867d227a01fc72f816d1ad113960278659007201d403680df00b200848a284e5061a19f489e8e6500fe397c0b68d691c29196601c80df1cb117662b0811501be017402c85251c4e385c70d8073087219642ec8e1e8cb31e5c0a3ca2b028d040e122810301011766142830e879b13cc0b2410388461c1a040c009048a04542b880df074602e40568059079a0204817818d0206118420b84270bb2388c0ba8d052275176605c80ad08c2109c20b818d01be016401f83dd09ca19f489c8e2c880717cc2f684b082070454201902f004a02e486e80df0a36148c26d8659071a00fc08187830c1e3d4c54c4103831a016420b84270206028421f89491c55040e02e8059009e176473e81031c3d17660c680df00ba016406789491c3617647154659831a017402c8e831d223abc14280cf087e34c2040c3a3048a002420183cd022a15c406f805d00b2013c0408659087219747418e671d223a84142818d019e43c232ec05907ba39c41ee80591d2e0f7406f805d00b219747408287061d1976067818d01be01640278285228a0c34753465980b21c0a040c3a3048a002420183cd022a15c406f80b700ba01640278023010239ac7438eab1d2a06341c6803f019e1394895867d0cb244f40e38e8f1cf2197468f82511cb60cb40b78d428cbb096c1378c391c4d0c3e0c6830e81030e8c1048561048a002420183cd022a15c405c80ad0102197423090ad086919762b08403022a0164291852709b619740c6819b1cdd197632e8649072210e405b805900461c9420b8ad508ae094c39383dd1ce2017402c8e89072210e402c804f02063c947ab8e2a8e4f017402c804f1d06399c0818e228e4b017402c8f531d06399c74890991d61197602c86470c1e315421a8782810310e406f805d00b202042918f6b18ca30f46218c490bb3066c32e4081a15a02dc05a8059010219241bd83668ac302dc05a91070075100e05c8059004a01cc2b090dd080515862b0807300b2176421387039d560f7475d45d9817202b402c84610e4a136c7b58727074a31522b0c06d00b2388c1ee8e2c89cb1a6c08243cd8012091410483a30ae201640a385d71d6601742b685d90652016406f805d009e0b34114831d0aa60f347448eb11cf6158c1c6803f038e1ca42b09090879b01641ee87bf0eaa39da0a3c0b9015a1354233408198d20f7462a4009874600241ef83e509ca02042928fdc810313941d183e500ba3eec27283a30ae200cc10480df01020f9408a8f01079a08a47da408189ca09141d185710e06020406280cd1de902063838417022a037c05c80ad0e62051c33791351a5e02043958eff0b8e148c2334707817202b4012801908c2136c1e14081828e19c433e80330e0e0202398c3e51f851cae1f28147050a19dc8a082b71e021c1e12d80df028e19bc89a8aad0ce219f41f28033004601fc12f81731f4e3f6468f8fbe8e0713941d183e507be3f72272c571022a139231cc18d01be18e48a686b5037e05d478a46f38196002429286f30c7334bc82b45258f2e1c0a1e6c1c700da03148d7866f226a43bc31c8105079a029415c44e581be1c1a122c4e50ae2091408c83a307be0f8c02d8059026e44b42928d530a161cbc3b087308a4b0e8c1f283e320c5139689683a309ca091427483e307be37641f28009017202b402e90ad08ce192480690610baa1f242b1906489cb0e8c12283e31c1109162b882450746046c02d8059026e12bc28087a309ca14947b7879721a5139639984e909821cea122c24500b215c402d81371cda318427283a31d7a0f7475687031c5205d4395465d850a0c3e0678d30848b01642b881171cd908268578059061e0e8c1228e9a820700e403680df031a44e4063867f0cf6453432e868b0412040a122c87d082e15c402c830f048a31343818e210072016c72680df1cc639660c691391a0b1bec33f487d817202b4012801908c2354c1e14703a0ba02e4056842f08c23334231430f87460f9418780cb1fa119ce33981e6861f15c40198061204e19bc89a86710ae200cc1d183e300ba016c02c804f026a1c8c3818fcd1f1a3ffc43e830f031a037c819843907223412728c18d1c4b037c0824d059a0a1962381c0590ae2016c09a87970ce219f41d1803307c602e4056905d2266118420b842f1c4a1c0c28084e9214938967bb91391dcd) (ReplayFast.packedGroup 6 0x316c50847b184b202dc01647a998b630623b7d07511591d9607c8d8e8e9f2fdc3a3cd8114f91d166158bff1b022a1a19dc23b07de04f43a2874706761d3c67c87a1194d1d3e11d876e86770fbc11d833b14311d1e3b2840907de1d1c11d87cf0e9e1ea43d0c0f90b32179c17c476588121d943a347778ede316c8f78ac88edf47bc569475b8eee1f3a19dc5990bce0cec4df474788b233ea3a2c13d04760fbc21387470e8a1d6c54a88bb23de16643da8ab08eb70fbc11d89b7140a16642f3833a8e8b102420587b11c461d6c3a287a101f2363c3b747b1881208ec1f78c6b0f6233ec67e8bad120603e468281df05f933f662d8bf698d708ec1f78cfc962f316c2cc8ba911fe1ed62f38d9c8f631ed462d87b0958316a42ee4a95a3de2b0245ec57f17e11d1e213840918d61d1c68888bd1b96119a45fc0f905f922f63a384091a222c5c21184f5027a08ec1f784670ca6176c325827f03be22f46838bc8917b0fbc6b28e09117e316c54a8cf111792a5661c91ef152922fe7148cf1117d38a661c8b209c13271c7048c5b1872226a704ca0d13aa38242c28a169c4f12dc6eccdd90919372e2ed8dca8eaf00243ab4e23849a058467d802d01b6080c13f47478e8e108c70d4e218c2e18aa70dc1f70aa5341e62d8bbc8e8f09340b0840908161d1c23380ad1a0d385e25a84b716b9385625a84b718b62d723e2c4b5096e2daa3bbcc5b0f891d1e27a840904760fbc329845b19f6016c6b2874718721dda6aec3a91ab9384e1d4878c9c13227c4e18a0d13aa06d41d48fdc9bfb07dc2a64dd98bca16626e5c1f704fd36e60d8881a8e9703e424847478e8e316c3a5478780121e1a6b7c5831c0d1de60da81768eef1ddc62d87789ad331942b64c6b98d618ec6428b171bf9359625984a89a8b0a8c2ee4d4381f206d479b4d1f81f206d47a04d11816202bc12c802702c534260da8b2298d7109c27a8409081618ec0b0824d0c9231ac67d8d07805a036c0fa827e9a0b0b2c13f4c6b8bda31aa45dd1ef117533f65008c5b140933ee125815f018133e68f78ab899cb27b462d89f099c31234669c5e905f1329e8f788c098d7016c2584c6585461702622c5990bce14bc19d89b8988741d44d74c3f896a12dc4ec4c39836a1482200c43d0801244e0638912953b069c54e4c378aee3592027c0c7009d06de06581b697cb066c61f4b6581c244ba3d9d0530f652d8e0cb906e96b711046b74ad58aee2d8a364c03918711b1606786c88a1310e4362419d833a1422360c0570d810d460d18350879b068c1e64acb807244e21e7c1a5079d1bbe0d486ee864f135c1934aad862e334a38dc0d50e351a9e06286a68e6b01bc0398d091a0e01c467d920719f2464c68885ff0bee1cd20b3c63b0c7a05a40148167017a10540d0803a929b0b9c1a044f1834613c24a4c4cf1299231e3268db89173068c56547538ea61e8c04b487d8822103c23987c9872a12623dfc411081e00ac1cd8ca704ad1e8e00e801f0f37094c05f840e8f33158c33547978bca13ba3c1c15d09f51d7e00f875d888a103a3acc15d0eab13e430483468ea702c405982530056103a3a4c44f0546030239cc5310b311cd62b185730f991cc639a87308e6f0574234473598da1cd42d0879e8e6b1f1c67e87370b4a1cd239bcc6b0ea51cd6635879a8e6331b439847338b0218b2398c7590b421d7c635875c8e5f18746f9472b9b9600040078d448e53047488a4727819a19aa392c38d07a91c8e12e81068cd731143354707889e06a428c470383963e82379d035207a164480a468987561e3232ed0711145196607c87f70976200a31cc7db0fb212ec3f246318b0615f42c38c0a8bb32d9c2d58b6c8b7b14cc2b445bb906615ec416457193a22cd407c88d88ac315d42c1858116c914ee5ae8b5b16ad01f6018807c89e303b42784527825e01aa292c0d117c9139644088870756220a234c47309f10ffe29d802c8747075c234407d818a01f40304351889643e21a7c0e5238509163288f70841318842b44147834a0d9a081c1cf043503262dd80bf0b790206912815080ff0b7c2f540198ac64222004c05b0746002400c807f07c60f947cc407f80b6016472983e11ca9006602d805900120e8c00c8e4707ca020200cc01900120e8c2b8807f07be0f940648103030e016c02c834f017202b402e90ad08ce19242ea8eeb1f0e3e742b681750ac61d22081c3df07ca016c02c834f0a4a3e4a03fc5710012016c02c807f1c2605d400c83a3017202b40c390ad08ce016402d805d1c9230dc1a786490baa39542b6855d0e9101fe00483a300b2016c1a785251c9d006600483a30ae201fc00c40c980b61e5c670407f87ca148c02d807f010206447cd408180b63df203fc3e500b63df41f283df00b601fc7c9805b00b20d3c2928eea80ff048c06580330a3605d445c401980b60164004834f074630dc54c905d1e3d0026004857100fe046439183a307ca0f7c00c824501be02e4056805d0102119c3db84e109d23f74804819b087e032c6728d3120360a4c2eb9058810315c403f811907460f941ef80330032091406f851b0a463f7406586f30c7101fe00c85710746016403f81171ed901fe00c8009048a01fc3db84e109d202042808f54810301642678f610e5e42b439b854b0e6a0ea42bc8eb080ff0024122807f09a6))) (q (ReplayFast.packedGroup 6 0xe942b84e77971e2394737c0f9192d39ae63588fe9ccb283c62d8a169cbf057427c875509020e6c126840f2146022c0c14e5d83ee09e272dca6b20ea2fba72bcd071cae02f420a839b0356396c0d081a522620d1a72dc0bd082a0e6c1a083450bfa067c2584e578356395c1a385f51c45395e0d58d071c52059401482ef082a0d0405f83669c5318f432982cf04f209ec2298275082a17d40148347068206840b24e238c7a38a2683c1ab0eaa057c6838e23016e395c72cc3670681395e3aa805b09ea44c2714c427145609ea711c1ab08121d540af816108160b4413c827b011e07a40164d07859e109c13d475b8eb638a46838e23157611c43e481d10f6e10a44fd4e4f836a06bc42a4e4d859208c41198323038139262388d569c7b41cc24b4e2d81222aec125844508b603040aa81829c5716042c289d69c5309343ad8abb1c4641cc3e4802924e9389e4029081135d388e00f92749c2b06c429047c98f9200b26dccdb91191382626084c51055372e22984149acb02f41b34d57884612523bbc5810b062daa3adc47319ba355c23984f90eb604f411d83ef0eed355e2398d03092e12cc6218a1e9a8711cc21184989a3f184468048fb898241d23adc40b04760fbc47d847312921d6c1dc849509661e4c0048d11a0ea1daa3c9c0090f2523ee0b0824d08e600b4165c3bb093109ae05e811283570b2c0d5809111f609ac683816b0305341e013802904b202fc20a426b817602f413548fb83560b2c47d4cfd898e18aa4ddc4bb106923ee4dd8cfd012208ec1f788fb19f61e5a67ecbc919fa2fa2682c86f097a2daa4ddc24d13752aee0128aba99fb0fbc67e4cff8c1a19343244cfd8122315c67dc13d030533e611d8c5a9937129c622c60504112f6683a8a7c895f12bc229924c97a704f462b4bd1a0ea2a1a4fdc2cd04fd26ee04889fb076a26ec55dc0b9082927ee222854b073a10524ddc3b5077a00b40ac81828f6308ec1f78c9a895f114c22d87b102aa03020d5c2cb035608ec1f784af13f626ec55d4ba38c42129a562c6210ae52aee62d8cf90f2e051456449fb84760fbc4dd88fb98b62f72257c2cb035612bc47d8919047626ec4fd4ab589a62a8e30f84a693f727ec55a8ac508da03e424783a9154523ee16581ab11f612ba4fdc14523dd23ee55d88fb174627e607c86cc8f2f1e5c2cc44af859606ac25789bb915a096405f84150f430e743d049b9852e3512456c1db03a21532257c23b07de33942578c5b188a26e44fc8145113512be4dd89fb113e051462b426b84b200ac20a41ab835609ac11d83ef095e2f345e78bc90b32177c59f85870c511ea626a84a6895f2f4c12581ab04d612bc67e823b07de1ea44568bd90b3214ac2f285e717a212ec6ce88e2969f12dc25d8b4e97b333ec5ec8c1e99f7185c6ab491d896e12ec5a848ad923a03e46c78a8a8f5308ec1f787a90b32247c29585e50bce03e445647a98f52245a5ecc53304112f4e4fb83ef047606ac1358a1f143228742cc85df13b612ec8674bd1891626de1d0854a9357067c0728164915b0bec24781df074215423d4c0f917a51e861ca854a8e8b41d44d544af84d6092c165823b07de1ea44db8655095e1ed468387a119f112be3d48a19179233ec5e8874517b222b48cb85fd10c21354257810f021a0d9c0b2834297a32f441d48b6c915b2f648cb886109aa12bc253810f115933ee6088be7122e11b407c848f07522daa4dbc23b0c7a41ec32485ed193633ec68385ed19f203e44db8dd899fb11342e04cfb9792246483d80f917d211b4653c9b709191ea664d8ca71a0e33f43d48cf998b6243a3d4c0f91c4e1ea2653cbc917fe246407c8c2b096e352c5f44c9b8f6a2862635cc5b0b3224342ef8cd498cb18a430c8a5e97a7363c54248919b022242135c44504d52f465f4891901f211b42474a9588da01fa135c2cb03562c043268415073a3194126824b15ee119c05780d9043609ac1948a9496031834707426b846e09ac11a4af78c3a15a2569c0f901ee1f9a54ac39b0052187c519c113096106ae22981aa9387316c58a49bf805a0bbc4bcc47d0c1522b63049077115922ee25884a7021a1382456c36706851f1607c80f70fad1d1607c890a83570b2c20a8395073a152c16587c508ae18f447b833b04760fbc22d89c30e8a22b462d81ab17522f4447f8bf5169611b407c84bb091906ae1f7823b18b62ef41f7823b18b6092c20a8025018238540d5834b217e25e20d5c8bb035522b611d8b17115a08ec70a823b137d1d163a28bc89387115c31e88f70676270c1f78a32938727c444f89c3140a285c0da84b70a4128ce11d87b4917722ec19581311a3e243a4dfcc5b146641d458949b78966129a4bcc76f121922ee6a1890e8f8b0b343e248ad92f22bea3e2c2cb027a0cec31e842704fe1f140fb845704760fbc47b88ad18b62ef445d8c5717a122ee70b8c39117522b611d83ef115a25e662d8af6915b316c62b8b008f8b04f419d863d08ae0fbc47b8bc916421f1462b8bd28f8b1f1461c88ac91ef183467f48bb98ae23da456cc5711f50cee1258653059e114c20a802506761ec631e8c9b0bea116c4bc834286770cfc1c342cb867602440c18c8d0812102c0ad815701221ec413f88ad059637ba456c023016e09623d8c1d103ea1ec219dc33b19151f3e2d58bc48f6b) (q (ReplayFast.packedGroup 6 0xeac53c49e1a1f62e324d1c0f91b1e2502478c3ef0ea624ba27ac75309e91d760ef911c89eb13d43aa875c8f4711ac09e84f88ebb0fbc3ae83ef0f451ed603d8e8118ed1e8e07c82690f3743ec5c8475d931a39ac4b644f589ea1d4e3d0875c8d2b41d44d1407980f2316a27ac75509e9165e2d48cd689eb0fbc2cb832d09ea27a403cc3ab22020a3c20f868900f601e40e486951a5513d61f784f48b2f316c27ac9e1125609a603d841c82fb41fc27c40778eaa1e6c3d1807702fa09a464688f084d308ec1f78c5b0ea6337c476417d80ee1d543cd87a3047613d413483a304760fbc0be44f587de1d5411d879b0f4601dc672426992e62de41348bb682fb316c39c8597176a16a42b6407782fa194c2b980770eaa1e6c3d183a307de13d44738e6b121515ce0ae8e0f0be613e227ac23b07de383c2f985ed0be213e40ae8c5b0e72165c8dd890880ef05f43aa879b0f46194c1d1823b07de13d407c875307460dac1968e0f0be632f46548cc718de13e402b843f00da04f419f8177196e363c0c880c7052201da27ac92f0b2e166462d85a90a562b1455a417d8eaa1e6c3d18753074608ec1f78af702fa13d42b98cdf122d15ce62d85990b2e243429585310b5205742b98c0a89eb05f43aa8af70f361e8c1d1823b07de1ed464684f512162c4461b8e7b122113d61f7823b15ee31ac27a8e8c8f6b0fbc3da89e5991a227a3dac5970b32316c2d4852b11362ad40ae85738ae617ec27c417d8eaa2bdc3cd87a304760fbc3da817d163e316c589417d8eaa1ed457b879b0f4608ec1f789e502fa293a57bc64b088a103c01589b99372094a527c995173209a4608417d82fa03e411d863d07de23dc62d8bf50ca246746ec417d87de08ec62d80f9036a2bdc52787391bb212cc2d8817d00f6261a527cc5b1b1e293a57bc98b1dde2e3a4f2ce65125e316c2cb8599156a16a42958af684d3078c03d82688f6b0fbc3aa823b0f361e8c3da816d13ca03e464b84f5896608ec31e83ef191613d458b84a70bda1884324865117e630dc5fc4b17962e194432485ed094d27961f7823b0f6a0e8c31e892f18b6165c2cc8a01156a16a42958651190a15ca3cdc02700521e6a3dace870f6a24be4978a0d13ca0eac683c07b083d1e8e3d187a1081e22b485147b59d0e1ed25c3c04901291d5631e88f70ea90b061608b8706cd1ec616f8e888eab1d545e48d071cbe1d5447a8d071cbe1d543d88b8713ee2bfc1f78e830ca237f42fa860f06820d2c7478371055a09ec03a841c9d1f2dd488083710b520ab42ee4e77836a0dd41bb82dd055a39dc17b4e839d060b7417b81df04f20ab41bb81b517653a0e1ba8bb29cf30ab413c4e5d896e3882705cd8f14e5277e2bb8e0a8eab341c72f87b1170e0b044ef8dfd0eaa17d40af8e5893bf341c72f87b1170e2bbc4ef42c1816202fc160840f04f6007c04a4b87859e3a4a5c2c1df0aa52bbe1668e5c86eb06d41a38341027a0d2c631837500ea0ab413d49df8f62341c72f83ef15de277c5f98903170a28141d58b8093bf277c5fa8e83170d277e4ef88ff11323a342598c371cf224024efc9df01f20bf417c81df05ba09f41a38075027a31da4efca011d06277a577cd071cbe0fbc5778e8f182239ac5cc4e8f896e3a3c746889e9d1f12dc743874495df1ec46838e5f07de3a3c577890d1d0623a2577ce9116263a0c5774e91836a3a5407c877902fa04f403a834504f60d2c7484e95941e279c741c3ab083e3a0c3c64e9384f209ec0fa80d501293a4615683749d1f12dc6838e5f17863a1c746c62b0bc218b4838848b0a7e243a741c1df00ea09f273ec2cd1cef077c13c4bc3896e310a560c4b319c11ec6683824d0f6239dc560860f1bfa08ec3f08e7d17862f1c5d68bbf167213048654bc387de3a0c39c8bc29d070fbc39c85991756177c66c8b369cef192c73b4ac19a0e1ec4560824d1cef3a0c1668e769d0f03e46c44ac19a0e1ec45608a191cbe3a1c48c4e8983be0bda743c6530c1e37f4645813d164203e43bc8bfe9d0b3a043bc4e839cfa00a43ae4e81827a322a73ec5330a9a152c10183952146103a6fec6511c1d2b063d8823b07de16642958dfc8fc312040b084f88f631ec43f08bc90476294e1f78c5a8f631f843d8823b1a0e397c1f78c5b1cd6239c07c8d8f14a51f863d88d071cbe1f845db890b01f2363c53c47e18fc208ec5604e7b896639e2560c2cf0ca60fbc5604e7988f22e8a73bc5dd088a0522735c3ab08352b06560859699a718f447b4ab5941a1ce450547e18476341c1f784790fc22ad462d8b7916722ba61d3841a956b2edc39c8bb50b32165c310852b0bbe16a42538af7096618ac5dd47e188f21ec411d8d071cbe0fbc5748c5b0fc212cc25385ed0c3e383c3288ab507562e0448b84b712052e0607c8b2999a6123a55acb99096e2e123f0cc5b1622187c55a84a70782135c3f08b2907561242594c8e715d62cb45c283a916512c4662d8b110756124407c891896232e6473788e695d311e43d8823b1a0e397c1f78ae90966129c2f6861f0c42383c3288b11182212dc5f94b119cd61ce407c8c0b1b122fc2574ce770c3e2ad425383c109ae1ffc5748dd91622242c5ac8bf3074a2ca60da8f3a95d323945748b29170206d479d8f3d07ba3d1273bce771cf23044737890a9cf316642f2848b091a) (ReplayFast.packedGroup 6 0x1dc31e87a080ef0d6403b87b4867717d4707407780ee167419d807915760fbc222845b082a444401585f5095e0d6c1a08343047604f43cb8ba6895f0304129835d06810cee2ce84af067638a2257c2cf0b3a12ba1acc07710f2242c03c889500ee249c57f8bcf174e0fbc495852f0b3244041478bb30b8e0cb42d4855506e617841ac84eb0a0616d21b9c6210c5612cc64d43598e2e48d438a912b0bc2178c30c84eb09de0be41ac814f06e524be2608b3e925730dc5e2492780f22ef244ac07913ed21e62cd88788f43167447b46f787561d8203cc07900ee167432e46858d0a1bda03cccd300f106ae1d583a9165901e603b88ed00f201dc0d587a1112a304a1e5c3cb05ed225650c8997185622545ff407999a601e2492c88d11062432488c90f1106223a03cc079121701dc476c4570cb923ae02683c680f301dc3d0807891cf12ec25b8b54913f185c30c8a82912f0e943a7c4b50ec11ab63c683a916e5052e2b48bfa80f306ac03c80770295123e0f18cf314d1052e1f78b11112e052c60c899d03c633cc546414b88da171c196874f2202316c247828f01e213ac62b8443032e052c3568685186e16d244bcbd517de2f744be8895896e22260f19070910f0d9c16c44af9bc2092c257488189762d2a0d5c0770cba395c0d582cd1bc101e603b80790f431e8420a8453082501e64408079143203e460990fb132d220603b816d1cae197243cc7a124e90bee5b981e31c2505de129834080f31ed403b817710f205b43da8e5700f203e403b888101f2302c0f1878d05f60ea416f8a4a9107078c6c6488198322f74222846d082a0e6c30f8ca690f301dc03c80f90f6a123c0bb8b168f6b01dc32e479b81ea201203cc07917851d562f685f10ad101e603b83ef0cba01e462d9101047616a452689df073a27345e983468cbb1114208439d8bfa181c2b4407980ee01e450881778f42372a03cc413072a0e742a58a1080ef05dc03b8c8d00f21d542cd88ed0b3e220c0f1865c8eab05dc03b859f0b3a01e42cd83ef0eaa1e6c13481e30b3a22523cdc59f12ed1d564b7826916e905de03b859f0b3a323403c892713ba225c03d859b13da16744ee83ef083e0e9c4e5407980ee16742cd859f07de323403c81771216227c4448ab511cd05de2ce859b0b3e05dc49780f921f6268a0bbcb8d141a1ed44c4407987de05dc03c88f100ee166c646890f00f21d540bb46838d061bda3aac07b09cb0fbc20e407980ee323403c859d11d501e603c817700ee16742cd80f90f3505de0bb84e507de39aa272c0770b3e16746468079110203e46c7893682ef01dc2cf8c8d00f2166c44380f909c901e603b807907de1d5447881768eab16744f441778b36284203ccc8d00ee167c1f7832d0b36167443c892b00f2249203bc17700ee323447a465d99e622a203bc17700ee19743aa87e10c7a183c20587871222240a49ed07514bd2446211854b0c0a181c2fc81fd0dd1240e2a9854d077a328232ec07708ae1d540bb865c91af078c6798a5e8eb313044e5465d93ee2f244bb8bbd1766078c6c6878d0cba2f3c3069111167e2bfc1f38c388cbb161459f4551836a0dda0bbc07708ae334c3aa80770eb215440bb865c913712dc46b465d920e238c48f84b5149e44740ef865c8aa3057427c86050c121af42a884290305226630386bc82ef01dc22b8176910b077c2a641778eb2183c8888885113203e444d8b27161a2b9432584b502ee06c441186bf89ae1afa44dc89901f218f4442889b11ee382a455c4b30d7d226e07c8e848f47187c319417782ee1e8c24648998c7a2c04442c7590c1e444457b80f9110a362456d84bb091a12442f483a1170a0bea442c75507de2bdc07c8e87192e12ec5a7895f19462fca3acc885127a1d543ac8bf9191a227c444891703c624441d488dc8eb324f43aa83ef11321d64451888f03c633cc3c683a9114d224607b87d8910b24f403b8891110a115c6468903096e3a32442c891127a01dc3aa845707de2264442875999f21d62442ce8d096e221453c88aa913332344874891927a279449e807707de226c22b852f0b3208ec3ac88911131226e646889a98d7078c45f4bf98c7a23dc608493d8eaa01dc49e80f917f243ec605c0f91b1e251a5fcc0f91b1e29f25f9c0f905fa0be42f385990476098412e8c7706e204f41a58348962f115c58b448f85fa0be42f485e3091e14fc3144b1781f2325c25b8d8f14d924f650c8b17127a28425e1c63d160323dc50f493d927a2c0450f493d949a268483a84b708ae24f24efc9df096e1a4a4efc9df176f41d44d44b798c120d2258fc4bb20e92c5e328864b162122de16b88b69623287c57bcbc3141129362c28e06927b24f42c289ce927b381c4e7469388ae282227ac61b0d2513966c7893c80ef01dc3ac84e511ea13943aa83ef09e9225617b82df149913d65be826912ed139603b87590eaa13d444a84e511ce222455a875312152ad60f183ab156a245c488c5450bca14b42458911096616c255ac5470aee151448885e51cf6122a272c75309c9293e48a8e5d120d13963aa80770eb213d427283ef149e23aa272c3ef1102139420d4a7983c633ca527c8f1121d2786244878c912b21e43a983ef113e225444d88f18756316c20f82610d1113d63a9875509ea23c41f780f91346278403d8d8f083e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17f41de83b50f1130fe30385370f912bd664b8af485db0d0c1a282ed17851e26307863d0c162aec05a80b706cd02e6527865700ee0ef41da83a10bd205740aa8159017230fc0f68b751aaa00243c384b30ec21e2261fc5a1226e240a05cc5a10a3202e458b90a28eb31d644ec8a07096a27d23accc9b187e1d6264dc9cf097627aa64bc4c115b1321652d84bb147d31f602c805d046d1ba642d8833096a212a03bc5a1113217a40ae8155211605642d0860f0c7a01dc21a808d0a96154c30286070bf23d543744c63915a2f0a61ccabb0681077601181dd049e03025e1cbc316e92c5e0f68902929302b405c84668bd31edc2f483b7077e11c44a4861f11da2dd22f4c7b7077e0edc1dc85e905ce0c0c0f88b1697f3131426087f68bd317a48608bf8934f41d44d34c378a6216ac2ca4c0f8c32189a605c56f0ad208642e04bf9943e389c5044bf3816a2f4e28c8f54978702dc1294b8d8b0e274a5c2cabb06852dd655d802d165b05643e44b17830e06048c68159015a00b255dc2ed05de00b2135c41104d612c246bd27508691cde07f910d037d17a62f4847302ba13f439b844b09320ee43aec395081d17a687e90c70bd21d743db8bef18560e8458845e991ae43f42808b89130a2f545ff83f720fa1edc2f285e90742166420f826105ed23b6307863d05da14dc30548d795761d743db88ed11ae2fba476c3b9074223b446b8b1194d22e8257bc21f0c011d7657b87b707420ee4588875d16222cb45f68b1716912cb658883b9074229a45cf8b31162f161c3164b11898a13043b7d0c110691d76311875d1cb60fdc20f8075030a04f431585e109dd1d762cd876f0eba41c23b7c76f0c552bde57b8bd09603130c64a4af7898a1304860882e95772ffc5ea87b707420ee45348b88956b41d453a4aa38b3623da44cc54b1132154a534c3f708350b6605d81a905b1293e30785a11c1d29362b7844d054e170251bc5e705ed277e26b8634835706ac609498193be26022a8c2b30aa12836299854e934715f4836496f8566173a476c47111d924661ca841291db25bc61548d788e225ba3dac7b50b02161c5ac47b5981e16145b4479787721d6c30288d68eb70ee41b9c5a10a95052e3cb88ed0f6a052c50c8077134616741b985b5029628343ad8b211cee2462506c14b17fd0dce4d1879706e5268e4d1814b182627b64cb89e583c633cc54349df83c633cc53849a390f21e5e03b89a308e61f8422b8796934701dc68189a29387167c70749a38296268c1ac89c317fd27764ca89c594f22a124e1cc2b18262db42c284c10c59268e6a1807692e714dc2a5414b92e601dc0a589a308260e6c4b749a38c9618444c4c59d1c1d25ce03b814b08e625be2678aa2924f08942b6492583c622521b9c0770b3a18441b949158a5e2254488c1e313390dce7168e22829701dc0a58445210e0dcc20a490f838208e23e4c34721620d0a2dac6110b3a4442272c413072a0dce1cd849884d311c42da414b80ee18441f784730e6e052c888859f0b3a09a427288a113ce0dcc49844e584d201dc239814b0c2244442cd859f0e6e1394446890d03c61c52272c26900ee052c27287c90c2244442cf859d12d60fbc57489668f9301dc0a582690f92139244ac5e30a89139630891110b3a166c2cf898b171e01ec2728b8e84d301dc39b889504d2228a485c4950742380a44ac14b00ee09a444a48d798fa125244ac6112222166c2cf8737121e24442c288e284d3052c03b84730c2244442ce859b0b3e0fbc46b852f07de22541348df712d1235e5c88373131922565c88b3114ae16146cc488f8a6e177e0f6854c8297052c2ef80770f4b11cc66e47798f4a18aa3b7c617172d177e0a583598b361d4a160c53703de15320a5c0770e6e052c23987e109f2177c3b782c10ef2115c1ac8905119e223447081e3124a1e341d083e7092a14840dc84d10fc90d66239845706b22c2c4ac8ae303c6220c3c683a107ce125429081b109a220821acc47308ae0d644c187c983c611cc38a477980ee11cc3f08796858301dc39b814b08e61f8427c85df0ede1e5c22b8b130e6e243423984f9027a2fd43bc80f30582125a3b7c13d07de24c43cb84571142283c4e28a071cca06d40bc82610e291a4e310860a8bbf052c03b86930f6a177c03b873708e61dbc25787c88edf1dbc2598e488bbf177c58a895b1106161457245df88e60fbc2ef887d0966355a43ed0710c5a078c2c289688bbf115c23984f9027a125c259862b131a2fdc2ef81b518c6166412f83768f9341c40f1888e8f6b01dc222887c8d2701dc39b88a300ee11cc3f08797138e1a4c23983588f2f1114207802b004a007c3e4471789b6125a1b9c07b0bc6107a0a5c14b0b3e01dc3ad859f0c22388a0a5c59f00ee18446fe84730e6e0fbc0a58373162614bc2cc823b1cfa1c563c685e3874212621b9c473180a247c1acc497096630e2160c4d110c9052e1ac814b07de167c51b89c305be08ec73e82f68297167c03b86111bfa11cc27c815f0e6e0fbc2da910118b630dc2d4823b05820d042fe8607029639dc45989150c320dca2daca7d09d741d4257c4b3092d0d6603b87370c22167c6fe835886eb013424c43598b3e0fbc50f89c711462844504910118b616a411d83750bfa181c2b489af09ea285203cc8d712e501de03c8bc90f6a) (ReplayFast.packedGroup 6 0x17445758afb112e2b7a2e8c61f0ba20fdc3a786f7096612e4319881e8e9f2ba456c45d18c3e2bb42d7c64b0ba1141627481bb15ce2c0c8638af307561d3c3c6450393ca28621bbc97d13fe078c6798a6a840b25dc25c86f6837701dc31e87a1172e305c5cb8077082e13a41028b1517ba43041968c13131a2ef40dd90c504cf04f40c041bb88da0acc3e387c30a0a140c4b785af06ee06ec28e9217091a44ac33e814f1596315c2c88266840b2e5c03b8b15131a08144334b978c7a1e844e78b74971333ec8624b75933626dc50e81e319e62a2a590c0f719c12a1e07b82fc939f187c54389ce94e3135c30f8a70962f419c2c8896e95e327dc0f18cf314c9273e4e78af10fea2c044b44af1936e273c102880503c633cc4084a8789ae29c619485ee939f2c844ad89b7138e220c2c18ae4936f0b9c687474f83be1d3a443c4dd092d13a60ae84e9191a11e428b851509fa103c00f88870162025c0c144e982ba183430f8c8d08f2140427e84e90816273c4db8aba939f18f46bb87c8936f02340c249a38b06220a4a4c52f0b2924be0f182f6913315e46894885948a258c53c89d4907f0ea43b047d181ee363a3ddc1e30d111e761d58e028e9f0c7c2d646e5907e225c41a4077a15601da2f4c4c31679177e05e84608b9f12f44e7454f897e41d2158c4b9192908161598d4283a70c7418040b98896104203bc0b900ee0b9c86b82050172074c03b85df16a9081610280b903a601dc2f487870b9d081605c81d3149e195c03b82050bbe2d22102c2e7040a0ac425b854f0bbf00242e7c2e70b4232dc0ac82051946152c2a683b52105153e3b0862b0742185c71a8b66856316845b987d1096a0ac20e9c5e903a62ecc0e980b9195507c688586f083a717a405c892f0172074c5f78b49098237620e9c5e9017201dc1738205187e05640f8859b027a074c25a88970f3a0ac665189b70ec107c61738c3f027a07c45f48b9b112e074a0f8c2e7187e04f431e85df0a66183c3108f610c1611ec2a741d385622cc205cc1d30c7a435405c8c9715461eec1da81f11412435405c8c970c7a2a8c3dd83b503e2074c2f489f721aa02e464b863d15461eec1da81f10742074c4ff874f03a6276a0f8c5a118c60b9c4a68347034205640f88885120507c60f880b68173173c0e989e921aa02e22e7d0d503a617a420b85cf01730b9c10285e9187e05540ac80b90dca153c442c023016d153e1e190830a9d1b9623d86e4816f00b45e180b706ce2532158ccdd05611b96307863d0c3e02e43054205840a0c0a2e8c31f0c01173e50489ff0aaf27dc23686e513b50ac644b8b6c83a70bcc71190d521560ac471185e90aae074c299861d0b9e17445358ba705be33cc17c81df01ee153442986450edb0ca430045d18a6617441fb841b0742153c0ef8cf314960e9453245d194ae2df45988cf308da12d40ef8da50915074e2e881d308bd177e2ef8b4917da2f8c4be89a31609177e2ef8885113233745cb896d13462cc20e9c5d10aae0ac42f48c9703a61eec1d08949076a05640aa85a114e2181c55d854d0f621db2538c5a1192e318c1a08367016e2c5a4a4c94908da1d8425a8a4b21ce2d9a4a4cbc515fe25dc5e689a3167d1eee64b85a11291177e5e28bcd167e15f43dd45d195e2388a2abc2b11c4617a42ab8a710b9f388c30e85330b42325c2ef455795e217a45e48b21132e30a460f8be9150e0acc30d846d0ba2173c2ab807e83a716840e94af18c7a2a8a538cbc917362db444b8be891332bc466e8b04910b2e7c66e8bec8f771eec4bb4857868e342c1a147bb978a2bfc5e685ab064f0acc2e642ed84c2107a158c32703010abe15882af0725074e44c81d3076a02d405b836705d9074e2d08899077a074a193ce230bd205743dd864f149e0c9c5d9813d11090c9e3278bad14e20b7c1938d9f10ad1eee0ae813d0bd21eec5ff8bb3110b2e2466e8bd48f77388c31e85a111ee37845ff8c0302ba325c2d0813d161a1eec4c28bd50566328c62b85cf0b22221483345df8bbe37aa58bcb1716e9389e32283889c4742ac03b4e0b8896103a6fbd07514c137862f48bb2935b41d44d64dd9a0ea29aa6e5c59b2239355e2cd85529aab0c8c09d4d4383720dda695d075134133e683a89a480ef01dc67c4d038b362212372c4b50dc933e62f48cf91a0634ac5f78ba1112e2dca695c4b720ea29ac25b90750ec2295c1d28a4a9a0717a467c8cab9956301267ccbb3125f2f3c4978ce5a0ea299261fcc3f0d7a1f2400e802b0786153a66ec46d20f1334e00e802b0785331e02382328bc318ac2f0848a996f30fc35e854c99572d545ea8ca709761d82654c1fd0aa5329e5c483a516a9328e29b853516e9177e1da85de83a730fc2d0854b0a9a0ed40e98b748bbf427c2ef8b7497a72f4c3744ca1896e12ec25f8828993713045d54949929225cc6558b7498fb11b46e4437b8c32185c52e407780ee326c043860f0b4244441bd8f2f08cd0dee03b8c9b192e30fc52785a10a9615341da86bd05da2aec1bd837d18f9326e30785a100ee44440ae8159192e02e42a6854b076a07b48518b75015a119a64bc5a1003e02341de88d697a712e425e8b5294e724bc5d9478994e612d452440b982b205540ae85370a6a428c5e98b7480ef293c2d0865700ee0ed41de80b905da30fc2a686bd0c12)) (q (ReplayFast.packedGroup 6 0x1664043893b0ec20ea44b4459980f212bc2b985990b5e1d841d4896f1a5516be03c84af0ae6021c40f8599804a194430989890ba241d452b457399ca01e2277c88919f1021e0ae8087068e13bc42b450d943222244cb44af80f20bb42868733095e2fb2286c7331bed141683a893885db07740124079804a01e42fa82e705da143432889890a0a42ac2b941bb875606ea282c975178e2dec4fa8505167915ce2b989dd0b3226743b083ab0f8516664bd87bb16fd143603c82ed0a1915ce4f38a1712621d3c4fe450d804a07745e7850d004a07743d542ed804a19342fe857283b7220c4fb4079804a076c2f181dd05da16645f3846d00f116660ed85e305da00940ee85990dee20fc597459992f62dfc34481e30ba227f2176c1db0bc600944ba8b7b178e07745d283f70a5e2cf41d3859905da1e320eec50b1919076e2f181dd03b61c542d781dd03b600943be84570f571d1c41f8b728f0726640f18a1a8efb00944ba89f508ae2f2c4d18b3c8e2b14345e345af83ba009431e86551b0a155e2188186891f04f427641dd8e2a2f3c28681dd08ae00920eecbcf0b5e1c545e78557091e11b40ee448f8e2a123c4fe45578aae26723a3cbeb1ade2d1a2abc55717de11b424583a90606077c35e813d18ae2c5c5b745578aae2c8a2f1cd27004915ce26990ba8a1f009418f88c68a1b2f9c41f8b6a89df009405e850f0f7e1e0a16cc15505b1021e2ce80250ca2057404380230f91021e0ae857306860d1c043850d0a1e34f20eec99d164e30b40ee8bef030204f42778b1703be078c1818a1e83bb00940ae8343068e08ec15081dd0a1e294c3c144af907e2dc20eec02502ba1f24043802301821024286878283770ea45974079978e36c45cc407788b211440604025804a01dc03c81bb17ea0774536831b88e213aa0eec31b004a01dc03c81bb17ea22045d4407980f2009403b81dd2182382418dc07700f200945ec426b8a6216520eec079004a01dc3a38bbc80f301dc01281bb1831009603c802505ce07744c08a0483bb09ac3be81dd0a5e01e40128609124a178a0eec26b03ba01e418d807913090c6e190831a84d701e401282e7141107760ee8ab500f300943048079095e00943d5826b0fd60b74407c2f703c621f23f5c26b0f5606ec4ca8079004a18242f3426b8f56009417381bb0e8a285a03cc7ab004a0b9c0ee826b096e01e44f8426b8f562f440ee40b9817209aa3d5c77d004a18243d590c1101e179c4f084c1098a1faa407c2e7188643045fc47aba1561df43d5880f12fa25b44bb480f8f56009416e892e8f570094173877d0f5612dc4fb47ab938a27da3bec77d03ba009430481bb12291df601282e70376287a2f1c47112be16142f18e0287ff188430582fb8a720ffa012c2fb004a1df2190c1e306411df64c28a7914e902de23a80b685f71df417d84b319710bee3be82fb004a2ecc50484bf03a621723bec2fb004a2ad2387c3b309310bee01281bb140e00940dd81dd17fa1c3c1814025912a1df43d584c5004a0bec3f88a792182203a44ac77d0f56131401282fb112a43043fa489589661cee0f1873b0f191fc686087f090fb41d44a047ab804a21f43be40258efa1eac26284c1004a225486087f6912b1eac01281bb0eb11eae3be802520ea26842c2862c8e2b057438a8c8c8bcf078c2f3477d83ba06ec0128a1f08e224442f3c2f70bce225239dc3a109351c5628b8856804b009417d40b783d607e405b4025860600943878cb909662f42387c1df08e21c52012c301062e06ec615852f0f560c0418e830303f207ac0dd8377004a27a4839849907420ecc5884025804a1cec3be8bc303721c3c1a047ab83760c0c35e815d03be0ddc3d585450742126423a89e983d607e401649af93d2220c60789ae93d327842c289db13cb29e452549e1a0ea251a17dc2fb03b9273e3998a1c938b310c83a896f128d0bee17d84b70c5a26de2c2898da0ea292a28ac36705520a942b642fb92ee2bc4532908103a621320eec1bb00ee0bec60c41db82ba0d1c35e87c9074605741a381db00560d0c1ae8c8d08f2145427e81dd010e103a356c32319390bee0dd899d03761ab43e381bb131a1ab417d8a1e934f11ec29c86928d5b06ec4c68c2b1336077c356499b85ce0c0a4c6c1bb179d25be0f190fb13c241c24b6c4b720e21d8429f862c927741d449d481f9112269a2d7c5af13311f1e4e28a168f8729e452a45578aae160c57146e583be1e322d7c5af1c0e259a2d7c58312cd155e7038ae289d307e418143218f1a122417e41bb864206ec03b8bf6864306ec4c289b703760c8453a8cf314110dde0138b2c8643078c504408d811a061a18dca7914b506ee86a81ba8563187c18d8dc0840b0bbc3e441bb80ee13a40dd8205162a2f745c88b5f112e2c045de90c110cd081610282b113da2862158c1bb139e081419083770aae266c32582b112d2225c4bb4557864206ec4e7820506ee0fdc4788b750c960ac42ab8b3f0a0b078c1d3878c86ef27a45cd8b9f12da078c325878d05622cc41d48b7c864313a410283768563187c26790ba840b273c0dd85050562431c30f83210b5e0814372884c840b431c10290c716022db459f874f87ee23c22d7c5af173d0ac6282832109d2431c15845d18d12077c18142b190a60ac45d345058642273c0dd8505218e) (q (ReplayFast.packedGroup 6 0xe142cd815309530ee471d415382a61e4c004878b1a21054e1c283bd0b36223c254854b0c0a181c29a87bf0b3612a42a585350c0e18144478385077a00b449b859b0a960ef40a9853508a61462254c385077a166c44783b50952181430387890f7f00b40ad89368f13166c1c284a90a920ed448183bd085e114c28185198a321efa104c5b7041112a61c283bd0b36223c1da802d095212040ad84fd030b33d40c246158bf617f407744a9870a0ef42cd888f076a0094287860f10f200b4086847d06c200ec21784530a06061428c813d01d612a430584b306b71854315835a877b166c1de8ca88a1f166c32990b90a9610bc0c343858b36223c307838503ee0b3457785530a9a09fc2ff85350096021466687c300421e2428740d181a2025a4d7c535076e152a4d1c5530a9a14d41e149978246045c725479580121e521c2c38512fa260667b818692fb166c4b9c3bf1951257e19581c104691d5e8958670870b166c4bc8ca90aa6152c29a85ff03be25cc3078ccd0efa1d5c4af838486b712741ad497b8ace182a4bcd18f030d0e161c29071188525be025818692db46340c3476b9bfa00923abc757001233cc3b5496381b208da3bec75919e60c663be83188f131e24016495f8f2200b23e3c7c7164d250e0588a269283104401d493d805a05645c2493b88f60e7a49bc10d01dd01f603e8e98926716e42b4478b8f0e002425b878a9253142c64549259fda3c441309014865f3c8c73190b31c710af61fc82bd065d245650a857f13b5244612e837092170edc23a849891cf18844bc48bb8b36153244ac1a906851efe29b87be82ab056c0aa4385870a22522efc0af0bbd22b637488ab8e02177244acbcf0ec22fba15ed0f5057a097c1b1488985ce0c02442c19f01ca044a441c1a102d5220612191ee8e5b20a4396487d872a00b224fc49f153e12ec558449f896e127a414c8291e82390408e8f26907f0b3c13f4385870a2e82414c81f1ca6048c7bd481f822e046473642478b22091a407d0dd00750e6e1cd840c8efb3214260877c8fe3115c67b47eb8552171224ec49d13391f1e56b834d15191efe2fc860511761efa3e1d0a308c11efe8518bf300591eee23e80ee8f2312040ad87911c1613f23c8c4f709f2103c0ad90a282af055c27c478982b206023beca3b147e12dc52446e98dd217723a3c7150601100681d9039202640b481983910ab21644200449f89822a6a24ecc2b04862b5a0eac49d093e07523a2c54d0c0e0bfa39dc54d0c0e0c0a395c95f096e257238ac2e905d600b2374c44908c11a5622384608d13434401d45e98bd2209c2628b328bd312fc25b88288ba301548934573854e086a287c8ad0a1d155e5e986e90bd22ec2287ca2704b1143645682588a07054c0bf42b1856211664738a72870b2dcc1d28bce86b72b5c8f78a1e86331e2453142d985b22b8c57e84b516150b6657a84bb096e2b6a158cb73179e12d460241db869a20520d5c0570e55055624084f8816f214c25e8b48810f009403c84b3010e115c34480b702aa06ac3da8885097631920d5c4b302aa1a240d58585097627dc44189768357009425986550a520b64228845903b606ac2fa85571c1d06ae1c38341052e06ac6f74155804a12cc32a85290d120b9c18c874502aa12ec286415585ce188c16c802508a2116422b8655062e0e2417f838507e2077c1ad894f0b821e442b6815483b70d6c3ca8076816f009403c84b3010e115c34480b703b6140c6138bc7132a285c5b585830ae5076e17382b106321c5205bc02500f212cc04386550a52077422b82d90a02114422c868903b6140c05b85f5179e383c3a38431171102de01281dd0a1e02dc3be4503804a0bb619288c683b7009403c84b3010e195429481dd08ae0b64280845108b21a2417382b10a1e2f3c05bc13d218a1d1a043c02508ae01e404381db016e0bb44b184c70fe10bb62e88502816f01e4259808703b602dc1768b6d098e43044384503896611c448542ed89661cec4ed84c7218220120edc0870d2a076c17689970a5e25dc499894712fa186454a41db8d2a021c03c850303b61eec2c084bb1106276a3ddc4bb0642275a0edc1db0b022f323d5c7fb098e272a34ac2e7010e01e40e986948e8b1d1425d84bf105d1d1659c84c7108d1a5634a84bb097e20d234acb3f0a1b131c4264087810e1d142868695143d1d16012864d115601e22b9c1e31ac1143e1a187c90ae60d1a043c2e700f2021c2878bcf03a61cce43b84bd16e51c566828bc68d2b2dcc4ce89a318591a2631e80250c221954324842d0935189e2568a91094d178e30c8a8a8ba316142c089648b5f182424b459982ba13f22b9c0231a7914363e389948a0b08dc022823086ef15e46104079810e01e20aac5611b1902de17383030d7a05541bb80b7092d021e6a9802480f3021c5e8807889df227c313408780f2021c4d789e08357008c1294087810e06ac257c317193906ae03c8ce520ea2a2c6b78a4a810f01e404382e703560b744078744835706ac04382e70bea01e401284af0ca2262485584ef20e2078c49d876120ea0eac49b44ef8d2a0eac2778761125113be3a7881e895f021c1738079139e222483a8733128506ae04382e700f213bc2824087895e01e4043893d0a1a00943288613131242ac5f481ab0ec1021e25780790ae6) (ReplayFast.packedGroup 6 0x3046f78d449607190c2944a1b829613da276c4b3091e286c58b84ec9437190c0d48528895717b42f984aa89db123c25986430a5224cc3218647119a177416283f2891f0fb4308860d126612cc3568d3305b2286c58b85ed0c86191c2f984ed091e043c6d085dd09560db44668dce89db2c5c27680c09437190c32382c51b4217741b682a91b9d24ce22e8a1a87db0fb450d4843966a15dc59b44ed8bda17cc276448f821e2cb4117813887db123c1f683e107ce2d021f6c84307da123c2598b170c1e190c30886471266122459a8577166e14a42898b5118bd24ce5a08b170c1e17b432186110c8e17cc25684a7021e117422b8c5f07820b1435689331a4217746c882a704aa357c6e1855d06da2c6a421c3ed0c4a123c2598b170c1e17b42fa86430c22191c30985f3108617a422e84ad094e144c2858c5f058a24cc2ee825505460d0487681810ffe15dc4168cd1166d283e0c3806b1879210e30786110976210a1f6c48f0c1e18343088a0f07c20fb41f38b6b1606155a5b5cc59096617b42f984ad025a36aa5a8c5b9058a17725a0c60f0c222c0e22b83c11ba9283e30686110c262cf44ec848901f2238450d818708ae01d42108b2e89db111c253448f89661834309848f160613b44ec80f911c2283c50dc60d0c220ac2507c60d0c8614a40c085010a1604f48628b4689db123c58184850966183c321860d0c2612d42768a0f17ea03e4486852903021404285813d218a2f6a276cb030c86183430985831436300407c891b0a520604280850b027a13b45f54b038c1e18343088b6a891f183c308848f16ea16142c38bb8891f12cc30786110c26121425d84b716a22d2c2b88b030a02142c0c0848f16812d4632186131c56160407c88df16a214a40c085010a1604f42768b449087131c2c2884296eb183c3088b350b022cea5b5cbbb1796160c59e4b4f8c1a184c40184bd13b123ce30686110c2627d442580f311e52ce647980f711412cb60878136962f17b42f9805b09592c462dc85dc926717c42f686430a5224cc62f4b038c1e190c2948b4a87070c941c14371869a41ac1b8823b1cf12bee042827e95eb0d341b84787855a1e1a579c24d068d1f2e00e87ca95e3078c6784aed83ee168c2a64895834622521cdc47907352bae147828b05063fd2011c02b0046007461c42b5856a46ba39bc0df031a1cda068c04301a12ba60248cf6956b203c1ca803a875f168c1d74ab195d22ac455a4ae982ea2ad23ccc4410f312b9e32684d921752b6e56d817302de3bea56dcef102ea3e8a56cced51e7a05c47994ab59dee05bc7764401839611042004ab182e63e7a54fc2a504650ad693382b4953700c40314a95815e02f4231475d888a1d72545c01b1515265e0d181628f7f1efc4cb8e36952344ac35940ab839209740554a8b80520f121ccc02b00520bc41cc4a73822e3b3a536c283057529ae62983d314c7003c36cc0150db1296e52d8b0d104606c44684a5b94b6241c0d7885c94b706e40da87e68d0b0e5470545b38d0a16ca529c59b19ad29263228278944f167c13c4a17809a081a300c31f03f60bfc2fe86070c0219142a64a07863a281a50ac5390add281e0fd82fe8e1718ec47b444b88961032283c507029a44ac3854a0585aa194c6e585dd0aa611242e28701054e08c41198323008e07023c3c52f0f0e150a4ffc2cf13e3194c1c349ed8b3e44424f0c05b170a03940164727850a1c9a4eec051246d1d5e01980e102de032c0a6875700c5273e21f9094938b0a7c060499388720e441e8495f81c2062c0a6493781ca0f32487c095003e103a43cc0331a691f0e06c85230d291f0606a8445084e025400f840c8f7f048c08e8f208f270334032478b8882071c20047898232045c738431385c60d3418947879292077c11d82788e77167c32982cf0bb91cb604a827e8df706a4377911106d11b8608b8e508d93168c70d46af8b4232c232cc0c70d910b062d182c08a1f046c37d44a981ea1962252c0532245123662083d08803158c3708018800b1b1c33a8061000a0ae21d7c1f722390e1623680f509190d6e26d8528830b2d3c59c84c11759056e05d80bd0b8101a62cd806902a707ec39d40698b360e14034809103ee27ea034c38508ae0e142cd84a902a61384034805900b61e1c3c9800919421cb2034c153070a009428783bd082e166c447816d0a7a01a42a5853504ae138488d802d01ca03741958361056240a481c9013205a3eb47ad9021071a0f744c9803f075e1a1c35740ed8f663d9a034c153070a143c1de859b111e01a42998549065603b405882c5121d03b6195821b12be0b5c118406980d20e142cd888f077a0ed4016848102b6108c27e40698b3615340ef8153004a1e242cd888f070a0ef42878153076a00b4270860f00d211f431080ed01ce0cac1ad40ed88fa12b2034c0250b36223c12b80ed070a0ef42878153076a00b406e84e1082e05b4307847d0802039c0c2832b06c200ec8198fad202640843058993094a1abc81b902d00d210ec27387c0880303742cd888f04ae171c19583611f5a404c7c69021051a264c354914d1e720c347ff821b10f20a9c20040ed8b3615340ef8153004a03b43c4c7590aae1466678849e81db00942cd888f070a0ef40a983b501da00b21adcdb50c1503b607680e5027a13841ad84ac82a7)))) (q (q (ReplayFast.packedGroup 6 0x33c15a8ec9050a1b1415d8ed1035e06840bf88d88e230ad476481051c223b745d68ec7038e0ab41188ec5019e0a1402a8189017a02bc08a812d1d821c4436d86c51da20684761806f2302000c108c2111da91c4615a8ec9050a45348cd820b061a3b440d08710987f0ab476e81051c220ad41188c3f013604cc76c83e11da930fe76e8ed307ba3b52082cedd020a30e60658ec48e53175c23341058e520ad476481891daa15741f28a6b05223b4461c8105221e498261cc1a51d8a047476047119d8634dc3884c3383b20962394c0a10e523b6c618c43f1da91ca615a8ec90312069c0d48ec10e523b42108c0a9056a3b242ae843f04223b6c0d381a91d820c347684a21882a0cb451047298e523b1215acec518620ad40c4811d01963b0476781a5033e069c10f82231da23b0c76d8edd1d8e3b34143806f006a3b541f2843f13b91bd60678ec4856b3b3c11382b50dea44d4082c189034a06847608d3702091bd63378c311dba3084066926107ca3b52336c66d0de930c63718e109853047476242b5856a3b12610cc1f1d990ad660f80bb1d9a075e7088ed106da0a1c0658b1b1d8e0ad412d825d1d96075c1294c1f84463b3a246c3e50152027c1408391183e15540818ec7006a123260fc09f188e00d4071458b9da60e342c546e3844e3b3a109c19900a60c3437191810cb6466c00882128dc7002c00686e28dbf0a0414c829b1d923b440e5830d0426444c36f4c0f8e1a070a5fccbf917fb03647084bf98392077c76a8edd0aaa030c059803507ca019462386711dae036c3308ecd04ba079c49983950846103a5f9c3790ddd1c3608a811d02263b020f2c28304ba0ad4386920a82130f9476e40e39d9e087c763400380b21b0c36391950cc2429c0848105061a000c0718d371d9e3b4411681a11a7a3b1c0608ecb053607947664bed975a3b1a5f5c3e30a463b625f4c18f050e1a2a145c28505163b348da8eca978706345e14be38aba3b725eececd0d0708bc76742b784ba0ada2c5c5591da624cc1ee8d230d06162a5edc5590b2210125e9c12f01352f46038912086cb3b2c1b28ec2978712847604bb99da61d76211875c9763016406c88cc975b08b47674b5b86be3b3a58dc21f1d9d2b2625088419db20f8476e46d19d9e100609681311c220f8c76c435f9d8a06240c58191031e3b0c76d8ed1110a045409681311c223b6476a83e306be45ec4c8909a86bf2e5476588850da21b6c2008ec9054a087c11183231d8e3b341af81c904ba0cb49054401972a3b2c76a8885025a38440988ed907c6045402d84011dbe2334377836b06f23b3415d85c7157910062008b5b000e30c22f4c563071a11041ec41e5839209740f291dd2415155e2ab85e91942131c26088408f57167c16687aa95632ac46d14a8396362b3c1a68a8292b729f458a834d159125464ad8947069a25420edc81103b6208a5d4c10304710486090812702523c72331c0cb0cc52e7e5cf826104ba3b925cfcee104be3e025cdc79b10992e661c68d22972f38346f685631ad92e4602683c897132e242ad855d1be12e266b885591ac52e160338c3295a70d1c0d0834091471f7c47780f711391e6e569879b11452df6075816296eb14fc59a4ab994ca2ae41a68afe96d700ac1e345938a62164a349c4710d251d162cd81fb0e892d46744911c969f0d346bd4b4183f6372a3bcc0f30ef12c0e121894895ef098412f8f4895b30b342ee4a0f8c9637124eac1191eb126ee7798ad89207240c4dd8e1904ba387a4ddc25f04c239d24cbc5330c3a15bc57b911c92673b1c29f8ed28d8305c40df413f8d8204fc5b149039c3a39cc1318e8a91ef187c2f748f38b42240a450c59f11ed1abe1dc87410d5d202e014847f0fb713f44cb84f68fab14dc0f786ae8f5707cc13c46a784da473a2e5d20f0d4d12a63078613095227442bb89d28953183c30985850afe282a1f6c6ff0e09019e25483ed00ce12242e580f713761eaa2afc55f13251eae306860f10ca380c4374639884e035422284628b972d3c30984bb097e1fda254c0670c2221342548067024a049c50744a980ce184430685cb0f5612a407c863889531eac309860d09521f523d5c60d0c2612fc07b80f51141172e03386110c2623cc3ed85cb0f551f6e47986110fb6131c46945cb80ce23cc30883ed01e63664405406780ce0fb42598dbb091f17b42f9812d0959019e4998b03091e275408a8b4100ce19bc37f83ed0c22377c6f68489212a2cec22085ca968312cc3d94b0393aa184430783c1085e105c1d0811516060f8c5a08d25191e19c433e8aca9607184430783c1085e108c20b811500ce19bc33886ff0cfa2d445658b0296a3323c4c98c929683183c308806700c20f8c0628dd5191e10bc1e049d587da2752596c51b08c92c5e217836e960734944c98d2893ab00cc634493387da31a2276c89f0c51123e24789330966190c58b84551256030427685289257190c289852889db123c27683ed0966183458185b913aa24ac48f860d0c22184c50f80f9179d275628585130bda17cc0c090ed095924ae3078611165a27544958bbc93ab183c3088613091212ec07c85711c062752596c60f0c22184c5968489097615c470188dc965b184447a4b038c860b1432385dc89db12cc58b84ed091e24cc2fa86430c8e0d0458185130a22) (ReplayFast.packedGroup 6 0x92402a8ec1032601bc76a80e3055a3b7c76782271dba38442ac8310855b020c013857284933b5401384410ae63b7a041c13d00aa092409e82ad054a0d2402a8ec103263b5406e8021020a112476e80c11d8a0ad406c866f010638421a4c0550cc20922156c2ad1db90b5e02a8ec100de064c06e80e30cb50ab609e80551d8200840828249054e0ab421b80c101b603647628ecd1c22075e08e81d6855b015409e8249054e19842aa80551d82064c0378ed501c63b3c11383111c21092630a839d0ad218140774241831a3b12105c29b05423b3476586f517a1067602a8ec1004204144a780db1da20fc41868ec8832b038c2c68ecb00e22772074cc1f1d910396354919b039602ae186820a80ab3b5407480ab1dbe0a9c76482a31d96072c071805517c60ae202ac0e901563b7c1538ec900aa039476182a91da20a8c7658333053a3b3437a8195017e01bc07180dd00521b0c8cd912b0db24602055c0e901563b3414b82991d963b240ce86c30482155487b424181d202ac76682991d920394761829b1da20a5c765833301ce0d2476e855b159d06760728ec301d202ac766829b1da20a5c765833305323b240e58195017e038c06e8029232a44ac12481510b221b1a055ced5033a3b240558e1100a2039476180e9054a3b4437a819500de038c22090e322820902055c0e51d8603a40ce8ec9054a3b4414f8ecb06663b44762836d0dea02ac1108ec680330f4c00c419d8aca015437a819501d20394761806f01c6438c8a09103033a3b44120cec50d8a172476e419d85423b2c0e580191da9065607284a51d8503a676280e91dbe15940728ec303160b5c764805501ca3b0c03780e3004204140ce80c101860e4c12082ad1dae065476880dd005228841b443d3802a0f62156ced501d23b7c16b8ec90ac60ab2074c19d032a3b4407480e5005231bc3f585c10aaa3b541568ed70cda43a437d42ad804204140ce80c10186065476882d71d92039476180e301ba10e41568edb07a612960c58ec487a72b2453542ad80aa01bc0cb839304820ab20d6d17b132506760d6819d1d9610dc05981951da20b5c76480e51d86038c12a84471daa3b7c76d8563032e2f420d6c2d701ca03a43308447088a13fc0d6835f987238420d6cec3088a3b5c2238edb09ce3b7c0bf856d1d8a033c7668ec91daa158c47c81ad0456213c0098ec6833b10dc0718b5b088a0394761806f01c610dc16b8ec900aa0e4c120819d1dbe46048bd80dd004e3b5c12c832d16c63b6c76a856307222b241e9419d81ba009c227844d1db6129476b419581ca3b0c07380dd004e0d2c0ce85c304820654227844d0d063b6a0cac5c30482067433080e51d860d2c16b8ec901ce009c35585551daa0d7c0ca80e301ba00a41998bd10db3054421c86c789c6105476b46ab8b8a0672341ced716c60ccc1af466d89f210522e1c0e7033a0394761819500de038c16b8ec900aa19841c98021020a10dc6188edb0dba1b1c1a5802707e63b14766836d0576171c2e1855521ee0d7a330c021020a030c8ea419d81ca3b0c16b8ec90042041476f86610186030422384451daa3b6c76b84e703390d7e1af8eca833b35cc336819c8cc33b7c0728ec3032a0b5c764805500de038c2b2918122f63b542b186d907b115962208ed486bf0d0c12c42d79daa31bc63880e901ce009c10d835f1dbe15540728ec305ae1b8c708844101ba009c22284471dae3b6c76e839109ce0f941e98bdb0de23b2c89584a596c60cb412c42d7804204140608bfd0042041406080c301d2039c013821b01ca3b0c0718c6f18e20d7c76f84410aaa01bc76e83e516b61aaa15ac0d91d8a384408e83e524c1038e15a80e31dbe0a2461040e388920ad41408021004e041406084a504b23b2c1418ecd05ae2fe407142d785ae16fa252c28100420ad4014801b004e31c46378abb08fa086c1afc56512f50ad6764802105170a4c76f810508920a2a156cb63048f0cb41b440a5814a0d7a009cec9038e3b5400c86c70d96429c37c84410ac604541ec83d70026091c0018eda848f04546978ec1025e2102108c29d23a9070e065812900c504b6147824680072f7476e8ed500063b7c2ac844100b2111c06c810501820a040e18ed90f863b145e182ad019e04b41ee8ed30846128476b8ec1072212941ec400380b2111c06c810501820a040e18ed91d8a2f0c76a82a705463b24765855d21ee128400141c381b2111c76a8ec500b2041476e83e101821a0c76680cf025a2ec415382a31da23b24765818f06da157487b86c72336199c36d81c314da146c2e38466825b3b7476a8edf0ab23b3402c80d9020a0304140812d138a088410c8ecb04ee3b1c12e8960825b3b7476a8edf0ab211047628ecd019e3b242b68bad14d620b4118818d025a3b020f3d1030e0504160f38ecd020a1a0c70841e7820a384476e821103ce1c442e48edf0cc20ad476482851d9e0ad476480bd017608b476381c7057215542e14661822a0ad47648285031202f40578ecf025a000e0018ec083cf02bc15a8ec9050a3b740828e110176026c0e08045126600740178ec7038e1e3c15c86c30cc2079c12d825d04a63b2a3c7c55d1da908460828e111d8a033c15a8ec9050a3b7402a81890b8e2eb461f8711013624cc6ab878f1056310436d86d7233608443454c419d8a)) (q (ReplayFast.packedGroup 6 0x19bc08492608043045476680070186004c70886ff1d9e100410f89931d8e3b5c8d780210aaa1c945dc400f887e1bfc00380c30026384402883d9001e015434540079daa016c053800680b7004c70880650dea0174764828517c6020c76e4007814a016c04e8439087e3b5c0038eda813b019402e8ec9050a1bd409f4007888e004c708810522a6001c1ef8beb0139001e032805d1d920a140098e110dea1e6476f8edd0546157476590f70d9643bc37c866f07aa001c3c940a580ca017476482850026384437a8ec1014a155406e8edf1dba020c21f800481bb019402e8ec9050a1bd406e40a580ca017476482850dea029476f80dd8882064a052cec100ca017476480131c223b742ae83e50f9a1c9c3678005800a3b6a04eced30846118202ec05d053e3b2c1538edf00ca1bd40098e111dba172458d8ec70e2602942c886db1dae26443ae83531da5017602e810522a63b5c76a805d020a02741aa8eda813b017476e843900ca1bd40098e11020a03042248edf0ab20a24369809d1d9d029614182b6813b02940cd8ec080cb3b340328edc81031c34762406581d21e3c0098e110102017461c8ec91daa0f9476782291d8e071c01a80650cde1bfc87782b901520f5a040c0e901023b7c0098e1105260d7c76a844101070f943354081820a002202cc2892301004e5ee80d91d8a01640828ed50102004c76f844901820a9c15182a91d923b2c76890f723361b6c3918bec80273b5476e85c9175a3b1c2c5809b0dc6004a040c0d91dba0164082855d0ab23b2476f82a723a901560c88ec4804319bc8db80211da2087c76386772282163476587231d890086058821f1d8e030c082821b0b1a07140f28eca8013036c10840059d8a384408e800500123b34767802117e63b42010c0a1014e017400cd1151d9100160828005053a0fca004c019023a02840538003020a01747648ed50d6e10e40048ed11dae4984377867506d600841b486671a6e3b0c1968c0f0a360202002cec51c223b340028ec900aa384400c81d680ab3b1470880051d920064041809d06a2015204ec105003234dc76182470101020e0808437020a148c03b8c5f0ed2159c76a84391dae0e6c25640058032047405080a70152000c08286b71da21bbc1b4836b065a020c69b8ec30102146c62f8c0f0ed2199c2aa80048103029c38384e301021aea041c0030042015676b84391da900860c383cc80330a9c1548ec90d6e3b42001c105004200a402a8ec11daa00647618083086e110421f84391dbe3b6c76b84f3081a0d44762852300ee3b64153829d0552047c7648ecd1da2000c35b8e108107006476180551d82038c06e8021020a054476d809d01063b7c072844f01820aac06c8ec51d9a384408e830e81073b540d58ec90ac6054476d809d032a015476080e30482020a04ec1ab1d923b5402a8ec101c6082c04e82491dbe158c1098ed105423b2c87b86cb0df235cc2f48ed7210e3b4a04ec0bf03563b240a88edb1daa015476080dd013a1bd4766819d053a0a5c0858edf1d961a842b181e6849306ac76480551d82038c06e82a905463b447658199061a3222105c1ab1d92054476d80191d86015476080e301ba13cc76b80730416092476f82a91da2066418342498416006476181511db613cc76b84e303563b2476a80551d82038c2b18213080a3b442c882a11d95082e05f81511db6015476080dd013a1bd4766819d053a0a5c0858edf1d961a6c6fd820a835706ac14f8ecb00e2038c14c8ecd0dea01547608053054a3b440cc9181229a03747628d310d7629cc1138e10841700647618ed509c613cc2848ed68357054476d819500aa3b040108105088e3b14060818d01b2384408e81511db600647618ed500aa3b0407180dd1a6206ac03983df1dae3b4c2799086832b008408280c306a905460a88ec900aa3b040cd8ed501c6307c7668ecf0dea089c10f820b1c223b1c01a80650cf206544ee86f90aaa4412105c2271dba0f9470841519d8a05447668ed504923b7c2b180551d82038c76782ad0196082a156c19b010509260a88ecd053a03941248ec481cb00647618029004e01c40398ecb01ca3b5a124c1511d9a0a7433080551d82066c07180dd1a620474539820b845e38420c9c5630105054637a80551d82066c76a80e3027f2f8c04140e5889a09640b084148107314c53183d88033020c76880191d9a0394010810500aa04f4014801b06d22aec3dd40838032020c766401980323b7c0108105053a31ec00c84491dbd020e07286f501063b2402a8ec107ea01547608021020a10dc06080d91c221adc76240e58dea006476f80831d92015409e86151d82064c76a80e301ba041415482a31da23b2c186833301ca0b5c0a8843f09c63b6c8e8847d237d00660418ec900aa3b040c98ed501c6158c2208019027e3b3437a82ad061a082c768413f80323b540418ec90ac6015476082970dbe3b2a00cced501063b242b180551d82037401081050032030c37a824901823b341868447088a3b447678edb1dae0de4390813e80333b5422080831d92158c02a8ec1032601bc02980e321c61a3c88186f900310ab676a844100aa3b040c980e300de020c76485630d71092676a80551d82037401081050186030422384451db62f9476b4083804e020c12486f51d9a0a6410d42498106) (q (ReplayFast.packedGroup 6 0x3e407a87f68dbf0eac41244f585ce0c74686428b8516021a189c4f506251b7636f86dc893f127c55346df9c2e2d2a36ed07514811736309808084cf099c8ee43358b4a024413e43158f0e1732189c2e3069a18641899075062a12fc19a41018b3e040236ccddb09311b4e0ef899a83772cf40dd8b5c8da3134467446cf8b3a31d2365c655071117ee32882b689b32b9c26c85fb092d1b1e2d18c748d8707cc18146c1869a244483546bb81ee2ca209bc4d1026d016e048805a8d7306440df46b78932182418046ab8b36423a350cb530b06300234cc20b20911a4e22992008d1f183c31e88ed137d1a0e90182768cf3191c32185dc8cef1ed46088777184d19b67e18f0d02e23eaa332d07309310ec63788665076119ae02b844122f9198e244803f0761198631d860b0903120423f802c8cb7275474c433d83420cf45be4631815e02f423345098a12230230ac14b192117a657b80008b230d8455d8856886f018c2c8866e816b2df421b80b5080a1c522e8c0330196048c03044778c1211d423b89e90605173e2f485d10b9e27aa2f4c7f70ffa12d43fd45d1898612e44e545c38892119a2c8d1350dc1162e0fb82cd1aae16061bc827e823f047c71745738f362e6c47a80f313ed159e4da84bb136515964cf88a501f228922b1c1e903ea00b2284c50911a115864868583123514ee29d8b3901ea03cc4fa453b90961f9407c88028a1f181c5624509869a22ca27fc3a5096a124429081750841137e1708d9e89933d143c48f7c894b2a2c24c429193ce03cc474428d85220a347f7448d9802342448d447d83ee355a19ac77b066a1c6488990f683b3181c2fe86030c120764901820f0ad510de075816886bf062c1af410983160422206c6110d251016205880a8803166c502436d804e0db2043c53d010d01e629e807883cf036c0f343f58caa14a2055c65301550fce19489de80bb188402e400b81b6002a15ed12905790fc618e8dcc87b3135449543d7818a2a6a1eac2cf144d0f4e3108a1487a305bc4af43cd8b3e20fa1cdc19f21d90df62fb85ff0ade03221bcc0d5162d0dde06f850e86db006c3c8411b8236207a1b3c5a315dd0d965d4823686bf031c3604355808e10bc8c781f7078a0f041cb849686a7068469e434986fa1922199c4f321410c461ee8b98861b15dc5b043078b3e31d216bc28b00490ae61dc874121c10ade3078dac856b14cc84e8569054e05ea156c4d9092d0aae32a8d1719590a862d28c74853f160c836429989be0ca431b428b8b4a383a124c60f21bd091e2cf908c848318446664213838e16341a04211809a2dac103420b984a30b42d58c2a83ff01b402880c52055079e224872883cb188425641578a2e055a0ebc6551b0903a60748b9f1dc5073e7f783331fed071e152821a835706841b3419d843a17720cdca370a8506561d4849083270b1c4f8417b889e17020a8c5830b022dca09fc18d037d042e09287428213048c3ab410581e603dc46241018c962b62074c075173e3dfc1318f8881cb009c0158cd311e60f1a053c8a3014e03d407c8800814f211407989ee8143132438286990dfe1ad41e880a7014206fa071c34d15c903760708878815b05243f583408157167c68f40a98c32292a052ca5b1f9900160028631014a16142bf8c08814b18c460a853d0c620dda04ec02b04ad020e18e83048103167466640658b3e07d44fd405d8a7215a202dc5a504fd01662229108801b00347868f0304ba3c2202ac59f0b4a118a01ac0db212d00be13f83a10dc900860ff83028033163c21a40158c7a31d2009c4291231003e0678058801b003480782611fd10036131825f1fcd002e14e85d705b5001e213875f19ed001629d8ad50ac22dba001c04b10f900060018ec9183e000c764800f1d82004c7088ec5023a0004054800701863b341418ecb1daa3b742c6848d0aaa3b5c61a8bb88007000400380ad051500060008ed5001e3b040098441087e001476f4001801e3b040098e111852000c0008ec9001601c40378ecb1d860cfc9014001801e3b040098e111852003c76080070186004c7088051001a0dac000866f0cea199c762818d0cc61a2c037817a8003001c06180131c22018400c800100290036001800f1d82003412080148033003c1208ec0802b0054766800f1d82004c2e88e10802b000c767837900160036038806f06c9002e0078ec1000e3b140c680c300263844028904e8007003c76080070186004c7088ed103323b1408e80191842001c06180131c2201440078ec11da206640059181233645340018ec9061a02ac0088f388007003c7608ed10332004c7088051000e030c005868b0cde00347698015005e00d476381cf000e02c405680131c22000c10d855510fa3b5c76a86d31db900560078ec11da206640098e1100a2001c061800b0006041404090f2801b004c70880370029002e768800f1d820004006800b1d8e005433790ef01562c6c7644015800e030c0098e1100060414040806080173b140098e110016003c760800701860474892400f800e036c76a8ecd00423b2414280550cde1bfc877800f17c60ae400a83d4801f01543378ecd00423b2414280131c220f8c76c8be30942003c76d40558026384400380c30006041408981150da24982010c003020a044c76a8115000e030c0098e110042) (ReplayFast.packedGroup 6 0x41d422c80eb1c6a0e84299875b0c4601a452b88b31a3a251a0a8c1510289145686080ea88b303ac134c58504d1054626084c70b0a430442a4145a0ea161453e40eb82a20ebc0a280eb167d0ad62ab862a81d705440a280eb0b0e0ad40fd8a610c32020c67e8848856b0514075858714c227cc3d8815101d605142c38a6108b2447432290750966188415a852888b323ec5d7414588b205440fd814508b2054450683a1060a178425f831d1069143618b8304895b03d4000414588b205440fd81510976051222cc45913b6054422c84ad149633cc0ef8979141912b64ed81e503be28341d08b8111c5116622c80eb0b0e12ec4d644598976054483881df0289079645f8cf3114d05160d98a0c81d7188407584b302a2372c71a804d0b36116422b83c3216a33041e984a703ca087c0a240eb82a2372c0fd81511b9603ac0ef892a81d705445a080ea87b3253435e81a10a2903ae0a88dcb03be38d4026862300d2166c07583d90966143422b83c3216a33046e5862107a6189c10f84ac8a1b12ec311876f117e1d62256c59b111e18f46e58e35009a14cc307862109aa1c9c014847b07a6129c256814584422a72075c1511b96077c0758651028a0f660a88e3503670e842f040eb82a203ac1b08e350a6618844518ab5056d03ae0a88dcb03be03ac0d981fb147633cc4e541b382a2166c307911102a238d4311806905aa0de46e581fb03be06cc2b281458c460512075c151075e05442cd860f222205446e581fb05aa03ac0a88e350c4601a41bc8dcb03be15940a2c5190eb103ae0a88dcb07b207ec2cd888f02a238d43ae862300d2372c02685330c4203ac83a8a59144a269449c88a914be051444043d9897606ce0a88dcb1c6a013431180690b3614cc307862107b20b04167873b193a16e41bc821f04f60f4c28681b30e4d0f660a8859b0c1e44440a88dcb1c6a0e84311806903f6294c2d4907507b2153a2b2c5330c42228c6e58e35009a183c22b83c307a60e6411082bd1569153e50c874b11610f661ec854f12421d2c43d454f8486122c2f2859487b3159424840eb8c1e11e433082f101d613f20e9c61303a6020c30187ea82a3188c2a7884107b220fc25f84bb104a13d40a843d99082153c1ec81f3136e2d7c2c38c170b3e0b343d5827f00d608cc4cd920292bb16142c38c1689eb184c0f984f5063a1eac0ec82fe90830f6441f8841104a25743e88a7c92bb16143e88a4a87b3153c311883f12ba0ac425d81510626167c16686510c7a17742db85b908ba09141ec80c08a9f267c41f8825097e2f642c2854f149526ce05882190a09267e4cf862313420c4c2c28a7d163e2ef24d0c31d1111267e41f884112ba0c8625d8b5f16da0c844b4495d936e2f6243fc96514f225743b2887e85f70bec2b549659342229c5208a3b18d624d2305cacd0afe2a922a4c60f0a92182a418c57f0af625922ddc5bb106125c64ae857f12e10dce1da8372931b01240c3497b92f615ec5c6497b93ae15fc509495f890213da4a7c2c90d9524f62d1908c926707f40f6802c8b872af42e1403d807a00ea495d07113ed24665a688db166e3a1c4e949118976326a305c4930c1523e6705814a91eb2e1c13d48f38a96181424a48f18aa615341df86e691db194c15b48d3805a1b9c1da90e089e3184432884db09e2126c4e189788b9b18f42e6474f91e21d3c1f78aab1685234630b8e210bd612cc2358496917b161445e48cd97ae301a462c7470465230600d8096916f2d7c452c57f1819055e23c815684a300ac12848a38b6e15a2163c653058e2c44060403d807a0af244dc24d04f1224607981af1e6d220e302849690fb18142584879813608ca427c04d198d21064ed8585142120fe59f85851779209643385851069207e23d83fe9017022c1e2480386460aaa400c3230d951cde08b87368ffb167c63a87fb808206023fbc31316e51dbe44d88d286271fdc189898d0ede2d523fbcd5306251f3626683f486270c4c3da87cd15522cfc356883505c612bc6cf89da8f9b0c4c3da8a230d5a1f3425789a08fd7061c122808115d10c4e52583131aa62d5483a876f898a1dba189ca4b15522d7c59f831315c91f3651d84df100d1eee32a83868f6b2dcc0a880a885570aac1fa415196be05445b847af83020e6c09c40a9815218a2071c79b14621e6c0718a8e8f372aa41a68a4a8f33274c53c89608f2b0c1c012479388e20ffa336c2b30cd91e4644183868d870b9c361478f87320f123c3c49919c6061c02583c48eef08d43bb82308ef708d411880470eef035c0e04769910a06023afc1a1030113c638b84db0a5213c40c047578dc622422b8cb4b0ae23622392c2d30e491b4e36985448ccb1e5433247498f2a1d22349c7950d2519863ca866089031e54240468f8f2a1a3a23bc79508ed158e3ca85628b231e542c843538f2a0d4a155c79505551d1e3ca88b681cb1e5407242fb8f2a0bea1ffc79507fd064e3ca81928e531e548a940038f2a000a004c79500111b9e3ca86e68e4f1e544df47258f2a1eba391c7950e8d1c863ca893c8e2b1e5443e47138f2a38f2388c7950e2901de3ca80768e1b1e544f447058f2a2aea381c7951bdd1bee3ca8d3c85a31e5416846f58f2a2332378c795129d0b1e3ca82c681831e54060402d8f2a00b2377c79520e51b9612280788dc7))))) (q (q (q (ReplayFast.packedGroup 6 0x6cc847410d8afe16140108184815b02b40a2810d00420c6c1b1410d821a008448a410d828a02b40108623021a01a40a8826905be2d9c29888d084d329042bb8a42821b043416c814500422d9c0e5c57716bd0546010830d16b104360e582df028a02b417a859b135e054446e8d9312fa223c83a882f005a12cc0868cf32236340a0a8c1cb05be02b41348150839705140e580ad05ea166c0a88617126a229c51c897d111e01ec04c86ef05721c5c40380f300010ae62cd8145147229140568a3f0c5612cc26288070da223cc15c8a3c83970bd40a8861703950bd60a88577028a02b45ac8a4105be09a66e4846b09d505460a280ad00422d844b088db07f2166c0a88b2b04d212cc6748b4311e60ae61fb83a11a0d09a60a2802120ea290a0a8c021028a0fe452186190395051601086230b0a15fc0a2897b141601a42c2857f14160b642bf889d125a05444f1807b04d20f9c21042698afe2eda0a8c57f1352186422b82f4828b15fc2c380ad0042051454086190c56131c8608868828b05143118069028a02b40a884f10afe16140108a7703bb353442f4151815a051401081510b3625cc15c81dd0966223c38941dd92e626bc2bf888f005a0db433283a120ea29fc5288a6914cd0516056814505b209a20c2ca7711f622f20a2c0ad004205142cd818508ae07744b9857f07ce131c44786ef0e2e1f7c41d8d1d0fdd077601080ad028a061483a859b12e615fc457888f0dde1c5c40684c70ef106160a2857f015a00840c28619039607741f384c1120225fc68e8b8283bb02b40a2802120ea06120e5c797015906162bf88af14fe24fc87e8a5100f6347420e83a107ee339c53341458afe1614010898714ee242430c8cd9117a05141f384571a3a2e2a056c1dd015a05242bd8b70829300845b340ad83ba06140108623029202b40e58b370aee01a459a40ad8b3e0084311865100d20c4c6fe82cd0bea177422a80ac8397188c03480210c46227c0e585770db9072e66a8b4c829306140ee802102922cdc2bb82d9166905260c2814903950b662cf858a829319442cf8021059a115c2ee870108aa05240f2c8f504f1072e0c2859f03ba008448c8577059a072c2b841dd8042161c2bf81dd178212ec16c41dd830a0084311832103ba0792190c59f0afe16141ab83210b162ed21abc59f0afe16142c58a0a8643167c2c584bb0afe1614737890883cb167c2bf8585176a0b340fb805b04fe022c4d141dd80d212ec0a241cb9c3607dc2c04185804206140e581e5004a0774254897b13a637f42bb859b13a107760c281e5004a072c010832106c6105416f8b670af62da40ee8c7d16890c860c281e5004a072c31e80210ca20adc42181850c7a07940128651056e0c841ab43f994861e645ab41e5804224540e5802103ca0d8c20a8765093d07960e583570c4a2cfc0f2896510fe1d9446c4357839600841ab8e2113a50d5e0e5802108b2061431e802106ae009403c8651056e22da1abc1cb004238845218b370eca236a0e5c185004216142c3857f039612ec1f384c1176a25c45e08bab0c1e166c22b876b16ee347447741cb8afe00840e58bb685eb336450141cb8042072c2c3857f05b341d454041cb8afe16140c2863d0042072c32882b706ad072e2bf81850042072c83a8a5c839741d401281ca830b00840c282d907f20bd450c897b13a6248c2b384570486272439c83ef07ee2aac4e642f58966008431182f506c60f3420a84bf0b76200c25b857b10622da427a8ae0896f2d844b084f515b9127e46d857b11bd0bd63128623062601a459f81e583ca077c6ab88bb074214ac594848505ea17aa22cd07506c50fe616c83f8879b182c2bd8aa086c7290c2bd8a4685b300842c3857f06c612ec26389ef12e22acc52e8bc1177e211427a86ad15f106160108623079a116439587590632127c2ab818509ea0b643568415123a12dc2bd8b4c89eb0b7c5a74459879a0fe683a83f8882b2cdc2bd8b3a87f300847108a42879b00842bf891106c715fc0108363176e15fc2c3802120ea297454090710bc2077c1d08d5686c715fc2c28357a0ea29da0e5ce6f115d03ae0e586e8804303ac0108a4a81d70c6c07541f585ce220c206402181d6354c07580210b0e07d426384c121822162041c1fb010507d601085870bc618aa010c0eb08b20084328859f059a17742db85b908ba03042898c80804311641d780208397035413d402188b2072c0f98459039603ac6f181f50c7a0b9c01086110f2507d622c81cb0b3e0b343d584f504fe480c035823283970d5c22c81cb01d607d422c80eb0c7a167c88f41f58c420d8c0fa81e908e218f416686110c4601742b187050e4e430419583cd078a12621e6c9b30c421a4c088889510f90d8e166859f0c4609fc860832b00d608e21abc58508b2072c166859f01d6188c1ab81df17b213045008cf1157d0d5e13c9203046208cc19582c7826632e20e5c4590ca603ac30889c308b2327439d80eb079a087c2db865301560f4c20a81cb060e1ff401d41cb88b2327439d85b9043e16dc167865301d60dac2cf81e9045a07d412c827b01aa025416386cf06c60d5c1fc81cb234e1b521e6c73b0b6e0f541e680d508c216d404792031c9911660758d5308b238d41d080eb0a661d6c31180690a2a146426384c10fda20e468e89068a33) (ReplayFast.packedGroup 6 0x14e439140b986ca0c140ef81fb0fee081423b81f901721c8a23bcc19079e22643c68c1c817311ec102803506ca0c140fd8ccf07821f1c3fb81df06c2184c31083d304420e7c18490690bbe0b7423b80b902e21094486878d122d10961d283a9171d0f3e1d383a916f50e765638d7b131502e605c897486cb430404041b1836206bc58541b590b606d4410408182d20202155c39d09e102064448080829308dc4d9821281030c04040814881732f1c6bd8ab6816b410475283eb208d02066e68080813308143e340818132231c18082eb060a07ac0fc802d0c0e17f4301860903f602d404c80350c260f3c08980b9017602f41e080810556302c1b243cf86020b7419783ce81732214494839f1532109405c44138f8e082c812439d8b0e161443140b5816a09c62d78300816b133404c40a587be3f2204ccdcd1112026405a83010bfa00d42f78557014902d604c8305060205a40fc871105d60c5c01a839d016a12a4049827101622af420944af866a363442344a9895e12a419744af86c2076c6be87e689530c5c08980bb02b60aac209c05d06c90e7618b845e8133222404c41498c1217f40a44099806a02641ce81f90e4600a4180836305ba17f486483cf0bbe044c0b4832e879f08140ed87f3102635ec437439d813205a417f86030c2613fa04cc035013204340589220813302640b4c0d90439026618281eb03f21c8c01486ef03f600d41ce8363065e02640b48ce70e2a1f6a1cec723005218c40894317941e138216dc0e320410b0e541857912b50aae05d80af05b505a60ed836102d21fd46be87d70fb21f8c14f87dc843716ac6064035843600d418b84bf043a1354155421d808a0c1210dc317095e00d4182822b111212a20ebc2a5079e1a920d2c65b1f1500d601a8317043501de2b48004806b0c5c01a86cb05aa00d432a8317071200d403b84d51aa901de18b803506020b0c28682eb0e1a32b446381fb043a0f4c00288891ace354c0ef84c703ae01dc2128be1034a0cbc37984e8866f262c2c189988437180c1804035862e371c01a41c7866e2a1201ac4af062e0e74180831705d2071c2fe8609043607ec0028317006a079c25384b309de082c81e439d895e0c5c18085c30739086e18b82ff05d2071c16182ff046a0ba410d40b9817200a420944c99532117a03dc8e1165e2cf4419807b12cd13062648123023a3ca2076c0ed0f6641342604171937643ac1ef8adb000215040b88f308a833cec1ef8f3c8a3325d425e87f28a2b3f7468c8eb08a0f04e403544ff945608e227ac7891ca9071e11b81c7070113c6439858310c913ae275855b0aba40c2275cffb0ab24012274c86f10da20bc4238d5d10c112a62548380866f245c568833717cd12a6254863121b2119a1dac5a1076a33b2263c29b152a0da2262c5d916e113063d98eb8897f195486644b78772117a256d173131d12a605f9182866b0ea415ac48b0bca150214bc6af0772168448588d7009219943ea858e80b7016c19a82971865081615a8205004218b453284bb1495127e01084ec840b43041024477955e0c0223ac2d115f6030220ac721082a00b222cc02b059a158c2cf889a840b0ad44088205056a131c525441da142052a082c7c5020a206220ac1590ebe1642203c6e30eae224a1fcc47709310f360ef877a86430c847278db9160d0e0e31e879483b317d40ec437b8c9e0e0a1b6c02906d90dce29a837286c711d438741cd839a4612093c1970a0d039600e80e481bb049c06e4357819e2fa2190c8c90fba06e447f431b8ca2270a120c59f04810c665698e5884fb411475383df2085096613f825904f90afe19a805b04b30afc12c431387520e9c41b430d8c2613a446a41f58c7a07d217ac1f906090ae618e8722856b00846cc4269880e302a102c0210c5905ee0ad817b1465080629c893a83d30b2440041dd82b200b20d9c15f035613ec30488948357057c27e4193803a07a4396418582c208120abc30503f21c8a0a9c15708f2055451941518c1205261758626816702c405780b306d2064a086c2e70b5a04340d586bc821b0b9c2d68c73068102b617483028043188c01080ad021a00140a48aed0c0e08020a4c10d029215ec418810d02a200840568b6906c6188c00281fb02a62b847d2899b0799054e05680210c4604345568004829305240a8c021021a161c2bf8a81015a188c00280831a9a21a2086c0ad028a043401080ad030a05440a981dd03662d5c4b08b2b0e9e354c59b41dd84d2188c18981b316ae2d34595852f210220b485e8b3707561b4a0a9c0ad021a188c189802104d2115c0a981b38aee22da0a9cb4d210220b485e8d81166d0436056810d028b166c0a9410d8b0a00842bf80ad030a29dc0a2810d03a607720c2c59f0f5607cc166858d04fe08cc118831d00d505160a28d53028a02b408681fb0b36378c47841458afe02b401081450b3607ec84788bb0742181c50381b3030901ee03d84ac836712ec2638844830b18ac2f0837a828b06140a2857f0b0a00845da8909130e2e2c1d28b8b1a0e0fbc55588cc830b00840a28185015a07ec45d86070c46281c2ab857f20ea29744578a5109fe29ba0c2c57f0b0a2ed44848b8b09fe22f20a2c457028a18642ce810d015a188c1de888f11a60bac50382b4828b1674086857f015a0084311831914ba)) (q (ReplayFast.packedGroup 6 0x7cc4cd830306c21fdc30486030bfa081402d87c7038e095c08e40b581060fe405c8081063a0c7c01a8613040a074c1b087f70f8e0c2410e827102ee02d20e9c0350c2618f4173899b03d607e435e841502b2207a0bbca99030e10c42d340bf83b20c0a041c0831aa602e204ec0bf013a05da074c0e90232240a07ac2ab04d1020e1028081063a0c7c01a80f504fa0f041bc842d010607cc072825881071ed410e83a10106074c10d427d806a03d41b08081063e0c743da808302ad09c628c84bd17762f2c14f8afc83a7074c19b411d85560474821421d8556087207ac2050172020418e831f006a0b9c4cd81f30452087c35e80f5078211446b483d881eb22143da82710f6a07d407a8c1883a7074c60a8d49162509c608e887310421fcc15982ab203509a63f28873104219b43f941d38b06074a12bcf5d1d42048c7e9421d90de2194701811d90ca0ea442540b981020c7c01a80b9023a08b44cd80b0823b020418f80b9006a02c4040831f0c2600d432b811d05ae117a08ec081063e02e401a80b1006a020418e831f01720014173899b03e6081435e88850192082c7f18ebf1f3a04740dac1b50fc902e6040831d01720874110c06b030d087601a8081063e0c7405c822d044e266c10e8de30606182417483d3005a011c24c421d8fee0d842ab84e101063f5c823832112ba08820fac4c109ea391205cc081063e02e40fa82050fee30643db80f5043908862c1848c83eb07d4361802483eb02e4040831f006a0c740fa84b3040a266c0ef82210f6e0e841ce4221864214845fa41f583ea02e6040831f006a0c7411083610fee081460c87c7185a160c05c422181020c7c18e82e7133607cc0ef84e10aae081435e88850f6a20a415584af10c908761d08205043730647018c2a83a7246c7968b2282af055c13e419589ba1bb20bdc45d0089055e0ab8ea107ca40fa0abc3eb07ba3a8a0a9c8270dbe20aa0a4c205133a08146158ad7164e3e9454640b1819208141b080b0821b221425084688107142455c8083032903d62c18c2c817313842ab904681631f1c12b408381ea076a040c0350c26020404180b902a60c6c08682e70b5a0b1405881eb03a608740a44153810602e422b80350106231c18281fb0fee08143e38d5306c20f040e3901e8173222405c40a59cc602947e340b98106231c05c80c9006a08141b084128173222418086210106020430481530172055c310860905d605ae02e83d3054e05ea0a9c50b0f52054a05cc4d50f5d020e04182e701023434012409d817e3592041c1570102027405c80690fee020c102816b0742017460c8de9184905ae01a820506c21adc35580b90fee1f1c60c805d179e0ea46128579208502e60b590c8813b020c01a845f04420dcc04e83a104360b0c05c84c50572160c2bc8c2284372a0c4ad82690af2038a05cc21b182d0276041845f01020afc110803506c20dcc04e8c170436409204ec6b7005609c404e803506c20b6c26280b90752410c80b85790b0612b460d42db806a0b0e1b09024857f1adc22f8373044200d4071895b15722a0c1d482c31bc90ae62a381df0609086e10d8c1284e307cc15f426992b637945414221810601720b5c5fd060105462ba8314810700d41b0808302a200ec0b5859d0baa3612100c4911bea122a0b5c16b019218740648157089214e4605416b806a0d840a8803b0102020c32b8d85019205ac219818682d708040ab4151810605440b587a10bee43220b5c0350106055c102802b041e05443d587c706c2127480841518102055c2058029089a1704064815b054e05440b5861d04d105ae01a865706fa36120a8c16b0856060a041c083141e05420b4cac3161a0d3453a4151810618040a8816902ae08040644169a18e0f02041c16901060c040a882210c0e18241cf8156844343041e04169806a0204110845f1972155c03482b9078205a4076422182ae3734110808109c21adc380896c8443117c2d48539006a020410287c706c2188403483050ade1da411081a510de1fcc4098b0310c90546040815107e2055c00f898082a3184c77c844d02ae054413885f70c4203242ea85d30c9109c600f802b0cc210420a8c5fd04e2054215cc36105b509c677c8157072a1adc18b80c90bfa29320e5cb6703962dca05ccbcd0f9e2f22040c0811342373405c4257800a1a620cac95b157211dc0ca41c7879e10945dd40b9810202e40e38d150e8a071c05c8457006a020405c8271080a0f043fb8035040a1f1c04082f5017209c41b083cf057200ac12b9017040a12720e3c08105ea0bfc0e381fb076a0ae20e3c0b90102345401a8081040a02e43e381c704e208143fb830503be30ac6c68e130b062f3217fc03506c20d9430081fb05fe17f430382e9040a095c3e3847b0192082c24e901888f716f42248c0a86cb02e40408d15006a0d94202c95b040a071a1b2c081017209c41b284050c6e08146158bcf000a1e745d044778f8e12ec55c440586ca020405c82710c6a08143fb83cf060a077c1cec5470f1a19da138c4db04e10d9604084d5017302e41b288f684d314e413443658172135c04042e3840a30920e3cac714f63044171839c81730c140fc81fb03be00d41b287f7040a1f1c05c81c7080a1c8a0e3c1c71832384c5e740b986ca0c140ef81fb0fee081423b81f90172) (q (ReplayFast.packedGroup 6 0x3d2c08b80db20020b0c0c892171c4a0a047c1819f0e5105367fd844501b635646ad814d031639fc3e1846308c240040cb8f050086091404b418b829a3fec7a5805f019605cc33786750dfe199c0c5816d02ea3c143e0837909e63fe46eb83828317111408b80db03163fe40e7846520060c4480285d7066a0ddc7f98729047e0e720e7c1170a36148c0df81912001062e222811701b60e5411e84612002146c35c41738ba23d2a0a6cffb1e96045c7d480e102de062c0b98e7f0066032c0e786b50d6626448958063029a0cb46eb41cf9ff605cc73f80cb1e963ea40c5816f088a045c06d913f037d05ce7d4844501b61f0c230900102e63c14021918a82133d2c0b780e1022e3ffc08487431cfe0d7c7fc414f9e96105c2138acb1e09003e06d8729088a3d2c354814f001e3fcc381829b039d003e0c580db0e520ddc8028ffb031601bc02b8441001d0dde08b829d05523fcc11f8ff686bf0e54023870882133d2c06580dd1ff2421c7fd84e307c60422128c18b1e9603847c182511cfe032c1bb80dd0d523fe40a6832d89c6421a128c4b302723e0c7a580e1022e026c7fc8743116a1a4211fc0cf197d065e28d8fb700da10fc02b8f4b022e036c0c880c702ea1dcc0df82810d6a1ca48a6819f1c4a3e0a0b9cf4b007201b421f80570a36045c070819702e63edc063835f12261dcc359825b050244ac0a6814f09c60cb411f908504a23fba093cf4b01c210fc08b812709c6421c7fc81f1939e07c43a1435381b61bd48008f4b022e11247db8353019e06447d4816f09ce06fc54883d087573ffc1cfc3e7200500de01b81c2873b06847fb439386f23c121c6d00505123fca1c4c3d7018a2a4a1c1c2c312950e064c98ffa86fb0fb4265436584c60472092c3e12005045e7db81251f06045c7a54125822a22141b28e7f022a3d2c0928fff1e96036c1bd804500d6016c0bf90031fca12847fc853f007e3fec161838d07ba252c20383b086f7011c3bb822b0a090d960918f4a869f05d451786e0867f0f9480140db81b6258a19bc33f1fdd0cd60c8818d200212847c1430d9996332432441458e5e0c341bd80c902890c7e17f88a0863b0fbc20d431b9282192218cc24b04f50abe5d28b7f074a2d1a132c139013508f6279844a83c31a0421d8073018e19641c981bd03c208f41578264855702f42308245152903be302860701dd03a624983c680f703a4155807a85a70c8c16982d50de232b484b4315862a089411584eb1fda400c3c5903c862b3a7c2ac8e9c8627139c093430d864a327212cc32904b1080e4ed8cf1155107be10181ef00590c1602b807308724602181c3050ca2354431e82b7131a0c0a182c0251aa10b9e17383dd07d639a2181c1d100b6081a180c5f5068d0bfe2ff8aec82a316ac0a842f588e20edc1df868e85d70d8401d420d8caa0832174c70510ad047e0198c46823720a4090811f02360494723411f8242047c71942e79fb60f9473342db95c62384419889113b10b5e013801b040d0b0e7fd843f20010876327821c84d730ac24e826b18490afe2cd888f077a0dcc01642b9942e1262155c0010bd2098c7a8429f911a03cc3f942978af20cd213ec96903c6276a138cba107562f3a134c4590059096626e86348487090c4d84023849a008a05dc0bb017a171212bc725070d0876164821b86460e22100c7cb1516000a0fdc34f030107e63108c45096107ce53c895283d7380c5ff41d980b6276a0a9c31302a5072e31181cb0b0a22920cac3290329074e02d871e83770c8c1c041b1972a060a0bbc653070505ae1d583a7167d056e32a895682931c544af414585920c2a06bc0d704fd04762e58a28823304c425840f58ca23402076c85107ee20f205fc59f08e902e65bd83f7178d02d63d282968163036c23040ad838e06ea04ec471094902063df8f351cc204647ba407b8bd23d1a02dc081063e01ec102805b0162027411d87ab0939027656b906b151902360d880b50372241203dc6c300b6051403d80251aa6020418f805b00f60094309863d01061b9418e82050e662f3a041c205183101ee04182e700b6020401a80b900f607ec2cd888f011901ee040805b01720c7418f809d0b9a02b40ef8ccf1aa6081403d83c101da071c2598205179e080460c40ad80b6020c1738035015a023204ec081063e00d4102831d16e6081443b8b2716023012046c213013a023446240b9845a266a05ac8210362233a041c6c3006a0b9c02d80830b720c6463980ad04a5020e3618082811b02ec1298ad281070b9c01a80830ad9016e01a8081063e081405a805b03f605242d1808c816b016c0fd899a816300d41028081063e2c9a046cad7164e0dc4546408384320e8c18c405b81020c7418f803500b6001410280c90162082c173899b1ee608b40f986bd10ee3afc44281191f39016e040831d00b601ac0c3808100b608b4117831d00d6266c04180bf1ba1020e01a8081063e0c7402d822f045a089c102899b0f8e0d845b9806b06060bac287815b155e044c6be80f50ac23d7c7c781171fb1016e05c8613010602d404681f313360c0c30486030bfa016c6a983c0811b02e46a980b50106020418f8035040a074c3e3836106120234310830c811b020c05a808107820c7430485fd05d602340b58710816b020c040831d063e00d430983f9016a) (ReplayFast.packedGroup 6 0x240708fa9033e00dc592839a801300cc7c180db00123fbc146828f008500260198f8300a63fcc0098ff90022003c7fe8f4b022e00248028ffb00aa07c47ff85271e0a10648018acb18960c4202acf4b02da05d43538f048013003c7fe801108763d2c00481e7033e146c7d4816f0625014e06d82870512010e7fb8255200900ce0518281001e3ff40098ff9071e3d2c01f8011032201cc08b80df0dc2222c0198e7f00a63c1402a8ff30506010c7f7823104de0c0c8e74055838a08ac7f281c91fde09b41294043801e3ff406d828705060a247fb8fef200a0d4c224851b08cd00ce853867502e5004e7a580331f061b8485386750026174473f401380663e0c7a586e1229a1ad400981170086027c09f851b001e3ff406d80531e0a10bc8c7845f08c20b34224838c808700440198f831e96037c0078ffd0876064403981171ab2356c698830f018e032c7f98f051cfe010c217918f04ca1c6c16684c8806f036c14080c10892401414a828f066e3fda019c033006e39fc80183e51ff500de7fd809b025e3ffc0928033806e3ffc02a803317a639fa019c00f1ffa3d2c08b80330196018c33786ff070101567a581171f06015473f8033019610da02ac0371ffe003c7fe80db008e026c07e8f0506f210bc268814309ae0f0401cc06908bd00de6ad803901b635642178f4b00220644009851d006e39fc8c782ab008e12cc1aa800f200608c400480d31ba6249c2758b6080733c14009818a806f00cc0e18b93036d004e7a5816d02ea0e4a008c00f1ffa004421c8ffa8023004c7ff80550022401404a8ff7031e004c7ff9001001e3ff40398f4b01b6024c73f80330196070c01b86710cea0a1c146867d0cce3fcc3a4803903463c147d4826d02de03748c78ff88127004480280951fee004c7ff9001001e3ff47a580db0142033c0498287051a3fcc3a4822b0346069c7f28fa9027203840b7809b20063fe429f838f0216198c3438696819f015c7fd40a1a002004c06380cf1e0a3fcc00481a70a0d024e8008011200a113c04a8ff7031e003c7fe80731e96036c90b90e30d1619f48a086b100723c1402180a102da05bc0498fa904b6068c060829d020e3fca050c18f001e3ff4039868b0d62045c3b9823f0a36079c7f94039831e3d2c08b81750cb208fc0de825b1fe60dac0054011812a3fdc0c780131ffe003c7fe80731e96045c2d4829500223c1401c80c702ea028401b8ffb00ae0e443358c4f062a1ac411f8ff2806f014401b40a180263ffc02ac1251ff500de87281c2802300447fc900101b635646ad8447231e10bc02a909308c100460098fff1e960e842448011006e126c3c2403780260eaa008c0131ffe0e7c0078ffd00e6004c7ff80951fee063c14a80371cfe3d2c24483a10022031c0678f051fe6010c38d900304563f942a9849b16e900460078ffd00e6063c14a80371cfe0e3c7a58489007e045c8c09217189e1a3437591950d620eb420b84191e0a010c29280d102da096c11f87431fe60044069812d1fdd00de02883e90196439401b4095a00206a406d84470df63fbc0098fff001e3ff47fd839120060f8437a86f1200a374c57584eb1fe6348c2e485b280c31b141ab86d68027004c7fd80611ff20f748014061a002111c29180db08c2004c0078ffd1ff610bc7828061031a0dea030c33f1cfd004e8008ffb001e3ff47a584a1132602547c1400f80c23c147db8f4b02ea11140098ff9007e003c08b814d082e053c73f8dd7071101862138060812b42a437040619f6e053400740599a5e1a8c37c894a802703fc007c1091e0a018402180db001e109c04a400f801e40047ff8ffb1e9601647d480e102123c1408b816d03e2004c7fc4061801e400402c8fa902123c147ff83ef01b635646ad8e7f00c203347f98445084e3fec1f180a102da049c5158b2c81433d2c08b8379040a3fe4244837d139d003e0848f05084e003c00f8e0a801f02847fc81091e0a036c04a816d1f6e3d2c7ff80591f52038408b87430d1a003c0d38250814304240098f0480b3042478280db088a109c02c816d121d01660848f0500b2400421384451ffe3edc207851d1e96045c1c583951ff23fec24483db01410166279805882133ffc7a5807500723edc0638175037e40040848fa909e6421c7fc848903c23e0c39b851b06a107860c3893682133edc0df90011e9605d47ff8251034e003c3468108801f1ad400741bf87de07847a58fff022e031c0c881750a3a06fc1af86b51ff245ec4e78ffa83c339fc06280619ffa3ffc73f80db088a01842308f4b0066045c20b842708463c147fc83e9071205d47db40618a363ffc7a58e7f0066045c03086750cd21d7469c8ff8839f157c031418d825e03f20c5c075030e238a009c18b1972036c0258429072a0f241b7918d031a004c2d1815503de1b9c2a6418d88521a120c5c0db08520dbc67a8201099e01a431c40ff884605347db40fd9f06014e0c68f4b01be014c0ba80c7007201cc08b80db0dc20d3c34d914d214e146c33e910b0d6a2b2c07f80fd082e10642418ff9008e0f0c34a838b2002078432f414f9e96036c213814f1e0a19fc340867d00da031c0ba868d229a199c0e78467047a062c7d4423d818e3d2c0ba81cf022e2d9424187191f0604bc18b418b9e96062c25081978dc23e0a0c5cffb00ae)))) (q (q (ReplayFast.packedGroup 6 0xcbc290885a807300e486080a08073354c01185250072134409d40398a4a0de404680a50fee222410282da804706046a98075004600a401c80ab0ca60b3c0bb87908073008c1b18d5308bd008e2388499218e354c671802300720f12011c07500460b24238849901160dd402380ca8047338c0ac863d00ea354c2388611030e022c070802d0b4607bc1268023069209e203ac4712182221403a807d0c7a03ac3c3407d840a431c86080a106c21f1c6d380eb19c601f2075d0c71aa61b1c034865680fb0d8486390c1014211c424c816d04b60f1407080471e1e069403e4075a18e081486080a108e212641d0888506c6061c03a806b065e108441e408d840a023202ac0a1040a01540468fca81d3194c18340e59b7a08b417240e19016126206bc06b01ae0702046c08d0369008e011802481bb32cc65a864881b7039c47340d3836209da067c885022623040bf40cb84ee480c11940c780b6287205cc04d03a5028e02d89c08143016c195406385ce018a00cc01911f1027e1cb80e881270464270409183ba1f22047c2cf01d502266f683df1bbd01ce3f9893101ee25d2031cfe11fba0f7c73840598ca631d200cc0190839014e31e8cff004901263258062808b026c0228552806f166c01b860f01e900de693803680871fe46798808806f01a40218651006e3202021c03700920814039845700aa016c29d804300a601640448385017102264fe82af0e962e92029c053024204a44d58f4309ce3caa021c049040a016c29d845700e6015402180371c860224720811b00a626ac2738e30811314ec198859b0c1e2a62039c59b08ae1d4c102805b0092010c01b865100e6320429d8e3e80e7166c22b8753040a016c02480370ca201cc640853b1e7d01ce3288457006e012410280730b361d4c04481230252023c5a38c811a962cf2047c3e51ec90226419886f107a21441f58a6880e7010c17285fa80b3245c47e83f711d10156076886e80a721445d284bd168d012626a8651006e14a2021c03708ae166c3078651008601242a68d570bfe181c2fc804706b62a5a024c651006e14a4328859b045608b422a84570c1e2a648a8831a808705ec04d8d56806f166c22b860f0ca2144401b85dd08ba1bd418d40378a22144c3a3402b86ba0e1a00cc053006e192c02d80430ca20094015859d040a006402a81b3086a176c34991cf009208cc1d182a500e60d0202ac0370ca20064021805900a6016c01282bf0ca2052c00f83330c96194c102801d0f920b741f78c0501120d2c1a2823b040a306462d80548113081448f90bf164d006602d801880a700ac6734019806e19440158043004a16740298018805700ac01b83b30776016c3828615112a010c02c802d0c8618ec2ed8693042a02441198231058e21e2015c0370c96016c32886430c761d740d9802b003a28ac349884f0432081410980738c1201cc2808a1a805700dc328804300b20afc32583c7005608140494059804e0612029c0370ca6052c28b840b06660ba201bc0430b3a014c01b863b02ba19242fa86bc806f023c0448053008618ec2ce8d8500c600dc1998059012b07444dc4089811e010c03180530c7616746c280370112184423982b90123075465c408f80a6010c31d859d1b0a018c01b814b0c2a02262ce88eb233e10d2031c63b056d014e0318053058a06cc349405380861674029808900c6115c2ee808f0122360c3498161054e08c411991cf086a011c43c83290266081467480e5012701cc28081488123057c5bc81aa811f116c37a82a909f6057c349408982ba0c043b54073980a0ac428f406380a618ec2ce8d85029613cc02cc3010c91015648b8a191b3a2f1a029c59d00a6015431d84f30c92184c0a540558086167402a89b9049e145c34940558c7605f2029c59d0c7619242f984f70356114c22d87030e9216742ee404380b2167431d80530c9206cc0218055059a17d42ce827b0682022437a85dc80a701640d9864300a6023c031816100e6024c168814101220dcc0f740918c86016402980890366010c04980c10122023c03188b902c218ec04a83ff0b720174382409580b601cc321805900a606cc04982d10282023c03181610c761e842b182d102820d8c32881df0efa08146128c19179e0a5c5b9409380b22f7a039c0590c86014c0d9808904962f7c060406389fa1824579848080b3010c2ce863b09e6102403180590c91018e2fa889506860d1c22d86fa80b30b3402c840b0b3a158c13f8a49011e09340164059808613cc1778895068e015612586928087010c3f084f70be611fc029808f04d1014e0d9859d0c7628ac18c86928087016c0a5403f8c1e24f201bc02b003e081a019c5c708bd004e17f88ec8023040c153819c801f068c077802c80133edc0098ff9001e3ff47a580091e0a1064565867d00863fea004c0330012004c0088191001e3ff47a58ffb006e0c14029914d007e375a029c009002206440078ffd006e06b418240438012003c7fe8011087606440398057006e485a01fc527032d00de01980131ff2003c7fe801108763d2c08b80c701963c1473f85271f06400c06f83dd00b100ce0098ff91e963ffc244849b073e00447ff851d1666231c1028b3c8013027c7a580131ff200fc0078ffd022e002473f8ffb1bae073a004c0331f060044280800f1e96) (q (ReplayFast.packedGroup 6 0x16fa054cda91b5600246c580cd0c1e190c308864701522e441ca8daf023e0372054c0091b1603346d4842300be35fc6d740a3801208da04acc4d1b7602261f5800280ff014c001405f9b5210bc643405380be0224024c04907fa3162024c3dd07ca3152019cc99191e0f94617400b8c86191c6348d3302460c32004c033001217c42f6856e80130124004800b0c1a03241058e0c809313b4005c0090c1e18340024009809208bc0048dbb0c1e072a004c033009208bc16a860d184a0b340048dbb0ab6002c6df40498066183402482d500fe309402980950e3a00242ae8daa80ff01fc01080959a9e08a46dd407f85aa0124019805383be1c7411a40498bae00cc1628003022a01246b68c691c1a0a4c044860f0c220f04211842f0d2637e464c8189087a07fa024c60d17120b8a019c2250446000c6268dbb07ca36aa001c0031a4e0122001c04900061cbc001804907e600cc02988c3146220d46cb80a280a700cc00180490c3a02ec02d89c100a62bfc03f8b5f1bd6447429981df19e20bd4547407f8066014c57f805b138228c401181f280a700cc02d89c11462000c02487d107e620d2019c05b14962d54024860d13b60b7c0198b71001e192c5af805311c642fc17b879b138609f2029c04900662dc40078b5f13b6292c16f805305ee077c05c827c80a701240078b5f0c9618344c48ce3012900ce4ed8a4b05be0bdc00189db00a6238c019807f16be338c13e407f94960b7c00180bb16a1014e52582df009236746c78b3f01e6096441a400396ce014c024800300fe20d40a280490c1a02ec3278d01013a00d44ed8cff18ea02d45aa407f843a0122001c0531496186c0548b6d0a621554572805b13b602f467182df017601243068d8f00fe0bdc23581df110e0dc459f8aa908da121c242809d0e16383c0ae8cdf0b320db430f84d7019213146bc800320a902f65728053015202ec41a80bd0c7a0d843cd8da7061208b40e680d6817b014c525805b13b60b7c5728b6d0176012467f8b55017a192c5b88c3705ee08ec0ef8e791a8502f602480bb19fe2d543068d0118ea027405acd87167d02a64718a4b01522d7c05a8b710092016c4ed8d970eca20d40ca8b3e816b2db402980bb02a102a60ec8b6d0092003c525861b11c614c416f85eb1b3a11ac59f80b5055a117a029c049017a003c5b880a912d20acc05d805b1496276c07688e300a62bd455440bd96be03840ec40a981522b9200bc1c9002d02ee0ec80bb15ca012432080bd16be2a8c5b88645049225a45b68a4b01da238c0718fa5155103b602485511b2e2d5414c883481c702f45af80490c8a19041248025053220d402487d109b22cfa05ec0bd01c327944b440bd8b4a2cc43228049218e1afc41a8b3f02d61aea05dc049064a19146e2804881534354024409584fa080a024cb73004202a200bc673002d0046169821a801f003c02480e0801f004405e80e30b36192c04a80bb06e60ef42ee888f034e371400786fc81c7192c2cd899681c3004401b908a812b192c01b859b08c202c445540118b3600443258dc50dfa17fc55140118c96166c00880d90d7e0112031c52114110046031835900c6108c00840638b36192c4cb80e08023192c2cd85dd0f46265c00883250652152c303852b0c0a0c7c2a9809503be00dc02d862f096616a430784cf096203bc22d80f50ed609540318157106a03b40718c951412137c56140e395be03f44a9406383b6038c55c816912a2018c0dc8b1d01fb1654543824281eb22148cf834704aa03d407181710a1103d60ab8d7d11c503be2cd864b132e00dc45640ed95fe03ae64a8bb281c3166c32585dd00220c9434480e08023192c11b8011047103862cd864b0bba112401b87a112861712025c0e10096168c44a847d06ce0b340fb824b04fe111c05f837881c3181c576404b8582004c2d1847d059a2bb40fb86050bf214d413c827f0496012c258814713c1032e0f28193041d02e6325859f059a474c374403f85fe00fa036c61101721252030c06d00c1031e0369254816f01b4187401780da005a052c32f026a21da04ecb49016e027405240b7816e2fbc04ec09d1bb102de429861f1be62c146938bd50372148404ec09d040a02965388bee813b214c05b84c3174e354c5ea408b811609841318d74811734ec12f8d3e80fb04c444240758f9a031c1fa8bcb00ea03dc26a887680eb00d450e8d8f151101c6578881480df01a416c406d80da01bc03686190ee101be010862900db01bc03a807d0f02319c3de82f300da01c4045873119fd01d6038875080df016c3b3406d813a01f43bf80710e9a01bc036817918ce06bc3dc873d1bba01d204ec0710e9a01f43bf87ad18ce1ee464f8d530f4d01d63d38c7700e901c63e9807d1a4e01c2046c0f7176501c604680250eea01bc03883390f021dd41a68770811b338c636879e8117059c39a407da1aa1f4a03ac05b0ec5015630884e10aae36ca01cc63d05d500a60118d53197212cc26880a1011a00a40868ce701360cbc290885c8053008c6a98cb909a202840468f3700723bdc03a8fcb005201f47e380a10bbe026c089832f00a901f677b84190bbe0594558820511d100a604680a1003600a454587231f8e10641028291107901d60118cb909ca354c268808d014212cc0868ce7013a1f2c38a8047040a) (ReplayFast.packedGroup 6 0x1742ea85d30eba005403b803900aa25e205ec06f0ada11242dc85d50ba6476463a408f81ae14bc2a28a69011d02ae06e81290155028e3c680d680df431c051806f096e050a037c05b218e031c17183a100de02bc041852d004602f4064406fa18e050c06f83a1077201bc07e8d1d019102f60f185448147349c1718143009e00dc1dc81150742035c3ae8a69017a04d4051414385c6034c0414003897a000a0a0c3e7000504fe25a80028277138c208409d89f2027209cc4fd013904d6285809c8267057404e411988f20272076c63b013902be0078068815302bc05440e380b6045a065c05b018d011606c8044815b0b8416f80ec815703746c780e2811f045c0f1811880d703bc66e80fc80a7380c06b402b8b3e014c01f82cf0ca61cec22b8e9308aa117415180c10056032a029c6530b3e01ac02a805280d700d435680130aae1384329859f024a33140294013815a02ac167859f00260904035808f21b60c2c22b80ca811f00ec32e844506c6203a017c47109a22e8a009cc9d005e08ec00980830e7616a44a480d6805f27fc055809d015a0b3c329859f07aa09ec116873b011e109c38382a102ce1a7a00cc06f0046035c0418133005e0d8c00c413386f21eda017c63d0b3e10d402b802e80eb081403a40a5840a0292098c20510ed01ce1028072825f0814135412d840a09c2095c2050f0504a6102829e824f08143504125840a14ea091c205041504861028588823f08145bd411d840a295208cc20512d5045e10289e6822b08145ce410f840a246a086c2051379042e1028974821308144cc4107840a260a081c20512b103fe1028c2c81fb08145d040f5840a2b5a079c205180903be1028bce81db081451640e9840a2ada071c205128903861028a8881bf081448f40dd840a24c206dc205010e293c60c40d7840a30aa069c579000503361028a8c819308144ce40c7840a287a062c155013902f6239809c815b015407440a389ee0272042c3a500050156164863f0ff60e1a01fc03f0046253c0f482c90f7607ec192865519c608141e08221015a0fec051805501a60214231822107820c940568c1910ee000c28880750b06145205dc6c119e102de44b8002813f42ac04e4093909e08cc04f809280ab01540c3400180021e3a05ac00101b502a600082aa8147000412340958002269a049c00103a50246000828a80ff00041ff407780020e62035c00113d9019e00089c280c300041bf405f8002423202bc00114550156000827480a70004324405180020dd40e9404f8afa000a024c4c3000500c60f183ca80430e9c001400b8b06000a004c3a9000500163a085350a6e0efc048400180620124000800b0c1e17c42f6860d0012008400240098012190c32380a88043089c2b540098002002432186470bba0084000800b0c1e190c30686110c8e184c027812f00d61d54002830d030e15ca027c0010016183c2f885ed0c1a013a010c0010016183c2f885ed0c1a0084018804f9c0200142b582271b6500c6000803080430084000800b0012190c32385dd01b2148c84b4021804202d4255402180920004004800b022a04cc0108e051b3633ac6ff8d2d01be0a2422180b68093000400486470c86177430785f10bda183403b8dba8043002c0998cc28003002c01080010266123a000c2050042002c004860d0c22184c116806b044214ec11388790c8e002413f860f0c8618341868ca5195e32ec000853f04c6262a019c0f7025500866dd80210c1a0154001800b0c1e190c30886471b560f841ee8db31b5204bc1e080dd1a36336c20b805f0dc230ec56540218c1e191c00580d90892008423184170a3617c42f686430c1a36ec00280331b52017c04d81150ade0a9c060818901ba013c68d40339b76000c1ee8daa8043183c306861108ae000c6dd83c11b5200840e34031801219e2005c00b000600c41f18067197900c65c2800b8062000c02480310c22183c32383c118b2015c0048c4900a2002c2e386430bba108c22d8c5d0dea10e46288061187900c601880030c1e18441e080528063000c029841700a20024307860d0c22184c0188de71b2a148c21784e1191e045408e825b04c608446a340318016115c30686110c8e000c1f28e0109c2045402884a100160024321845b084610bc05185dd1b4200cc6778df90dea00c421c8dcf050e066406340518bda17cc25386110c1e01fc02885f30bda183400580930781022e0a9886680ff01fc045409388ae024a028cd1b1b6e100c045800b0c1e1844001805108ae0f0404a8da880a3000c0c880091b160334028860f0c861834308864700aa043c06e8dab07be36a41e08423082e017c3498daf15960a046b5867a812b0fac6dd408b88061834308808b170a3184270800b0c1e184422b8003078201260248c68811731340988b8518c1002e005800300920254004800b0c1e08cc00186110c8e0f04217827f00420e8c05d80090116320c63c825d18fd002e6348095001502ee307860d0c2226544cc89751ade262a005c0030012183c3088da11a9e014c1e0842f0016105c1b28c98816b183430884e10a46100a054c0670619028e00480cd018a320a04ac095043e17b42f8856f0c1a028c61280c917122e5a051c095043e17b42f8856f093d025604a8c4d014636ec6d580a90aaa15646df8449054e))) (q (ReplayFast.packedGroup 6 0xbcc00e85330036137c0988015027e147c280801f03fa07b4010854b07421d8407680c512660bc404a4021864619142d0803d030d007e191911d141a1684713818712de09ca00ec0050b8e048c097401b809603d200cc019000a007c0414019802a004404181e3000a042c00c8106800b005407f802b0042006c02580cb000a042c0748cf103be078c2008082800b032c00280ff002a03dc02e401b80b6005400e8023000b016c06380ff002a00ac002801a80470c8c09240218022005200ec0ff193a005200cc13f002700240094015802a03bc00380cb01be27e407a4015802a00ec0024015813203d413380ca800f001c002400d8d9a016c006401380160ad2003c05b000e000407740078076031c06f80f9005d001606580cd0002001c01280d7003a00142d08645002604c43e880ee8027000426a80ef01fa14a42808d410269001e00380cb00020bcc006c02d01dd001e01780ca8003431c00380c7197213448638015004200042da80a11111000601090c71972134426680010046004c52d80a106c202647e24001800e0054010859d218e00340418001006a037408685971606035a000d0c719721344006802702861884041847101420d8404c8da700a23fac29f8001203d001e0108015218e32e42688131099a003401381430c42020c238801900460074165800701420d8404c8da700a23fac0f181072186040a003c59d00b202cc07681c105aa335c4f88041057a1bd4003869e803300848638cb909a200340418471003201142f3802b00c1006686382f30042005465c84d1001a020c23885e700320182010d0c7001a00842388083004e002c02d8052804332e401390c7001a020c00580e100b6287426881310046013200ad0c71972134409884cd001a020c013800b0052016c08a802100ae008c00a405780ae020a014d0c7001a009c014805e80c3016c055405f80be016c064808301ae1e340f180c680bf020c010853f023a016c679811680af04ac051405380be042200ad0c7001a020c013800b0052049c00a810e808b431c050809906c2354c52d8fc4804f431c00680830f6e0e84029401580923852006cd5321fa117c23884990b36431c65c84d10262003400a804503e9003602b90c7197213442cd806921fa354c23884a30226009c07380651176016c2ff82d90db202ac4a1801504a624940068061014101962a4800101c9015e87e8d530bbd01366cb810e800b027c00280ef08da007406b80cd00b6031c67982df03be37240264005803a015c0ef803b0a9a181c002405780b6015c063405f8bce287202ec6ad0261007e005819a803b007401d80870105007601d805d02660074304809d0272382c00f805e803b04cc3e4801d00bf33dc0c1405d80be038c02e803b010601e402f81e309660bf41e584891972047a02fc0d7010600ec03c805d07ee316c02f82610042107a02fc52f0a8605043c6405d8076032202bccf30199012e012803b99c603f401d80830096015c08c8023027204b418e405799c6035c07e83f70076020c07e841b004604b2025c133027a338c06b802300d500ee1d7809f0096035c671803a80ab113409d404da23a0b8a023c4b919c100f6866809680770b8c091859301f900de04286ba803702b417c401185da006c008802f9b1e033200dc2ed01950046176801100b6006c016c0c701f2037a00dcd5301dd00460c3803f002203541fa801b030200b402f843109a6056c0688463152a01d40988449019e07e4171804f03e900b68ba8041007500460c08655034600442888256802319540088181007e061c020888505da04c401680d10a46046a016c2ed0caa0044098805b007e354c039820d01b6020c06381e301ee33c4074401b830200fc0c387f1000e006c0168057223200ea016c187007e115c0688ae908aa11740c087bb03422a7c0604015a18e00066a98001096e020c00580fe8003016c00083bf0106011c02683bb003600541bc806f0742354c2ef802f0162213c11c802d006e00a4047863d081a1d7401e4029802600a201ec471008e04e424b90c1067a01f44f88054806f08e42388d53003a181c24b90c100ca1f24259807d02620e8c7a6807b0a02147c083402d8776354c00d85df005e11c41df80830eba00b2017c62108e2111c0178a32805b006c2ef8163009a0de402d83a10162213c341808f0271000602d806f005a188401e80370bfe14cc0004037805a00f4037862108e2016c1048037078a00041e981d7156900de0378209005a00f42e385550a7a00dc1db8dcb075e04842ef894308c202c44998d510d3a0da406180d90db62ad405a80a5043e04dc0528131014202041b582bb14da0a141438ff0807b01bc3108471007a0edc299868e807b18f4238806f15160f1403f805d0baa174c19d402d80de0ee421683b3002a0de402d803d0432085c34990c1005a0444098809b00aa194c01582d513720b5c03d80c880ab0284052403d80de18841dc80830846035c297805505f6175401e80390d9d00f60378621002a0ee404180d70a5e015417d85d708e200ac01e832309a206ec118915100d900f621183b906f2026c01e809319710156041805b2182015401582d505ae21e202ac3a101420f342a2401592de01bc310806f017a085c10c80af00b6008c8c78015078a00b42818692802b) (q (ReplayFast.packedGroup 5 0xfc0358490804f000401f800b005e006c01687d1004d00962e3800c804300640068001005600fc004800b0062011402b84b3004a000401f802f00421d2c3b08af1120e027c5614031800200ac01f80090062000400f803f005e017c35d803c806300c400b8001016e00fa018c001005600fc004801b000200fc01786bb006100ae015801b007500ae0068001001600ac01f804b003a00d200fc0490019007625980528017000400d800b109a000401f804d0032013c075400b8072000400f800b0032007200fc00f0036219a005c00f003e006464a800a808f00045324035964200be000802f0036201400c8a090372173c29040258ec2005a007c00f0019005e0768060801b006c006401380020052006c019001a21d4000800d00b6004c01a802504b61cfc42688050a7a204436483af05be0e844358871165230dc6e480fb01e211bc00b8cf2804b201440880010fea213405d8765102a00943f34035801a00d2009c01900020034426886710ba04fc00940318062008a006c05b0002011c0318019001a000402380f7007e06e4026804f0a41018e00c8a0900e612e40314073800227da031c05b00c628240dc802e809f0004259801d009e0142023c05b008e01cc00c80011412007464a4073808e00ba037c1af0065011e0008d8f003229940238a7480db02247a2406b8002002401f401390ea0004009884c80d3002435d403981a600246f2400581720012007c00f00090046008803880cf0044082406580220c82030c8a10009017e35f800480bb040400240598f42001202bc5b10009014e319800480a342ec002404f8c9a0012026c61f0009012e30e80048093192c002404580222c22020c011119500fe0088afe807b004440b403b8022206a01ac011104500be00889c6805b004440e402b80222c3a014c0111631009e0088a34804700443f440218022255200fc0111629007600180491765002e002800b0c96003c5fb801d01a62fec30e805b0eda21740008bb30012007a00ec001000a0074005800f17ee016c504864b14ea29e40338984803f2ecc006800309210076008800500b605a41b09023065221740068f5e8017016c000801f18062ecc005801d0742329c67185a1130a37ac5fd804f0022300c58683270b562ffa00ec0051766282435d801c80172ecc6018bf70012002c0f5401f9412241c0008015000a03e46708003003b29c442e401b94e2001200ccd27000900560028a7100b627dc2b98d8f14c9004686a8004801b0234504400781121242002c0010196001400380f4800b00340088ce3002200142e38015007e117a008c015002203bc07980190096) (ReplayFast.packedGroup 4 0x2d800f005e002c000800d00ae12cc001801b1642219a001c00b001a015c2598001000600bc0048005002e006c02e8ce30b6e16e402a801101521bdc05f81df216e010a002c00b001a015c259800300f2000401780090036124407b80710fe90006001802f001a001c00c804705be33cc49781df0002338c002400b802a002c0094015803600bc0058c0d00d221aa001c01b000500060008976802700045e2400780022ef2001c001000600bc003801500122e02003c00300261f9c00486bb005d000e0008007005e005400d800311ca00dc3ee4003801a000400d87ff000e0054017800b003a000c42f8ac100ad000e0008015005e000c3a5401d80020074017808b000606bc036806e800f006c0008023003e0064006800b005e005401087ff0fba019401980071e89008e000801f002a00bc07c800b001a3384010c4b3027e015c22b8bf0803f0034000801f002a002400d80010016005401780a71651007e009800900ae12cc3b080ed00b100760008025005600fc005802f0042007c014804101f2013400e802c803f00bc00f80010036019c0258051096600b2010c01f004e012c02884b3003e00840158091005e006c6718031005e01c40114031800200fc07b802d8002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38063 : (runProg 6 (evenMask 217) (s38063,get4 s38063 0) p38063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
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
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h69 h74 h80 h84 h91 h94 h99 h100 h104 h107 h110 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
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
  have good : Claims4 f s38063 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4794,(R Z7594 u28 28),(R u1 Z4 1)⟩,⟨Z908,Z5397,Z908,Z908⟩,⟨Z1894,Z5850,Z1894,Z1894⟩,⟨(R u121 Z2959 121),(R Z6694 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z270,Z4926,Z270,Z270⟩,⟨Z1129,(R Z5500 u91 91),Z1129,Z1129⟩,⟨(R u121 Z2128 121),Z6056,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3376,Z6809,Z3376,Z3376⟩⟩,⟨⟨Z493,Z5037,Z493,Z493⟩,⟨(R (R Z1337 u74 74) u94 94),Z5626,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2401,Z6260,Z2401,Z2401⟩,⟨Z3668,(R (R Z6944 u80 80) u116 116),Z3668,Z3668⟩⟩,⟨⟨(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),(R Z5294 u117 117),(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5732,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2677,Z6472,Z2677,Z2677⟩,⟨(R (R Z4467 u63 63) u127 127),Z7204,(R (R Z4467 u63 63) u127 127),(R (R Z4467 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4836,(R Z7737 u28 28),(R u65 Z25 65)⟩,⟨(R u84 Z999 84),(R Z5418 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z5866,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6721 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4950,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),(R Z5527 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2222 107),(R Z6108 u74 74),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3428,Z6848,Z3428,Z3428⟩⟩,⟨⟨Z555,(R Z5193 u91 91),Z555,Z555⟩,⟨Z1436,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1436,Z1436⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z6318 u80 80),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3868,(R Z7042 u74 74),Z3868,Z3868⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5315 u91 91) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,(R (R Z5752 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u126 Z2815 126),(R Z6526 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4562,(R Z7298 u80 80),Z4562,Z4562⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4861,Z7772,(R u1 Z45 1)⟩,⟨Z1027,(R (R Z5448 u91 91) u100 100),Z1027,Z1027⟩,⟨(R u7 Z1996 7),Z5976,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3197 126),(R Z6744 u74 74),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4978 u63 63) u127 127),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1212,(R Z5568 u117 117),Z1212,Z1212⟩,⟨Z2259,(R Z6148 u74 74),Z2259,Z2259⟩,⟨Z3498,(R Z6884 u74 74),Z3498,Z3498⟩⟩,⟨⟨Z605,(R (R Z5218 u91 91) u117 117),Z605,Z605⟩,⟨(R Z1495 u94 94),(R Z5681 u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6360,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4046 u63 63) u127 127),(R (R Z7078 u74 74) u80 80),(R (R Z4046 u63 63) u127 127),(R (R Z4046 u63 63) u127 127)⟩⟩,⟨⟨Z782,(R Z5340 u100 100),Z782,Z782⟩,⟨(R Z1759 u100 100),Z5780,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6568 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z4686,(R (R Z7437 u80 80) u99 99),Z4686,Z4686⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4890 u117 117),(R Z7838 u116 116),(R Z162 u20 20)⟩,⟨Z1082,(R Z5470 u91 91),Z1082,Z1082⟩,⟨(R u104 (R Z2078 u100 100) 104),Z6014,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨Z3321,(R Z6782 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z392 1),(R Z5000 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R Z5595 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2294 u100 100),Z6202,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3609,Z6903,Z3609,Z3609⟩⟩,⟨⟨Z644,(R Z5253 u100 100),Z644,Z644⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5698 u100 100) u117 117),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2631,Z6420,Z2631,Z2631⟩,⟨Z4306,(R (R Z7145 u74 74) u99 99),Z4306,Z4306⟩⟩,⟨⟨Z869,Z5367,Z869,Z869⟩,⟨Z1826,Z5829,Z1826,Z1826⟩,⟨(R u57 Z2940 57),(R Z6624 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4747 u117 117),(R (R (R Z7472 u80 80) u99 99) u116 116),(R Z4747 u117 117),(R Z4747 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4802 u91 91),(R Z7610 u116 116),(R u1 Z11 1)⟩,⟨Z928,(R (R Z5402 u63 63) u127 127),Z928,Z928⟩,⟨Z1899,Z5854,Z1899,Z1899⟩,⟨(R u121 Z2963 121),(R Z6704 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z289,(R Z4933 u117 117),Z289,Z289⟩,⟨(R u7 Z1139 7),(R Z5506 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2151,(R Z6064 u28 28),Z2151,Z2151⟩,⟨Z3385,(R Z6816 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R Z518 u43 43),Z5042,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1353,Z5633,Z1353,Z1353⟩,⟨(R (R Z2427 u43 43) u63 63),Z6272,(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3729,(R Z6980 u116 116),Z3729,Z3729⟩⟩,⟨⟨Z705,(R Z5299 u117 117),Z705,Z705⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z5737 u63 63) u127 127),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R Z2688 u20 20),Z6492,(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨(R Z4482 u100 100),Z7227,(R Z4482 u100 100),(R Z4482 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4842 u100 100),(R Z7744 u28 28),(R u65 Z32 65)⟩,⟨(R u84 Z1007 84),(R Z5426 u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1957,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1957,Z1957⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z6727,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4956 u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5531 u63 63) u100 100) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 (R Z2237 u99 99) 107),(R Z6118 u74 74),(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨Z3445,(R Z6856 u99 99),Z3445,Z3445⟩⟩,⟨⟨Z564,Z5200,Z564,Z564⟩,⟨(R u84 Z1440 84),(R Z5657 u100 100),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z6326 u80 80),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3955,(R (R Z7051 u74 74) u116 116),Z3955,Z3955⟩⟩,⟨⟨(R u71 Z751 71),(R Z5322 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1726,Z5768,Z1726,Z1726⟩,⟨Z2825,(R Z6538 u28 28),Z2825,Z2825⟩,⟨(R (R Z4586 u63 63) u127 127),(R Z7322 u28 28),(R (R Z4586 u63 63) u127 127),(R (R Z4586 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4865,(R Z7796 u116 116),(R u65 Z67 65)⟩,⟨Z1049,(R (R Z5452 u91 91) u100 100),Z1049,Z1049⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5986,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z6751,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4985,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1219 84),(R (R Z5576 u63 63) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2264 u43 43),(R (R Z6162 u74 74) u116 116),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3505,(R Z6888 u74 74),Z3505,Z3505⟩⟩,⟨⟨Z618,Z5222,Z618,Z618⟩,⟨Z1499,(R (R (R Z5686 u63 63) u100 100) u127 127),Z1499,Z1499⟩,⟨Z2596,(R Z6376 u99 99),Z2596,Z2596⟩,⟨Z4102,(R Z7084 u74 74),Z4102,Z4102⟩⟩,⟨⟨(R u1 Z817 1),(R Z5352 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1763,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1763,Z1763⟩,⟨Z2885,Z6580,Z2885,Z2885⟩,⟨Z4702,(R (R (R Z7446 u28 28) u80 80) u99 99),Z4702,Z4702⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4895,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5486 u91 91),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u104 (R Z2082 u100 100) 104),(R Z6022 u116 116),(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨Z3325,(R (R Z6786 u80 80) u99 99),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z428 65),Z5010,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),Z5602,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2313,Z6212,Z2313,Z2313⟩,⟨Z3633,(R Z6910 u99 99),Z3633,Z3633⟩⟩,⟨⟨(R Z650 u69 69),(R (R (R Z5257 u63 63) u100 100) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5702 u100 100) u117 117),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2660 u99 99) u116 116),Z6436,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨(R Z4313 u91 91),(R (R Z7155 u74 74) u99 99),(R Z4313 u91 91),(R Z4313 u91 91)⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z5372 u63 63) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1833,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1833,Z1833⟩,⟨(R u57 Z2947 57),(R Z6640 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4771,(R Z7520 u116 116),Z4771,Z4771⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4812 u63 63) u91 91) u127 127),(R Z7643 u28 28),(R u1 Z15 1)⟩,⟨(R Z942 u20 20),(R (R Z5407 u63 63) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z5858 u117 117),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6713 u74 74),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z293,(R Z4937 u91 91),Z293,Z293⟩,⟨(R u7 Z1146 7),Z5510,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6076 u99 99),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3412,Z6831,Z3412,Z3412⟩⟩,⟨⟨(R u107 Z532 107),(R Z5047 u117 117),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1360,(R Z5639 u117 117),Z1360,Z1360⟩,⟨(R u107 Z2432 107),Z6292,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3795,(R (R Z6999 u28 28) u116 116),Z3795,Z3795⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5306 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),(R (R Z5742 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2735,Z6502,Z2735,Z2735⟩,⟨(R Z4502 u100 100),(R Z7265 u99 99),(R Z4502 u100 100),(R Z4502 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4846 u100 100),(R (R Z7753 u28 28) u99 99),(R u1 Z36 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5431 u91 91) u100 100),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 Z1966 104),Z5956,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3116,(R Z6732 u74 74),Z3116,Z3116⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4962 u91 91) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1196,Z5544,Z1196,Z1196⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z6128 u74 74),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3469,(R Z6861 u116 116),Z3469,Z3469⟩⟩,⟨⟨Z582,Z5206,Z582,Z582⟩,⟨Z1459,(R (R (R Z5662 u63 63) u100 100) u127 127),Z1459,Z1459⟩,⟨(R u57 Z2518 57),(R Z6340 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4018,(R Z7060 u74 74),Z4018,Z4018⟩⟩,⟨⟨Z771,Z5327,Z771,Z771⟩,⟨Z1736,Z5772,Z1736,Z1736⟩,⟨Z2831,(R Z6548 u28 28),Z2831,Z2831⟩,⟨Z4650,(R Z7379 u99 99),Z4650,Z4650⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4881,(R Z7802 u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1070 u69 69),(R Z5459 u91 91),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u104 Z2058 104),Z5994,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u126 Z3304 126),(R Z6757 u99 99),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4990 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1224,(R Z5582 u117 117),Z1224,Z1224⟩,⟨(R u107 Z2272 107),(R Z6176 u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3521,(R Z6892 u74 74),Z3521,Z3521⟩⟩,⟨⟨Z625,(R (R Z5234 u63 63) u127 127),Z625,Z625⟩,⟨Z1564,(R Z5690 u100 100),Z1564,Z1564⟩,⟨Z2611,(R Z6396 u116 116),Z2611,Z2611⟩,⟨(R (R Z4119 u63 63) u127 127),(R Z7107 u74 74),(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨(R u65 Z843 65),(R Z5357 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1787 u43 43),Z5817,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z6596 u116 116),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,⟨(R (R Z4730 u63 63) u127 127),(R (R (R Z7451 u28 28) u80 80) u116 116),(R (R Z4730 u63 63) u127 127),(R (R Z4730 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4900 u63 63) u117 117) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R (R Z5490 u91 91) u117 117),Z1114,Z1114⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6032 u74 74),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3352,(R (R Z6791 u80 80) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z450,(R Z5017 u117 117),Z450,Z450⟩,⟨(R Z1282 u91 91),(R (R Z5607 u63 63) u127 127),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2334,(R Z6228 u116 116),Z2334,Z2334⟩,⟨Z3644,Z6924,Z3644,Z3644⟩⟩,⟨⟨Z654,Z5272,Z654,Z654⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R Z5706 u63 63) u100 100) u127 127),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2664 u99 99) u116 116),Z6446,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨(R (R (R Z4367 u63 63) u91 91) u127 127),(R (R Z7170 u74 74) u116 116),(R (R (R Z4367 u63 63) u91 91) u127 127),(R (R (R Z4367 u63 63) u91 91) u127 127)⟩⟩,⟨⟨Z899,(R Z5378 u117 117),Z899,Z899⟩,⟨Z1873,Z5838,Z1873,Z1873⟩,⟨(R u121 Z2951 121),(R Z6650 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4780 u117 117),Z7569,(R Z4780 u117 117),(R Z4780 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4828,Z7659,(R u65 Z19 65)⟩,⟨(R u84 Z950 84),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1931,(R (R Z5862 u63 63) u127 127),Z1931,Z1931⟩,⟨(R u57 Z3022 57),Z6717,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z298 u69 69),Z4945,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u71 Z1161 71),(R (R Z5520 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6094 u116 116),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3422,(R Z6839 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z548,(R (R (R Z5053 u63 63) u117 117) u127 127),Z548,Z548⟩,⟨Z1432,Z5644,Z1432,Z1432⟩,⟨(R Z2451 u127 127),(R Z6308 u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3823,(R (R Z7020 u99 99) u116 116),Z3823,Z3823⟩⟩,⟨⟨(R u7 Z722 7),Z5310,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),(R Z5748 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6512,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4530,(R Z7288 u116 116),Z4530,Z4530⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4852,(R (R Z7764 u28 28) u116 116),(R u1 Z40 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5443 u91 91) u100 100),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1990 7),Z5964,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3123 u116 116),(R (R Z6738 u28 28) u74 74),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),Z4971,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1206,(R (R Z5550 u63 63) u127 127),Z1206,Z1206⟩,⟨Z2255,(R Z6136 u74 74),Z2255,Z2255⟩,⟨Z3488,(R (R Z6867 u99 99) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R (R Z595 u74 74) u80 80),(R Z5212 u91 91),(R (R Z595 u74 74) u80 80),(R (R Z595 u74 74) u80 80)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z5668 u100 100) u117 117),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2547 121),Z6352,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4038,(R (R Z7073 u74 74) u80 80),Z4038,Z4038⟩⟩,⟨⟨Z777,Z5334,Z777,Z777⟩,⟨Z1755,Z5776,Z1755,Z1755⟩,⟨Z2858,(R Z6560 u28 28),Z2858,Z2858⟩,⟨Z4667,(R (R Z7416 u80 80) u99 99),Z4667,Z4667⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4886,(R Z7817 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5465 u91 91),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u104 Z2071 104),(R Z6002 u99 99),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3317,(R Z6772 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4996 u100 100),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1228,(R Z5588 u100 100),Z1228,Z1228⟩,⟨Z2280,Z6192,Z2280,Z2280⟩,⟨Z3546,(R Z6897 u74 74),Z3546,Z3546⟩⟩,⟨⟨Z631,Z5245,Z631,Z631⟩,⟨(R Z1579 u63 63),(R (R Z5694 u100 100) u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2619,(R Z6410 u28 28),Z2619,Z2619⟩,⟨Z4271,(R (R Z7128 u28 28) u74 74),Z4271,Z4271⟩⟩,⟨⟨(R u65 Z854 65),(R Z5361 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1791 u43 43),(R Z5824 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u104 Z2920 104),Z6614,(R u104 Z2920 104),(R u104 Z2920 104)⟩,⟨(R Z4739 u100 100),(R (R Z7459 u80 80) u116 116),(R Z4739 u100 100),(R Z4739 u100 100)⟩⟩⟩,⟨⟨⟨Z265,Z4921,Z265,Z265⟩,⟨(R Z1124 u94 94),(R (R Z5495 u91 91) u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6046,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3359,Z6800,Z3359,Z3359⟩⟩,⟨⟨Z459,Z5031,Z459,Z459⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5612,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2344 u110 110),Z6244,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3651,(R Z6937 u80 80),Z3651,Z3651⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5288 u117 117),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1637,(R Z5713 u117 117),Z1637,Z1637⟩,⟨Z2669,(R Z6456 u28 28),Z2669,Z2669⟩,⟨(R Z4454 u117 117),(R (R Z7195 u80 80) u99 99),(R Z4454 u117 117),(R Z4454 u117 117)⟩⟩,⟨⟨(R u84 Z904 84),Z5391,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1883,(R Z5843 u117 117),Z1883,Z1883⟩,⟨(R u121 Z2955 121),(R Z6666 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4788,(R Z7589 u28 28),Z4788,Z4788⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4797,(R (R Z7595 u28 28) u116 116),(R u1 Z5 1)⟩,⟨Z909,Z5398,Z909,Z909⟩,⟨Z1895,(R (R Z5851 u63 63) u127 127),Z1895,Z1895⟩,⟨(R u121 Z2960 121),(R Z6696 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z271,Z4927,Z271,Z271⟩,⟨(R u7 Z1132 7),(R (R (R Z5502 u63 63) u91 91) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2136,Z6058,Z2136,Z2136⟩,⟨Z3378,Z6810,Z3378,Z3378⟩⟩,⟨⟨Z514,(R Z5038 u117 117),Z514,Z514⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z5628 u117 117),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2403,Z6264,Z2403,Z2403⟩,⟨Z3670,(R Z6957 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5296,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R Z1654 u94 94),Z5733,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2678,Z6480,Z2678,Z2678⟩,⟨(R Z4470 u100 100),(R Z7217 u28 28),(R Z4470 u100 100),(R Z4470 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4837 u63 63) u127 127),(R (R Z7739 u28 28) u116 116),(R u65 Z26 65)⟩,⟨(R u84 Z1001 84),(R (R Z5419 u91 91) u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 Z1951 104),(R (R Z5867 u63 63) u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3071,Z6723,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4951 u63 63) u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1171 71),(R (R Z5528 u100 100) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2225 107),(R (R Z6112 u74 74) u80 80),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3430,(R Z6849 u99 99),Z3430,Z3430⟩⟩,⟨⟨Z557,(R Z5196 u100 100),Z557,Z557⟩,⟨(R u84 Z1437 84),Z5650,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u104 Z2485 104),(R Z6320 u80 80),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3895,(R (R Z7043 u28 28) u74 74),Z3895,Z3895⟩⟩,⟨⟨(R u71 Z746 71),(R Z5316 u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1713,(R Z5764 u117 117),Z1713,Z1713⟩,⟨(R u126 Z2816 126),(R Z6528 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4566,(R Z7299 u80 80),Z4566,Z4566⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4862,(R Z7774 u116 116),(R u65 Z62 65)⟩,⟨Z1032,(R (R Z5449 u91 91) u100 100),Z1032,Z1032⟩,⟨(R u7 Z1997 7),Z5978,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3200 126),(R Z6745 u74 74),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z334,(R Z4979 u100 100),Z334,Z334⟩,⟨(R u84 Z1213 84),(R (R Z5571 u63 63) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2260,(R Z6154 u74 74),Z2260,Z2260⟩,⟨Z3500,(R Z6885 u74 74),Z3500,Z3500⟩⟩,⟨⟨Z606,(R Z5219 u91 91),Z606,Z606⟩,⟨(R Z1496 u94 94),(R Z5682 u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6364 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4069,(R (R Z7079 u74 74) u80 80),Z4069,Z4069⟩⟩,⟨⟨Z783,(R Z5348 u117 117),Z783,Z783⟩,⟨(R Z1760 u100 100),Z5781,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2876 u127 127),Z6570,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R (R Z4689 u63 63) u127 127),(R (R Z7442 u80 80) u116 116),(R (R Z4689 u63 63) u127 127),(R (R Z4689 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨Z163,Z4891,(R Z7849 u116 116),Z163⟩,⟨Z1088,(R Z5471 u91 91),Z1088,Z1088⟩,⟨(R u104 (R Z2079 u100 100) 104),Z6016,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨Z3322,(R (R Z6783 u28 28) u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5001 u63 63) u100 100) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),(R Z5596 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,Z6204,Z2295,Z2295⟩,⟨Z3610,Z6905,Z3610,Z3610⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z5254 u100 100) u117 117),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5699 u100 100),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2632,(R Z6422 u99 99),Z2632,Z2632⟩,⟨Z4307,(R (R Z7150 u74 74) u116 116),Z4307,Z4307⟩⟩,⟨⟨Z882,Z5368,Z882,Z882⟩,⟨Z1827,(R (R Z5831 u63 63) u127 127),Z1827,Z1827⟩,⟨(R u57 Z2941 57),Z6628,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4748,(R (R Z7488 u80 80) u116 116),Z4748,Z4748⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4803 u91 91),(R (R Z7616 u99 99) u116 116),(R u1 Z12 1)⟩,⟨(R Z938 u20 20),Z5403,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1902,Z5855,Z1902,Z1902⟩,⟨(R u121 Z2964 121),Z6708,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z290,Z4934,Z290,Z290⟩,⟨(R u7 Z1141 7),(R (R (R Z5507 u63 63) u91 91) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6068,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3386,Z6818,Z3386,Z3386⟩⟩,⟨⟨(R Z519 u43 43),(R Z5043 u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1355,Z5636,Z1355,Z1355⟩,⟨(R u107 Z2428 107),Z6280,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3752,(R Z6985 u99 99),Z3752,Z3752⟩⟩,⟨⟨(R u7 Z707 7),Z5301,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1659,Z5738,Z1659,Z1659⟩,⟨(R Z2689 u20 20),(R Z6494 u28 28),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨(R Z4486 u100 100),(R Z7248 u28 28),(R Z4486 u100 100),(R Z4486 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4843 u100 100),(R (R Z7746 u28 28) u116 116),(R u65 Z33 65)⟩,⟨(R u84 Z1008 84),(R (R Z5427 u91 91) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1960,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1960,Z1960⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z6728,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4959 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1177,Z5534,Z1177,Z1177⟩,⟨(R u107 Z2238 107),(R Z6120 u74 74),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3446,Z6857,Z3446,Z3446⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z5202,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R Z1443 u91 91),(R Z5658 u100 100),(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨Z2507,(R Z6328 u80 80),Z2507,Z2507⟩,⟨Z3974,(R (R Z7053 u74 74) u80 80),Z3974,Z3974⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5323 u91 91) u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1729,Z5769,Z1729,Z1729⟩,⟨Z2826,(R (R Z6542 u28 28) u99 99),Z2826,Z2826⟩,⟨Z4642,(R Z7351 u116 116),Z4642,Z4642⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4866,(R Z7797 u99 99),(R u65 Z68 65)⟩,⟨Z1051,(R (R (R (R Z5453 u63 63) u91 91) u100 100) u127 127),Z1051,Z1051⟩,⟨(R u71 Z2018 71),Z5988,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3301 126),Z6753,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4986,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1220 84),(R Z5577 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2266 u43 43),(R (R Z6164 u74 74) u116 116),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3506,(R Z6889 u74 74),Z3506,Z3506⟩⟩,⟨⟨Z620,(R Z5223 u100 100),Z620,Z620⟩,⟨Z1553,(R Z5687 u100 100),Z1553,Z1553⟩,⟨(R Z2607 u116 116),Z6380,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨(R Z4106 u117 117),(R (R Z7097 u28 28) u74 74),(R Z4106 u117 117),(R Z4106 u117 117)⟩⟩,⟨⟨(R u1 Z823 1),(R Z5353 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1764 u100 100),Z5786,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z6588,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,⟨(R (R Z4706 u63 63) u127 127),(R (R Z7447 u28 28) u80 80),(R (R Z4706 u63 63) u127 127),(R (R Z4706 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4897 u63 63) u127 127),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1103,(R (R (R Z5487 u63 63) u91 91) u127 127),Z1103,Z1103⟩,⟨Z2083,(R Z6024 u116 116),Z2083,Z2083⟩,⟨Z3326,(R Z6787 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5011 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),(R Z5604 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6218,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3635,(R Z6915 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R Z651 u69 69),Z5266,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1606,(R (R Z5703 u100 100) u117 117),Z1606,Z1606⟩,⟨(R Z2661 u116 116),Z6440,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨(R (R Z4322 u91 91) u100 100),(R (R (R Z7156 u74 74) u99 99) u116 116),(R (R Z4322 u91 91) u100 100),(R (R Z4322 u91 91) u100 100)⟩⟩,⟨⟨(R u84 Z892 84),Z5375,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1834,Z5835,Z1834,Z1834⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z6644 u99 99),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨(R Z4772 u100 100),(R Z7522 u28 28),(R Z4772 u100 100),(R Z4772 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4824,(R Z7648 u28 28),(R u1 Z16 1)⟩,⟨Z943,Z5409,Z943,Z943⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R (R Z5859 u63 63) u117 117) u127 127),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6714,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4940 u100 100),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1148 7),Z5513,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2164,Z6078,Z2164,Z2164⟩,⟨Z3413,(R Z6832 u99 99),Z3413,Z3413⟩⟩,⟨⟨(R Z540 u91 91),Z5048,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5641,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u107 Z2434 107),(R Z6296 u80 80),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3799,(R Z7009 u99 99),Z3799,Z3799⟩⟩,⟨⟨(R u7 Z716 7),(R Z5307 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1674 1),(R Z5743 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6504,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨(R Z4506 u100 100),(R Z7270 u116 116),(R Z4506 u100 100),(R Z4506 u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4847 u100 100),(R Z7755 u28 28),(R u1 Z37 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5437 u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1969,(R Z5958 u74 74),Z1969,Z1969⟩,⟨(R Z3118 u116 116),(R (R Z6733 u74 74) u80 80),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4965 u63 63) u91 91) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1197,Z5546,Z1197,Z1197⟩,⟨Z2242,(R (R Z6130 u28 28) u74 74),Z2242,Z2242⟩,⟨Z3470,Z6862,Z3470,Z3470⟩⟩,⟨⟨Z592,(R (R Z5207 u63 63) u127 127),Z592,Z592⟩,⟨Z1461,(R Z5665 u100 100),Z1461,Z1461⟩,⟨(R u121 Z2535 121),(R (R Z6342 u80 80) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4022,(R (R Z7061 u74 74) u99 99),Z4022,Z4022⟩⟩,⟨⟨Z772,(R Z5328 u100 100),Z772,Z772⟩,⟨Z1743,(R (R Z5773 u63 63) u127 127),Z1743,Z1743⟩,⟨Z2848,(R Z6554 u28 28),Z2848,Z2848⟩,⟨Z4654,(R (R Z7404 u80 80) u99 99),Z4654,Z4654⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4882 u63 63) u127 127),(R Z7813 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z5460 u91 91) u117 117),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u104 Z2059 104),Z5996,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u126 Z3305 126),Z6760,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4992 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1225 84),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u107 Z2274 107),Z6180,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3522,(R Z6893 u74 74),Z3522,Z3522⟩⟩,⟨⟨Z626,(R Z5235 u100 100),Z626,Z626⟩,⟨Z1574,(R Z5691 u100 100),Z1574,Z1574⟩,⟨(R Z2612 u116 116),Z6400,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨(R Z4239 u117 117),(R (R Z7116 u74 74) u116 116),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5358 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1788,(R Z5819 u117 117),Z1788,Z1788⟩,⟨(R u104 Z2907 104),Z6600,(R u104 Z2907 104),(R u104 Z2907 104)⟩,⟨(R (R Z4731 u63 63) u127 127),(R Z7453 u80 80),(R (R Z4731 u63 63) u127 127),(R (R Z4731 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4901,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1118,(R Z5492 u91 91),Z1118,Z1118⟩,⟨(R u121 Z2115 121),Z6036,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3353,Z6794,Z3353,Z3353⟩⟩,⟨⟨Z452,Z5019,Z452,Z452⟩,⟨Z1288,Z5609,Z1288,Z1288⟩,⟨Z2336,Z6232,Z2336,Z2336⟩,⟨Z3645,(R Z6925 u99 99),Z3645,Z3645⟩⟩,⟨⟨Z657,(R Z5273 u117 117),Z657,Z657⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R Z5707 u63 63) u100 100) u127 127),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2665 u99 99),Z6448,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z4369,(R (R Z7172 u74 74) u116 116),Z4369,Z4369⟩⟩,⟨⟨(R u84 Z901 84),Z5379,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1874,(R Z5839 u117 117),Z1874,Z1874⟩,⟨(R u121 Z2952 121),(R Z6652 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4782,(R Z7578 u28 28),Z4782,Z4782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4832,(R Z7710 u116 116),(R u65 Z21 65)⟩,⟨(R Z969 u91 91),Z5415,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z5863 u117 117),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3033 57),Z6718,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4946,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1163 71),(R Z5522 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z6096 u116 116),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3424,(R Z6840 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z550,Z5054,Z550,Z550⟩,⟨Z1433,(R (R Z5646 u63 63) u127 127),Z1433,Z1433⟩,⟨Z2454,(R (R Z6310 u28 28) u80 80),Z2454,Z2454⟩,⟨Z3824,(R Z7021 u99 99),Z3824,Z3824⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5311 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2809 126),Z6518,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4539 u117 117),(R Z7290 u116 116),(R Z4539 u117 117),(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4854,(R Z7765 u28 28),(R u1 Z41 1)⟩,⟨Z1023,(R (R Z5444 u91 91) u100 100),Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z5968,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6740 u74 74),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4972,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1207 u20 20),(R Z5562 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2256,(R Z6138 u74 74),Z2256,Z2256⟩,⟨Z3489,(R Z6872 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R (R Z598 u74 74) u80 80),(R Z5214 u91 91),(R (R Z598 u74 74) u80 80),(R (R Z598 u74 74) u80 80)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5669 u100 100),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2548 121),Z6354,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4042,(R (R Z7074 u74 74) u80 80),Z4042,Z4042⟩⟩,⟨⟨Z778,(R Z5336 u117 117),Z778,Z778⟩,⟨Z1756,Z5777,Z1756,Z1756⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z6562 u28 28) u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨(R (R Z4670 u63 63) u127 127),(R (R Z7421 u80 80) u116 116),(R (R Z4670 u63 63) u127 127),(R (R Z4670 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4887,(R (R Z7821 u99 99) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R Z5466 u91 91),Z1076,Z1076⟩,⟨(R u104 Z2072 104),(R Z6004 u99 99),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3318,Z6773,Z3318,Z3318⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4997 u100 100),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1232,(R Z5591 u100 100),Z1232,Z1232⟩,⟨Z2281,(R Z6194 u28 28),Z2281,Z2281⟩,⟨Z3547,(R Z6898 u74 74),Z3547,Z3547⟩⟩,⟨⟨Z632,(R (R Z5246 u63 63) u127 127),Z632,Z632⟩,⟨Z1581,(R Z5695 u100 100),Z1581,Z1581⟩,⟨Z2620,(R Z6412 u28 28),Z2620,Z2620⟩,⟨Z4286,(R (R Z7133 u28 28) u74 74),Z4286,Z4286⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5362 u63 63) u100 100) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,Z5826,Z1820,Z1820⟩,⟨(R u104 Z2924 104),Z6616,(R u104 Z2924 104),(R u104 Z2924 104)⟩,⟨Z4741,(R (R Z7461 u80 80) u99 99),Z4741,Z4741⟩⟩⟩,⟨⟨⟨Z267,(R Z4922 u91 91),Z267,Z267⟩,⟨(R Z1126 u94 94),(R Z5497 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6048,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3372,(R Z6804 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z460,(R Z5032 u117 117),Z460,Z460⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5613 u117 117),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2345 u110 110),Z6248,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3661,(R Z6938 u80 80),Z3661,Z3661⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5290,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1639,Z5715,Z1639,Z1639⟩,⟨Z2671,Z6460,Z2671,Z2671⟩,⟨Z4457,(R Z7198 u80 80),Z4457,Z4457⟩⟩,⟨⟨(R u84 Z905 84),(R Z5393 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1885,(R (R Z5846 u63 63) u127 127),Z1885,Z1885⟩,⟨(R u121 Z2956 121),(R Z6668 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4789,(R (R Z7590 u28 28) u99 99),Z4789,Z4789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4798 u63 63) u127 127),(R Z7596 u28 28),(R u1 Z6 1)⟩,⟨Z910,(R Z5399 u117 117),Z910,Z910⟩,⟨Z1897,(R (R Z5852 u63 63) u127 127),Z1897,Z1897⟩,⟨(R u121 Z2961 121),Z6698,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z287,Z4930,Z287,Z287⟩,⟨(R u7 Z1135 7),(R (R Z5504 u91 91) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2140,Z6060,Z2140,Z2140⟩,⟨Z3382,(R Z6811 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R Z515 u43 43),Z5040,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1340 u74 74) u94 94),(R (R Z5631 u63 63) u127 127),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2405,(R Z6266 u99 99),Z2405,Z2405⟩,⟨Z3725,(R Z6961 u28 28),Z3725,Z3725⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R (R Z5297 u63 63) u127 127),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5734 u117 117),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2680,Z6484,Z2680,Z2680⟩,⟨(R Z4473 u100 100),(R Z7220 u99 99),(R Z4473 u100 100),(R Z4473 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4838 u100 100),(R Z7740 u28 28),(R u65 Z27 65)⟩,⟨(R u84 Z1002 84),(R Z5421 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 Z1953 104),(R (R Z5868 u63 63) u127 127),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z3079,(R Z6724 u99 99),Z3079,Z3079⟩⟩,⟨⟨(R u7 Z314 7),(R Z4952 u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1172 71),(R Z5529 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2234 107),(R Z6114 u74 74),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3441,Z6852,Z3441,Z3441⟩⟩,⟨⟨Z559,Z5197,Z559,Z559⟩,⟨(R u84 Z1438 84),(R (R Z5651 u63 63) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u104 Z2488 104),(R (R Z6322 u80 80) u99 99),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3931,(R (R Z7046 u74 74) u99 99),Z3931,Z3931⟩⟩,⟨⟨(R u71 Z748 71),(R Z5317 u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1723,Z5766,Z1723,Z1723⟩,⟨(R u126 Z2818 126),Z6532,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4582,(R (R Z7300 u80 80) u99 99),Z4582,Z4582⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4863,(R (R Z7780 u99 99) u116 116),(R u65 Z64 65)⟩,⟨Z1044,(R (R (R Z5450 u91 91) u100 100) u117 117),Z1044,Z1044⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5980,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 Z3201 126),(R (R Z6746 u74 74) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4981,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1215 84),(R Z5573 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2261,(R Z6156 u74 74),Z2261,Z2261⟩,⟨Z3501,(R (R Z6886 u74 74) u80 80),Z3501,Z3501⟩⟩,⟨⟨Z609,(R Z5220 u91 91),Z609,Z609⟩,⟨(R Z1497 u94 94),(R Z5684 u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6368,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4094,(R (R (R Z7080 u74 74) u80 80) u116 116),Z4094,Z4094⟩⟩,⟨⟨Z811,Z5350,Z811,Z811⟩,⟨(R Z1761 u100 100),(R (R Z5782 u63 63) u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6572,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R (R Z4690 u63 63) u127 127),(R (R Z7444 u28 28) u80 80),(R (R Z4690 u63 63) u127 127),(R (R Z4690 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4892,(R Z7851 u116 116),(R Z164 u20 20)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z5472 u63 63) u91 91) u127 127),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2080 104),Z6018,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3323,(R Z6784 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z424 65),Z5006,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1254 57),(R (R (R Z5597 u63 63) u100 100) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2308,(R Z6206 u99 99),Z2308,Z2308⟩,⟨Z3611,Z6906,Z3611,Z3611⟩⟩,⟨⟨(R Z647 u69 69),(R Z5255 u100 100),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R Z1603 u127 127),(R Z5700 u100 100),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2652,(R Z6424 u99 99),Z2652,Z2652⟩,⟨(R (R Z4310 u63 63) u127 127),(R (R Z7152 u74 74) u99 99),(R (R Z4310 u63 63) u127 127),(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨(R Z885 u20 20),(R Z5369 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1828,(R Z5832 u117 117),Z1828,Z1828⟩,⟨(R u57 Z2945 57),(R Z6632 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4749,(R Z7491 u28 28),Z4749,Z4749⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4808 u91 91),(R Z7628 u116 116),(R u1 Z13 1)⟩,⟨(R Z940 u20 20),(R Z5404 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1919 u69 69),(R (R Z5856 u63 63) u127 127),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6710 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z291,Z4935,Z291,Z291⟩,⟨(R u7 Z1143 7),(R (R (R Z5508 u63 63) u91 91) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6072,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3388,(R Z6822 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u107 Z523 107),Z5045,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1358,(R (R Z5637 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2429,Z6284,Z2429,Z2429⟩,⟨Z3754,(R Z6990 u116 116),Z3754,Z3754⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5302 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),(R Z5739 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2731,(R Z6496 u28 28),Z2731,Z2731⟩,⟨(R Z4490 u100 100),(R Z7253 u28 28),(R Z4490 u100 100),(R Z4490 u100 100)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4844 u100 100),(R (R Z7750 u28 28) u99 99),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z1010 84),(R Z5429 u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z1962 104),(R (R Z5872 u63 63) u127 127),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z6729 u116 116),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4960 u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,(R Z5538 u117 117),Z1182,Z1182⟩,⟨(R u107 (R Z2239 u99 99) 107),(R Z6124 u74 74),(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨Z3447,Z6859,Z3447,Z3447⟩⟩,⟨⟨Z580,Z5203,Z580,Z580⟩,⟨Z1447,(R (R Z5659 u100 100) u117 117),Z1447,Z1447⟩,⟨(R u57 Z2509 57),(R Z6334 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R Z4002 u100 100),(R (R Z7058 u28 28) u74 74),(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩,⟨⟨Z769,(R Z5324 u91 91),Z769,Z769⟩,⟨Z1734,(R Z5770 u117 117),Z1734,Z1734⟩,⟨Z2828,(R (R Z6544 u28 28) u99 99),Z2828,Z2828⟩,⟨Z4643,(R Z7358 u28 28),Z4643,Z4643⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4867 u63 63) u127 127),(R Z7799 u99 99),(R u65 Z71 65)⟩,⟨Z1054,(R Z5454 u91 91),Z1054,Z1054⟩,⟨(R u71 Z2019 71),(R Z5990 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3302 126),(R Z6754 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4987 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1221 84),Z5578,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2269 107),(R Z6168 u74 74),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3517,(R Z6890 u74 74),Z3517,Z3517⟩⟩,⟨⟨Z621,Z5227,Z621,Z621⟩,⟨Z1554,(R Z5688 u100 100),Z1554,Z1554⟩,⟨(R Z2608 u116 116),Z6392,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z4115,(R (R Z7100 u74 74) u99 99),Z4115,Z4115⟩⟩,⟨⟨(R u1 Z827 1),(R Z5355 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1768,(R (R Z5787 u63 63) u127 127),Z1768,Z1768⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6592,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨(R (R Z4707 u63 63) u127 127),(R (R Z7449 u28 28) u80 80),(R (R Z4707 u63 63) u127 127),(R (R Z4707 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4898 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R Z5488 u91 91),Z1105,Z1105⟩,⟨(R u57 Z2089 57),Z6028,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3328,(R Z6789 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z431 65),Z5015,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),Z5605,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6224,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3641,(R Z6922 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z652,(R (R Z5267 u63 63) u127 127),Z652,Z652⟩,⟨Z1614,(R (R (R (R Z5704 u63 63) u100 100) u117 117) u127 127),Z1614,Z1614⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z6442 u116 116),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨(R Z4338 u91 91),(R (R Z7161 u74 74) u116 116),(R Z4338 u91 91),(R Z4338 u91 91)⟩⟩,⟨⟨(R u84 Z894 84),Z5376,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1838,(R (R Z5836 u63 63) u127 127),Z1838,Z1838⟩,⟨(R u121 Z2949 121),(R (R Z6646 u99 99) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4777,(R (R Z7529 u28 28) u116 116),Z4777,Z4777⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4825 u63 63) u127 127),(R (R Z7650 u28 28) u116 116),(R u1 Z17 1)⟩,⟨(R u84 Z944 84),(R (R Z5411 u63 63) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5860,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z3018,Z6715,Z3018,Z3018⟩⟩,⟨⟨(R Z295 u69 69),Z4941,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u7 Z1149 7),Z5515,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2183 u110 110),Z6080,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3415,Z6833,Z3415,Z3415⟩⟩,⟨⟨Z546,(R (R Z5050 u63 63) u127 127),Z546,Z546⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R Z5642 u63 63) u127 127),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u107 Z2438 107),(R Z6300 u80 80),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3820,(R Z7014 u116 116),Z3820,Z3820⟩⟩,⟨⟨(R u7 Z719 7),(R Z5308 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),Z5744,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6506 u99 99),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨(R (R (R Z4510 u63 63) u100 100) u127 127),(R Z7275 u99 99),(R (R (R Z4510 u63 63) u100 100) u127 127),(R (R (R Z4510 u63 63) u100 100) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4848 u63 63) u100 100) u127 127),(R (R Z7757 u28 28) u116 116),(R u1 Z38 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5438 u91 91),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1975 u110 110),(R Z5960 u74 74),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z3119 u116 116),(R Z6735 u74 74),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4966,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1203 u20 20),(R Z5547 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2253,(R (R Z6132 u28 28) u74 74),Z2253,Z2253⟩,⟨Z3471,(R Z6863 u99 99),Z3471,Z3471⟩⟩,⟨⟨(R (R Z593 u74 74) u80 80),(R (R Z5210 u91 91) u100 100),(R (R Z593 u74 74) u80 80),(R (R Z593 u74 74) u80 80)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5666 u100 100),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2541 121),(R (R Z6344 u80 80) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4026,(R (R Z7071 u74 74) u80 80),Z4026,Z4026⟩⟩,⟨⟨Z774,Z5330,Z774,Z774⟩,⟨Z1744,Z5774,Z1744,Z1744⟩,⟨(R Z2850 u63 63),(R Z6556 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨(R Z4658 u117 117),(R (R Z7409 u80 80) u116 116),(R Z4658 u117 117),(R Z4658 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4883,Z7814,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5462 u91 91),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u104 Z2064 104),Z5998,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u126 Z3306 126),(R Z6762 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4994 u100 100),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u84 Z1226 84),(R (R Z5585 u63 63) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u107 Z2275 107),Z6184,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3524,(R (R Z6894 u74 74) u99 99),Z3524,Z3524⟩⟩,⟨⟨Z628,Z5240,Z628,Z628⟩,⟨(R Z1577 u63 63),(R (R (R Z5692 u63 63) u100 100) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2613,Z6404,Z2613,Z2613⟩,⟨Z4246,(R (R Z7121 u74 74) u99 99),Z4246,Z4246⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5359 u100 100) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1789 u43 43),(R (R Z5822 u63 63) u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u104 Z2912 104),(R Z6602 u99 99),(R u104 Z2912 104),(R u104 Z2912 104)⟩,⟨Z4735,(R (R Z7454 u80 80) u99 99),Z4735,Z4735⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4902 u63 63) u127 127),Z247,Z247⟩,⟨Z1121,(R (R (R Z5493 u63 63) u91 91) u127 127),Z1121,Z1121⟩,⟨(R u121 Z2117 121),Z6040,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3355,Z6795,Z3355,Z3355⟩⟩,⟨⟨Z453,(R (R Z5020 u63 63) u127 127),Z453,Z453⟩,⟨Z1296,Z5610,Z1296,Z1296⟩,⟨Z2339,(R Z6236 u80 80),Z2339,Z2339⟩,⟨Z3647,(R Z6935 u80 80),Z3647,Z3647⟩⟩,⟨⟨Z663,Z5275,Z663,Z663⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5711,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2667,Z6450,Z2667,Z2667⟩,⟨(R (R Z4419 u63 63) u127 127),(R Z7191 u80 80),(R (R Z4419 u63 63) u127 127),(R (R Z4419 u63 63) u127 127)⟩⟩,⟨⟨(R u84 Z902 84),Z5380,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1876,Z5841,Z1876,Z1876⟩,⟨(R u121 Z2953 121),Z6660,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4783 u63 63) u127 127),Z7587,(R (R Z4783 u63 63) u127 127),(R (R Z4783 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4833,(R (R Z7716 u99 99) u116 116),(R u65 Z22 65)⟩,⟨(R u84 Z997 84),(R (R Z5416 u63 63) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z5864 u117 117),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3046 121),Z6719,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4947,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R Z5524 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2216 107),Z6100,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3425,(R (R Z6846 u28 28) u116 116),Z3425,Z3425⟩⟩,⟨⟨Z551,(R (R Z5055 u63 63) u127 127),Z551,Z551⟩,⟨(R u84 Z1434 84),(R Z5647 u117 117),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2461,(R (R Z6312 u28 28) u80 80),Z2461,Z2461⟩,⟨Z3854,(R (R Z7038 u74 74) u80 80),Z3854,Z3854⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5312 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),Z5750,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2812 126),Z6520,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R (R Z4550 u63 63) u127 127),(R Z7292 u116 116),(R (R Z4550 u63 63) u127 127),(R (R Z4550 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4857,(R (R Z7768 u28 28) u116 116),(R u1 Z43 1)⟩,⟨Z1024,(R (R Z5446 u91 91) u100 100),Z1024,Z1024⟩,⟨(R u7 Z1993 7),(R Z5970 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6741 u74 74) u99 99),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4973,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1208 u20 20),(R (R Z5565 u63 63) u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2257,(R (R Z6142 u74 74) u99 99),Z2257,Z2257⟩,⟨Z3491,(R Z6879 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z599,(R Z5216 u91 91),Z599,Z599⟩,⟨Z1485,(R Z5670 u100 100),Z1485,Z1485⟩,⟨Z2560,Z6356,Z2560,Z2560⟩,⟨Z4043,(R (R (R Z7075 u74 74) u80 80) u99 99),Z4043,Z4043⟩⟩,⟨⟨Z779,Z5338,Z779,Z779⟩,⟨Z1757,(R (R Z5778 u63 63) u127 127),Z1757,Z1757⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z6564 u28 28) u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R (R Z4671 u63 63) u127 127),(R (R Z7427 u80 80) u99 99),(R (R Z4671 u63 63) u127 127),(R (R Z4671 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4888 u63 63) u127 127),(R (R Z7828 u99 99) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R Z5468 u91 91),Z1077,Z1077⟩,⟨(R u104 Z2076 104),Z6006,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3319,(R Z6780 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z387,(R (R Z4998 u100 100) u117 117),Z387,Z387⟩,⟨Z1235,(R Z5593 u100 100),Z1235,Z1235⟩,⟨Z2284,(R Z6196 u28 28),Z2284,Z2284⟩,⟨Z3548,(R (R Z6899 u74 74) u116 116),Z3548,Z3548⟩⟩,⟨⟨Z635,(R Z5248 u100 100),Z635,Z635⟩,⟨Z1582,(R Z5696 u100 100),Z1582,Z1582⟩,⟨Z2623,Z6416,Z2623,Z2623⟩,⟨Z4291,(R Z7137 u74 74),Z4291,Z4291⟩⟩,⟨⟨Z859,Z5363,Z859,Z859⟩,⟨Z1821,(R (R Z5827 u63 63) u127 127),Z1821,Z1821⟩,⟨(R Z2926 u116 116),Z6620,(R Z2926 u116 116),(R Z2926 u116 116)⟩,⟨Z4745,(R (R Z7466 u80 80) u116 116),Z4745,Z4745⟩⟩⟩,⟨⟨⟨Z268,Z4923,Z268,Z268⟩,⟨(R Z1127 u94 94),(R (R (R Z5498 u63 63) u91 91) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6052,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3373,Z6807,Z3373,Z3373⟩⟩,⟨⟨Z461,Z5034,Z461,Z461⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5615,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2346 u110 110),Z6252,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3663,(R (R Z6939 u80 80) u99 99),Z3663,Z3663⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5291 u63 63) u127 127),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1641,(R (R Z5716 u63 63) u127 127),Z1641,Z1641⟩,⟨Z2672,Z6464,Z2672,Z2672⟩,⟨Z4462,(R (R Z7200 u80 80) u116 116),Z4462,Z4462⟩⟩,⟨⟨(R u84 Z906 84),Z5395,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1888,(R Z5848 u117 117),Z1888,Z1888⟩,⟨(R u121 Z2957 121),Z6672,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4792,(R Z7591 u28 28),Z4792,Z4792⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4801 u91 91) u100 100),(R Z7605 u99 99),(R u1 Z7 1)⟩,⟨Z915,Z5401,Z915,Z915⟩,⟨Z1898,(R Z5853 u117 117),Z1898,Z1898⟩,⟨(R u121 Z2962 121),Z6700,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z288,Z4931,Z288,Z288⟩,⟨(R u7 Z1137 7),(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2145,(R Z6062 u28 28),Z2145,Z2145⟩,⟨Z3384,Z6812,Z3384,Z3384⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z5041 u63 63) u127 127),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1352,Z5632,Z1352,Z1352⟩,⟨(R Z2423 u43 43),(R Z6268 u99 99),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3727,(R Z6964 u99 99),Z3727,Z3727⟩⟩,⟨⟨(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),Z5298,(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5736,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2683,(R Z6488 u116 116),Z2683,Z2683⟩,⟨(R Z4474 u100 100),(R Z7225 u116 116),(R Z4474 u100 100),(R Z4474 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4839 u100 100),(R (R Z7741 u28 28) u99 99),(R u65 Z31 65)⟩,⟨(R u84 Z1004 84),(R Z5423 u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z1954 104),(R Z5869 u117 117),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z6725,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4954 u91 91) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),(R Z5530 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 (R Z2236 u99 99) 107),(R Z6116 u74 74),(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨Z3443,(R Z6854 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z561,Z5198,Z561,Z561⟩,⟨Z1439,(R (R Z5652 u63 63) u127 127),Z1439,Z1439⟩,⟨(R u104 Z2497 104),(R (R Z6324 u80 80) u99 99),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3935,(R Z7049 u74 74),Z3935,Z3935⟩⟩,⟨⟨(R u71 Z749 71),(R Z5319 u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1724,(R (R Z5767 u63 63) u127 127),Z1724,Z1724⟩,⟨(R Z2821 u117 117),(R Z6536 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4583,(R (R Z7305 u80 80) u116 116),Z4583,Z4583⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4864 u117 117),(R Z7792 u116 116),(R u65 Z65 65)⟩,⟨Z1046,(R (R Z5451 u91 91) u100 100),Z1046,Z1046⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5984,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 Z3204 126),(R Z6749 u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4983,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1217,Z5575,Z1217,Z1217⟩,⟨Z2262,(R Z6158 u74 74),Z2262,Z2262⟩,⟨Z3503,(R Z6887 u74 74),Z3503,Z3503⟩⟩,⟨⟨Z615,(R (R (R Z5221 u63 63) u91 91) u127 127),Z615,Z615⟩,⟨(R Z1498 u94 94),(R Z5685 u100 100),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6374 u99 99),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z4098,(R Z7083 u74 74),Z4098,Z4098⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5351 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u100 100),(R Z5784 u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2878,(R Z6576 u99 99),Z2878,Z2878⟩,⟨(R (R Z4691 u63 63) u127 127),(R (R Z7445 u28 28) u80 80),(R (R Z4691 u63 63) u127 127),(R (R Z4691 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4893 u63 63) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5483 u91 91),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6020,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z3324,(R Z6785 u80 80),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z427 65),(R Z5008 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),Z5600,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2310,(R Z6208 u99 99),Z2310,Z2310⟩,⟨Z3613,(R Z6907 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R Z649 u69 69),(R Z5256 u100 100),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R (R Z5701 u63 63) u100 100) u127 127),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2657,Z6428,Z2657,Z2657⟩,⟨(R (R Z4311 u63 63) u127 127),(R (R Z7154 u74 74) u99 99),(R (R Z4311 u63 63) u127 127),(R (R Z4311 u63 63) u127 127)⟩⟩,⟨⟨(R Z887 u20 20),Z5371,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1832,(R Z5833 u117 117),Z1832,Z1832⟩,⟨(R u57 Z2946 57),(R Z6638 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4750 u63 63) u127 127),(R Z7510 u116 116),(R (R Z4750 u63 63) u127 127),(R (R Z4750 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4809 u91 91) u117 117),(R Z7641 u116 116),(R u1 Z14 1)⟩,⟨(R Z941 u20 20),Z5406,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5857 u117 117),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6712 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z292,(R (R Z4936 u63 63) u127 127),Z292,Z292⟩,⟨(R u7 Z1145 7),(R Z5509 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6074 u99 99),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3390,Z6823,Z3390,Z3390⟩⟩,⟨⟨(R u107 Z526 107),(R (R Z5046 u63 63) u127 127),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1359,Z5638,Z1359,Z1359⟩,⟨Z2431,(R Z6288 u116 116),Z2431,Z2431⟩,⟨Z3756,(R Z6992 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z713 7),Z5304,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),Z5741,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2732,Z6500,Z2732,Z2732⟩,⟨(R Z4491 u100 100),(R Z7263 u116 116),(R Z4491 u100 100),(R Z4491 u100 100)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4845 u100 100) u117 117),(R (R (R Z7752 u28 28) u99 99) u116 116),Z35⟩,⟨(R u84 Z1013 84),(R (R (R Z5430 u63 63) u91 91) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 Z1963 104),Z5954,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3107,(R Z6731 u74 74),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z320 71),(R Z4961 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1184,(R (R Z5541 u63 63) u127 127),Z1184,Z1184⟩,⟨(R u107 (R Z2240 u99 99) 107),(R Z6126 u74 74),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨Z3449,Z6860,Z3449,Z3449⟩⟩,⟨⟨Z581,(R Z5204 u117 117),Z581,Z581⟩,⟨Z1458,(R Z5661 u100 100),Z1458,Z1458⟩,⟨(R u57 Z2512 57),(R Z6336 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z4010,(R Z7059 u74 74),Z4010,Z4010⟩⟩,⟨⟨Z770,(R (R (R Z5326 u63 63) u91 91) u127 127),Z770,Z770⟩,⟨Z1735,Z5771,Z1735,Z1735⟩,⟨Z2829,(R Z6546 u28 28),Z2829,Z2829⟩,⟨(R (R Z4646 u63 63) u127 127),(R Z7370 u99 99),(R (R Z4646 u63 63) u127 127),(R (R Z4646 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨Z88,Z4878,(R (R Z7801 u99 99) u116 116),Z88⟩,⟨Z1060,(R Z5458 u91 91),Z1060,Z1060⟩,⟨(R u71 Z2023 71),(R Z5992 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3303 126),Z6756,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4989,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1223,(R (R Z5580 u63 63) u127 127),Z1223,Z1223⟩,⟨(R u107 Z2271 107),Z6172,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3519,(R (R Z6891 u28 28) u74 74),Z3519,Z3519⟩⟩,⟨⟨Z623,(R Z5231 u117 117),Z623,Z623⟩,⟨Z1555,(R (R Z5689 u100 100) u117 117),Z1555,Z1555⟩,⟨(R Z2610 u116 116),(R Z6394 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨(R (R Z4118 u63 63) u127 127),(R (R Z7105 u74 74) u116 116),(R (R Z4118 u63 63) u127 127),(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5356 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1771,(R (R Z5788 u63 63) u127 127),Z1771,Z1771⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z6594 u116 116),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,⟨(R (R (R Z4718 u63 63) u117 117) u127 127),(R (R Z7450 u28 28) u80 80),(R (R (R Z4718 u63 63) u117 117) u127 127),(R (R (R Z4718 u63 63) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4899 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1108,(R Z5489 u91 91),Z1108,Z1108⟩,⟨(R u57 Z2091 57),(R Z6030 u74 74),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3351,(R Z6790 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z436 u74 74),Z5016,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u121 Z1280 121),Z5606,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6226 u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3642,Z6923,Z3642,Z3642⟩⟩,⟨⟨Z653,Z5271,Z653,Z653⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),(R Z5705 u100 100),(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6444 u116 116),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨(R Z4342 u91 91),(R (R Z7168 u74 74) u116 116),(R Z4342 u91 91),(R Z4342 u91 91)⟩⟩,⟨⟨Z897,Z5377,Z897,Z897⟩,⟨Z1871,(R (R Z5837 u63 63) u127 127),Z1871,Z1871⟩,⟨(R u121 Z2950 121),(R (R Z6648 u99 99) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4779,(R Z7568 u28 28),Z4779,Z4779⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4827,Z7652,(R u1 Z18 1)⟩,⟨(R u84 Z947 84),(R Z5413 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1924,(R (R Z5861 u63 63) u127 127),Z1924,Z1924⟩,⟨(R u57 Z3020 57),(R Z6716 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z296 u69 69),Z4942,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1158 71),(R Z5517 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2185 u74 74) u110 110),Z6092,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3420,(R Z6837 u116 116),Z3420,Z3420⟩⟩,⟨⟨Z547,(R Z5052 u117 117),Z547,Z547⟩,⟨(R u84 Z1431 84),(R Z5643 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u107 Z2440 107),(R Z6304 u80 80),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3822,(R Z7016 u99 99),Z3822,Z3822⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),(R (R Z5746 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6508 u99 99),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨Z4514,(R (R Z7276 u99 99) u116 116),Z4514,Z4514⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4849,(R Z7763 u28 28),(R u1 Z39 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z5442 u63 63) u91 91) u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1977,Z5962,Z1977,Z1977⟩,⟨(R Z3121 u116 116),(R Z6737 u74 74),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4967 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1205 u20 20),Z5549,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2254,(R Z6134 u74 74),Z2254,Z2254⟩,⟨Z3472,(R Z6865 u99 99),Z3472,Z3472⟩⟩,⟨⟨(R (R Z594 u74 74) u80 80),(R Z5211 u91 91),(R (R Z594 u74 74) u80 80),(R (R Z594 u74 74) u80 80)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5667 u100 100),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2542 121),(R Z6348 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4030,(R (R (R Z7072 u28 28) u74 74) u80 80),Z4030,Z4030⟩⟩,⟨⟨Z775,Z5333,Z775,Z775⟩,⟨Z1746,(R Z5775 u117 117),Z1746,Z1746⟩,⟨Z2857,(R Z6558 u28 28),Z2857,Z2857⟩,⟨Z4666,(R (R Z7413 u28 28) u80 80),Z4666,Z4666⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4885 u117 117),(R Z7815 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R (R Z5463 u63 63) u91 91) u127 127),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u104 Z2070 104),Z6000,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R Z3315 u127 127),(R Z6764 u80 80),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4995 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1227 84),(R (R Z5586 u63 63) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u107 Z2278 107),Z6188,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3545,(R Z6895 u74 74),Z3545,Z3545⟩⟩,⟨⟨Z629,(R Z5243 u117 117),Z629,Z629⟩,⟨(R Z1578 u63 63),(R Z5693 u100 100),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2614,Z6408,Z2614,Z2614⟩,⟨(R Z4266 u100 100),(R (R Z7126 u74 74) u116 116),(R Z4266 u100 100),(R Z4266 u100 100)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5360 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1790 u43 43),Z5823,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u104 Z2914 104),(R Z6604 u99 99),(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨Z4738,(R Z7457 u80 80),Z4738,Z4738⟩⟩⟩,⟨⟨⟨Z259,(R (R Z4903 u63 63) u127 127),Z259,Z259⟩,⟨(R Z1123 u94 94),(R Z5494 u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2119 121),(R Z6044 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3357,Z6798,Z3357,Z3357⟩⟩,⟨⟨Z456,Z5030,Z456,Z456⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5611,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2342 u110 110),Z6240,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3649,(R (R Z6936 u28 28) u80 80),Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5276 u63 63) u127 127),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5712,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2668,Z6452,Z2668,Z2668⟩,⟨Z4446,(R (R Z7192 u28 28) u80 80),Z4446,Z4446⟩⟩,⟨⟨(R u84 Z903 84),(R (R Z5381 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1879,(R (R Z5842 u63 63) u127 127),Z1879,Z1879⟩,⟨(R u121 Z2954 121),Z6664,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4787 u100 100),(R Z7588 u28 28),(R Z4787 u100 100),(R Z4787 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4835,(R Z7733 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z998 84),(R (R Z5417 u63 63) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z5865 u63 63) u117 117) u127 127),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6720,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4948 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),(R Z5525 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2221 107),(R Z6104 u74 74),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3427,(R Z6847 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z553,(R (R Z5056 u63 63) u127 127),Z553,Z553⟩,⟨(R u84 Z1435 84),(R Z5648 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z6316 u80 80),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3866,(R Z7040 u74 74),Z3866,Z3866⟩⟩,⟨⟨(R u71 Z742 71),(R Z5313 u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1706 u99 99),(R (R Z5751 u63 63) u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u126 Z2813 126),Z6524,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R (R Z4551 u63 63) u127 127),(R (R Z7297 u28 28) u80 80),(R (R Z4551 u63 63) u127 127),(R (R Z4551 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4858 u63 63) u127 127),(R Z7769 u99 99),(R u1 Z44 1)⟩,⟨Z1025,(R (R Z5447 u91 91) u100 100),Z1025,Z1025⟩,⟨(R u7 Z1995 7),(R Z5972 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3195 126),(R Z6742 u74 74),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4975 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1209 84),Z5566,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2258,(R (R Z6144 u74 74) u99 99),Z2258,Z2258⟩,⟨Z3495,(R Z6883 u116 116),Z3495,Z3495⟩⟩,⟨⟨Z603,(R Z5217 u91 91),Z603,Z603⟩,⟨Z1487,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1487,Z1487⟩,⟨Z2576,Z6358,Z2576,Z2576⟩,⟨(R (R Z4045 u63 63) u127 127),(R (R Z7076 u74 74) u80 80),(R (R Z4045 u63 63) u127 127),(R (R Z4045 u63 63) u127 127)⟩⟩,⟨⟨Z780,(R (R Z5339 u63 63) u127 127),Z780,Z780⟩,⟨Z1758,(R Z5779 u117 117),Z1758,Z1758⟩,⟨(R Z2874 u117 117),(R Z6566 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z4674,(R (R Z7432 u80 80) u116 116),Z4674,Z4674⟩⟩⟩,⟨⟨⟨Z141,Z4889,(R (R Z7832 u99 99) u116 116),Z141⟩,⟨Z1079,(R (R Z5469 u91 91) u117 117),Z1079,Z1079⟩,⟨(R u104 (R Z2077 u100 100) 104),Z6008,(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨Z3320,(R Z6781 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z389 1),(R Z4999 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R (R Z5594 u100 100) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2287,Z6200,Z2287,Z2287⟩,⟨Z3550,(R Z6900 u74 74),Z3550,Z3550⟩⟩,⟨⟨Z641,(R Z5251 u100 100),Z641,Z641⟩,⟨(R Z1600 u91 91),(R (R (R Z5697 u63 63) u100 100) u127 127),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2626,Z6418,Z2626,Z2626⟩,⟨(R Z4299 u117 117),(R (R Z7143 u74 74) u116 116),(R Z4299 u117 117),(R Z4299 u117 117)⟩⟩,⟨⟨Z864,Z5366,Z864,Z864⟩,⟨Z1822,(R Z5828 u117 117),Z1822,Z1822⟩,⟨(R u57 Z2939 57),(R Z6622 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4746,(R (R Z7470 u80 80) u99 99),Z4746,Z4746⟩⟩⟩,⟨⟨⟨Z269,(R Z4925 u100 100),Z269,Z269⟩,⟨(R Z1128 u94 94),(R (R Z5499 u91 91) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2126 121),Z6054,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3375,(R Z6808 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z462,Z5036,Z462,Z462⟩,⟨(R Z1336 u94 94),(R (R Z5616 u63 63) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2347,(R Z6256 u28 28),Z2347,Z2347⟩,⟨Z3666,(R Z6943 u80 80),Z3666,Z3666⟩⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),Z5293,(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨Z1650,Z5730,Z1650,Z1650⟩,⟨Z2674,(R Z6468 u99 99),Z2674,Z2674⟩,⟨Z4463,Z7203,Z4463,Z4463⟩⟩,⟨⟨Z907,(R (R Z5396 u63 63) u127 127),Z907,Z907⟩,⟨Z1893,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1893,Z1893⟩,⟨(R u121 Z2958 121),Z6690,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4793,(R Z7593 u28 28),Z4793,Z4793⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38063 ok38063)
