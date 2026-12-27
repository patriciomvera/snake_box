import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s17899 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131949851967540) (lf 155653) (lf 155653)) (node (lf 11437512784544503578646) (lf 1130496975964553252) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 132507124990128) (lf 864776894657495068)) (node (node (lf 112711552966797) (lf 15033253946) (lf 112711552966797) (lf 112711552966797)) (node (lf 8412670172896167502018) (lf 1103500669115629636) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 3252619) (lf 1026906485403975708)) (node (node (lf 120407060603027) (lf 1035945570495938646) (lf 120407060603027) (lf 120407060603027)) (node (lf 9002984002601856041108) (lf 1071975468502810644) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3391829) (lf 94566456131628)) (node (node (lf 127005875298467) (lf 1103478675661520916) (lf 127005875298467) (lf 127005875298467)) (node (lf 15101313244) (lf 1818808) (lf 15101313244) (lf 15101313244)) (lf 9328607284) (lf 900825483422728244))) (node (node (node (lf 1597587) (lf 1008926175512969270) (lf 1597587) (lf 1597587)) (node (lf 4228341787) (lf 138001058676774) (lf 4228341787) (lf 4228341787)) (lf 2056419) (lf 7822239228152575868956)) (node (node (lf 1543675923) (lf 1008926176184057920) (lf 1543675923) (lf 1543675923)) (node (lf 118760746287240) (lf 84671522357256) (lf 118760746287240) (lf 118760746287240)) (lf 3260685) (lf 105557411659816)) (node (node (lf 86321998758028) (lf 136347898544234) (lf 86321998758028) (lf 86321998758028)) (node (lf 66526426882121) (lf 765702099425329184) (lf 66526426882121) (lf 66526426882121)) (lf 3457383) (lf 1008911881190506540)) (node (node (lf 11544125578) (lf 1130500273559961622) (lf 11544125578) (lf 11544125578)) (lf 195719848296484) (lf 105562176487482) (lf 1026930672914726964))) (node (node (node (lf 10000375941) (lf 105560230330426) (lf 10000375941) (lf 10000375941)) (node (lf 69823216705591) (lf 1103500667370799146) (lf 69823216705591) (lf 69823216705591)) (lf 8523800663) (lf 85770363158556)) (node (node (lf 10537312389) (lf 981894677043822664) (lf 10537312389) (lf 10537312389)) (node (lf 925769) (lf 104462731952136) (lf 925769) (lf 925769)) (lf 3244321) (lf 15032860712)) (node (node (lf 2886000675) (lf 1130511267736879112) (lf 2886000675) (lf 2886000675)) (node (lf 15101272265) (lf 7010528450110397169700) (lf 15101272265) (lf 15101272265)) (lf 3449251) (lf 981879285223211052)) (node (node (lf 130303739076749) (lf 1130494776270176282) (lf 130303739076749) (lf 130303739076749)) (lf 15504023753) (lf 131956428824688) (lf 116555346772020))) (node (node (node (lf 13490069641) (lf 981901273039798330) (lf 13490069641) (lf 13490069641)) (node (lf 15235326147) (lf 16443326648) (lf 15235326147) (lf 15235326147)) (lf 16712130777) (lf 8486421093999130017820)) (node (node (lf 10134659209) (lf 9150611993433217990732) (lf 10134659209) (lf 10134659209)) (node (lf 14698569875) (lf 122058139861004) (lf 14698569875) (lf 14698569875)) (lf 3244337) (lf 125352782102568)) (node (node (lf 55528894341157) (lf 1130494775330652172) (lf 55528894341157) (lf 55528894341157)) (node (lf 15101305045) (lf 828759099599880230) (lf 15101305045) (lf 15101305045)) (lf 954848891969896476) (lf 1035927976698888244)) (node (node (lf 131953275011216) (lf 137999849668640) (lf 131953275011216) (lf 131953275011216)) (lf 199018786078762) (lf 1116978477548240924) (lf 125359358771252)))) (node (node (node (node (lf 1106053) (lf 1026920777309962294) (lf 1106053) (lf 1106053)) (node (lf 100617327796375) (lf 138001058660388) (lf 100617327796375) (lf 100617327796375)) (lf 811059) (lf 963856087936040988)) (node (node (lf 7527046286980775231620) (lf 125351439925306) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8412670172895966150788) (lf 2007262) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 3514795) (lf 819749693805658152)) (node (node (lf 981870491076804746) (lf 1117015867520909402) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1540295949653041234) (lf 909820593283874838) (lf 1540295949653041234) (lf 1540295949653041234)) (lf 3408215) (lf 864785690750566444)) (node (node (lf 126456052375686) (lf 134703731605524) (lf 126456052375686) (lf 126456052375686)) (node (lf 6913040483) (lf 118760409858116) (lf 6913040483) (lf 6913040483)) (lf 15033524276) (lf 981890277923356724))) (node (node (node (lf 872488965) (lf 123157517156406) (lf 872488965) (lf 872488965)) (node (lf 483373) (lf 16443031590) (lf 483373) (lf 483373)) (lf 1859763) (lf 864776894657544220)) (node (node (lf 10403094675) (lf 1117015865776078912) (lf 10403094675) (lf 10403094675)) (node (lf 981896882577490058) (lf 7969732104954111623176) (lf 981896882577490058) (lf 981896882577490058)) (lf 3227925) (lf 119852807651368)) (node (node (lf 10671579287) (lf 1103464381204840456) (lf 10671579287) (lf 10671579287)) (node (lf 136904298930391) (lf 972870983906312224) (lf 136904298930391) (lf 136904298930391)) (lf 3285391) (lf 7527172396562072010796)) (node (node (lf 26941055131685) (lf 1103489670912180246) (lf 26941055131685) (lf 26941055131685)) (lf 9003074083391570215076) (lf 136348502523962) (lf 109959619084340))) (node (node (node (lf 13221666949) (lf 954873077803057210) (lf 13221666949) (lf 13221666949)) (node (lf 12886466718) (lf 1130507971886301232) (lf 12886466718) (lf 12886466718)) (lf 7986667575) (lf 8855301932278463594524)) (node (node (lf 1237015) (lf 1117015866312949832) (lf 1237015) (lf 1237015)) (node (lf 5839167571) (lf 14899281928) (lf 5839167571) (lf 5839167571)) (lf 3211559) (lf 131948912001064)) (node (node (lf 12013838499) (lf 1103500665089097736) (lf 12013838499) (lf 12013838499)) (node (lf 1794139) (lf 882806693040783396) (lf 1794139) (lf 1794139)) (lf 3187075) (lf 9150611975841031946284)) (node (node (lf 1062944631225090188) (lf 138001058578458) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 16712081637) (lf 774704900767809564) (lf 981902372551442484))) (node (node (node (lf 1400971) (lf 1080980466318344250) (lf 1400971) (lf 1400971)) (node (lf 46734412161093) (lf 16443490488) (lf 46734412161093) (lf 46734412161093)) (lf 2056429) (lf 8486457122796149047324)) (node (node (lf 14564139159) (lf 1080987070099226708) (lf 14564139159) (lf 14564139159)) (node (lf 46734814781461) (lf 15973056524) (lf 46734814781461) (lf 46734814781461)) (lf 3473717) (lf 864785690750517292)) (node (node (lf 125905692565667) (lf 134702523580428) (lf 125905692565667) (lf 125905692565667)) (node (lf 14832803997) (lf 972878685722574886) (lf 14832803997) (lf 14832803997)) (lf 1116978478823964700) (lf 109955995090996)) (node (node (lf 3959873587) (lf 16443179040) (lf 3959873587) (lf 3959873587)) (lf 15906676941) (lf 774704901707366428) (lf 136354475212852)))) (node (node (node (node (lf 1597573) (lf 1008911881861595190) (lf 1597573) (lf 1597573)) (node (lf 9076653868811560468630) (lf 1103500666968145956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 2056437) (lf 1035913683047710748)) (node (node (lf 1302667) (lf 1008916280579260480) (lf 1302667) (lf 1302667)) (node (lf 4899512329) (lf 16846143690) (lf 4899512329) (lf 4899512329)) (lf 3211529) (lf 954857684640038952)) (node (node (lf 18143888236557) (lf 1080983764853407834) (lf 18143888236557) (lf 18143888236557)) (node (lf 999917878962176150) (lf 13557219350) (lf 999917878962176150) (lf 999917878962176150)) (lf 3375461) (lf 981879282807029804)) (node (node (lf 26940786647049) (lf 1130488178931875862) (lf 26940786647049) (lf 26940786647049)) (node (lf 15369789635) (lf 130856783642712) (lf 15369789635) (lf 15369789635)) (lf 136348502523956) (lf 105560230330420))) (node (node (node (lf 1409392645) (lf 900825483422728250) (lf 1409392645) (lf 1409392645)) (node (lf 532509) (lf 134706147672102) (lf 532509) (lf 532509)) (lf 2007269) (lf 963856087936090140)) (node (node (lf 7748434236364146507923) (lf 105561572851776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 182524098150412) (lf 7969759126551875895304) (lf 182524098150412) (lf 182524098150412)) (lf 3227927) (lf 7113965608)) (node (node (lf 14966579351) (lf 1103473177297993736) (lf 14966579351) (lf 14966579351)) (node (lf 16711885015) (lf 13153894432) (lf 16711885015) (lf 16711885015)) (lf 3482023) (lf 1008918478260371500)) (node (node (lf 26941055082509) (lf 1103500666028621846) (lf 26941055082509) (lf 26941055082509)) (lf 1612353544697692198) (lf 123158188318784) (lf 1026932871938015284))) (node (node (node (lf 1368199) (lf 109958276907066) (lf 1368199) (lf 1368199)) (node (lf 106115691389105) (lf 138002266718256) (lf 106115691389105) (lf 106115691389105)) (lf 16577781975) (lf 7822320292945868685340)) (node (node (lf 152837888065559) (lf 8855392030659290234956) (lf 152837888065559) (lf 152837888065559)) (node (lf 5839151123) (lf 82472767504396) (lf 5839151123) (lf 5839151123)) (lf 3408169) (lf 123159530078248)) (node (node (lf 15235080355) (lf 134706147426312) (lf 15235080355) (lf 15235080355)) (node (lf 122610245066907) (lf 909831589339840548) (lf 122610245066907) (lf 122610245066907)) (lf 3383707) (lf 1116987274044571692)) (node (node (lf 62126769446953) (lf 16442933274) (lf 62126769446953) (lf 62126769446953)) (lf 136355549855972) (lf 900805692213231644) (lf 1117010363385823284))) (node (node (node (lf 1206988891270258692) (lf 123159664312378) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 125907840311491) (lf 16443228222) (lf 125907840311491) (lf 125907840311491)) (lf 1941725) (lf 1008923974744850460)) (node (node (lf 14564139145) (lf 9150611997831264501844) (lf 14564139145) (lf 14564139145)) (node (lf 12544182333624451366932) (lf 91269397528596) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3522871) (lf 963864884029063212)) (node (node (lf 125355399856260) (lf 134703731539980) (lf 125355399856260) (lf 125355399856260)) (node (lf 123710025162911) (lf 999917875672842278) (lf 123710025162911) (lf 123710025162911)) (lf 105562176487464) (lf 119852807700532)) (node (node (lf 3557187621) (lf 2007072) (lf 3557187621) (lf 3557187621)) (lf 1966319) (lf 7822194192156302082076) (lf 1117018059967332404)))) (node (node (node (node (lf 1204363) (lf 1008916279908171830) (lf 1204363) (lf 1204363)) (node (lf 16711688377) (lf 1130496976098770982) (lf 16711688377) (lf 16711688377)) (lf 2056439) (lf 85770363109404)) (node (node (lf 11879456909) (lf 7896161332227578953792) (lf 11879456909) (lf 11879456909)) (node (lf 14564270277) (lf 16846274782) (lf 14564270277) (lf 14564270277)) (lf 3326217) (lf 1116987273641295912)) (node (node (lf 18143888187405) (lf 136354475212906) (lf 18143888187405) (lf 18143888187405)) (node (lf 1108007568553951382) (lf 6272631660065350516762) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3506533) (lf 1080958476085575724)) (node (node (lf 1400875) (lf 1103473178237517846) (lf 1400875) (lf 1400875)) (lf 195719848542276) (lf 1026920779659116598) (lf 954873077803057204))) (node (node (node (lf 9463472261) (lf 981890277923356730) (lf 9463472261) (lf 9463472261)) (node (lf 1564735) (lf 134702523826218) (lf 1564735) (lf 1564735)) (lf 8121147495) (lf 1035913683047759900)) (node (node (lf 10182981046450943836164) (lf 954873079279550536) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1062970472097464516) (lf 7969786148149640167432) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 3162395) (lf 1026920777309929512)) (node (node (lf 19327877153) (lf 1130500272620437512) (lf 19327877153) (lf 19327877153)) (node (lf 136903762026697) (lf 6272640672762163413028) (lf 136903762026697) (lf 136903762026697)) (lf 3252619) (lf 9150539918246993887276)) (node (node (lf 95119232770189) (lf 134700509429786) (lf 95119232770189) (lf 95119232770189)) (lf 16040911015) (lf 123159530496084) (lf 963886874261880884))) (node (node (node (lf 1188989886728839172) (lf 981896874993221690) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 12953518256) (lf 134702926594110) (lf 12953518256) (lf 12953518256)) (lf 206716307161176) (lf 900805694495195164)) (node (node (lf 12282224791) (lf 8855419052257054507084) (lf 12282224791) (lf 12282224791)) (node (lf 14295916691) (lf 909820592612786188) (lf 14295916691) (lf 14295916691)) (lf 3260715) (lf 1026940568519524392)) (node (node (lf 1351717) (lf 1103466580496564236) (lf 1351717) (lf 1351717)) (node (lf 15101305051) (lf 999917875538624548) (lf 15101305051) (lf 15101305051)) (lf 85771235524636) (lf 918834384642424884)) (node (node (lf 132504104607917) (lf 138004682457114) (lf 132504104607917) (lf 132504104607917)) (lf 136355549839560) (lf 981870486713860124) (lf 119853881704500))) (node (node (node (lf 112710479126669) (lf 1117012562409111610) (lf 112710479126669) (lf 112710479126669)) (node (lf 117111478853765) (lf 138003609010238) (lf 117111478853765) (lf 117111478853765)) (lf 210015244697662) (lf 1035951070067343388)) (node (node (lf 118759605059720) (lf 1080987070233444438) (lf 118759605059720) (lf 118759605059720)) (node (lf 121510599237829) (lf 107762072190996) (lf 121510599237829) (lf 121510599237829)) (lf 3490121) (lf 1035922479140732972)) (node (node (lf 1324087979945549858) (lf 138004682342412) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 123160269340830) (lf 107763951239216) (lf 123160269340830) (lf 123160269340830)) (lf 94567328596012) (lf 7114014772)) (node (node (lf 30239992635415) (lf 16846143520) (lf 30239992635415) (lf 30239992635415)) (lf 24696987696) (lf 9150359765465805717532) (lf 131948912394292))))) (node (node (node (node (node (lf 286725) (lf 864791188308705334) (lf 286725) (lf 286725)) (node (lf 11437512780695877238806) (lf 1103478676735262756) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 974947) (lf 900805692213329948)) (node (node (lf 6346382602072256233604) (lf 131956428636218) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7822338331541218279556) (lf 2007242) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 3285391) (lf 1035913684658733084)) (node (node (lf 711654513434574986) (lf 1035951074228093018) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 9003002017000365523092) (lf 10066591766) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3473749) (lf 819749694074175532)) (node (node (lf 100066766635142) (lf 134702523645972) (lf 100066766635142) (lf 100066766635142)) (node (lf 15101313240) (lf 1949880) (lf 15101313240) (lf 15101313240)) (lf 105562176487476) (lf 918839882200645684))) (node (node (node (lf 1597603) (lf 8412697182392592056374) (lf 1597603) (lf 1597603)) (node (lf 34638576050203) (lf 1103486373450989606) (lf 34638576050203) (lf 34638576050203)) (lf 2056403) (lf 1008906382558543900)) (node (node (lf 1812111379) (lf 1035951072483262528) (lf 1812111379) (lf 1812111379)) (node (lf 120410282221763) (lf 9127067656) (lf 120410282221763) (lf 120410282221763)) (lf 3293453) (lf 109955995041832)) (node (node (lf 120956816408724) (lf 1103458883646619656) (lf 120956816408724) (lf 120956816408724)) (node (lf 66526426865737) (lf 11006148640) (lf 66526426865737) (lf 66526426865737)) (lf 3391851) (lf 8486367059599694495788)) (node (node (lf 94569476931722) (lf 134702523662358) (lf 94569476931722) (lf 94569476931722)) (lf 15369789637) (lf 109960223064122) (lf 109958276907060))) (node (node (node (lf 11074117765) (lf 1116998268757737530) (lf 11074117765) (lf 11074117765)) (node (lf 1432179870104240182) (lf 138003608846378) (lf 1432179870104240182) (lf 1432179870104240182)) (lf 8523800631) (lf 8412580074508629049372)) (node (node (lf 14295474325) (lf 1035951073020133448) (lf 14295474325) (lf 14295474325)) (node (lf 7583932489) (lf 7969849198544423469064) (lf 7583932489) (lf 7583932489)) (lf 3277089) (lf 125351036928040)) (node (node (lf 6644097059) (lf 16442785800) (lf 6644097059) (lf 6644097059)) (node (lf 16711950553) (lf 828759099465662500) (lf 16711950553) (lf 16711950553)) (lf 3473785) (lf 1026943871886327852)) (node (node (lf 792728653582860428) (lf 1103475377529241626) (lf 792728653582860428) (lf 792728653582860428)) (lf 16712081639) (lf 136354475335800) (lf 1080980466318344244))) (node (node (node (lf 900799099506311300) (lf 123159530078266) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1613893) (lf 16845979832) (lf 1613893) (lf 1613893)) (lf 16711884985) (lf 918820093004709916)) (node (node (lf 12416376981) (lf 1008923978502946900) (lf 12416376981) (lf 12416376981)) (node (lf 8043744303020015894674) (lf 104463000387596) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3260721) (lf 136347495776296)) (node (node (lf 88253503491431971867082756) (lf 1130496974353940492) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15101305037) (lf 96768163708966) (lf 15101305037) (lf 15101305037)) (lf 963856091224653852) (lf 100062672109620)) (node (node (lf 131954281685136) (lf 134701583253536) (lf 131954281685136) (lf 131954281685136)) (lf 16175177957) (lf 85770363011100) (lf 126458870415412)))) (node (node (node (node (lf 1138821) (lf 1035927976698921014) (lf 1138821) (lf 1138821)) (node (lf 105015642742935) (lf 1103489671851704356) (lf 105015642742935) (lf 105015642742935)) (lf 679987) (lf 981870486713958428)) (node (node (lf 1187979) (lf 1117018059967332410) (lf 1187979) (lf 1187979)) (node (lf 8412670172896167501956) (lf 2056414) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 3547567) (lf 94561892663336)) (node (node (lf 981871590588432522) (lf 123159933075546) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 135804653084887) (lf 96767089967126) (lf 135804653084887) (lf 135804653084887)) (lf 3391835) (lf 900814488306401324)) (node (node (lf 26940786663461) (lf 138002266488852) (lf 26940786663461) (lf 26940786663461)) (node (lf 7181475939) (lf 14899773508) (lf 7181475939) (lf 7181475939)) (lf 126452897726516) (lf 123158187737140))) (node (node (node (lf 1409359877) (lf 1026920779055136822) (lf 1409359877) (lf 1409359877)) (node (lf 483357) (lf 16845684774) (lf 483357) (lf 483357)) (lf 1728691) (lf 900805692213379100)) (node (node (lf 12013707411) (lf 123158188245056) (lf 12013707411) (lf 12013707411)) (node (lf 119860392116362) (lf 828753600028393480) (lf 119860392116362) (lf 119860392116362)) (lf 3277077) (lf 15032811560)) (node (node (lf 12819095707) (lf 1103466580228128776) (lf 12819095707) (lf 12819095707)) (node (lf 15101272279) (lf 11811553312) (lf 15101272279) (lf 15101272279)) (lf 3408241) (lf 7822320301741961707564)) (node (node (lf 3288703019) (lf 16442900502) (lf 3288703019) (lf 3288703019)) (lf 1892455) (lf 136348770959418) (lf 954875276826345524))) (node (node (node (lf 13221798021) (lf 963880277192015930) (lf 13221798021) (lf 13221798021)) (node (lf 12819284126) (lf 1103489672657010736) (lf 12819284126) (lf 12819284126)) (lf 16712130791) (lf 9150449837458353291292)) (node (node (lf 152835740327954) (lf 123158725115976) (lf 152835740327954) (lf 152835740327954)) (node (lf 6107603027) (lf 999917873659576328) (lf 6107603027) (lf 6107603027)) (lf 3227943) (lf 105560230330408)) (node (node (lf 15235063971) (lf 1130522262853320712) (lf 15235063971) (lf 15235063971)) (node (lf 23220412498) (lf 12349374500) (lf 23220412498) (lf 23220412498)) (lf 3219847) (lf 1026915281496997932)) (node (node (lf 1062946280693858444) (lf 1103486372645683226) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 16175112393) (lf 85765396955164) (lf 123159664312372))) (node (node (node (lf 1663115) (lf 1117009263874179130) (lf 1663115) (lf 1663115)) (node (lf 55530505183301) (lf 16846143672) (lf 55530505183301) (lf 55530505183301)) (lf 2056413) (lf 954848890023739420)) (node (node (lf 12416360585) (lf 1117015867118256212) (lf 12416360585) (lf 12416360585)) (node (lf 48933972254741) (lf 1071975467965939724) (lf 48933972254741) (lf 48933972254741)) (lf 3506485) (lf 900814488306352172)) (node (node (lf 125905692565637) (lf 138001058463756) (lf 125905692565637) (lf 125905692565637)) (node (lf 14832738461) (lf 7969849215037097885734) (lf 14832738461) (lf 14832738461)) (lf 85770967695388) (lf 112155286782004)) (node (node (lf 12282388643) (lf 134702925594656) (lf 12282388643) (lf 12282388643)) (lf 15906676909) (lf 7084324429206577840156) (lf 15033417780)))) (node (node (node (node (lf 1204359) (lf 8412580088802280210486) (lf 1204359) (lf 1204359)) (node (lf 12953526455) (lf 134705073913892) (lf 12953526455) (lf 12953526455)) (lf 2007267) (lf 85769020932124)) (node (node (lf 1302663) (lf 1008918479602548800) (lf 1302663) (lf 1302663)) (node (lf 48933166948361) (lf 16846274762) (lf 48933166948361) (lf 48933166948361)) (lf 3227913) (lf 981879282806915112)) (node (node (lf 2214830107) (lf 1117018066946818148) (lf 2214830107) (lf 2214830107)) (node (lf 9076798002144061571222) (lf 118757322850326) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3391845) (lf 123156845510700)) (node (node (lf 1333091880732508196) (lf 134700240994326) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 15369789603) (lf 9060728884) (lf 1116998268757737524))) (node (node (node (lf 2483134469) (lf 918839882200645690) (lf 2483134469) (lf 2483134469)) (node (lf 434221) (lf 138004682555430) (lf 434221) (lf 434221)) (lf 2007253) (lf 981870486714007580)) (node (node (lf 1220629) (lf 1116998269160849472) (lf 1220629) (lf 1220629)) (node (lf 112713566560397) (lf 1071950178929688584) (lf 112713566560397) (lf 112713566560397)) (lf 3277079) (lf 131948911951912)) (node (node (lf 14966841503) (lf 1130494775062216712) (lf 14966841503) (lf 14966841503)) (node (lf 123709622493385) (lf 14496235552) (lf 123709622493385) (lf 123709622493385)) (lf 3359091) (lf 918828890439909420)) (node (node (lf 3020201997) (lf 138003608682518) (lf 3020201997) (lf 3020201997)) (lf 196820501061670) (lf 1035933476472012864) (lf 112157300195380))) (node (node (node (lf 1122313) (lf 1080973869248479290) (lf 1122313) (lf 1122313)) (node (lf 106115624272048) (lf 1103500667773452336) (lf 106115624272048) (lf 106115624272048)) (lf 16577781943) (lf 8043681221830785957916)) (node (node (lf 10671546515) (lf 9150539935839179931724) (lf 10671546515) (lf 10671546515)) (node (lf 14430150867) (lf 84671790792716) (lf 14430150867) (lf 14430150867)) (lf 3457321) (lf 1117009263874179112)) (node (node (lf 12013887651) (lf 138004682309640) (lf 12013887651) (lf 12013887651)) (node (lf 122610245001371) (lf 107763145932836) (lf 122610245001371) (lf 122610245001371)) (lf 3408255) (lf 100059450884148)) (node (node (lf 1369129474381414440) (lf 16845586458) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 131956832239816) (lf 918820090991149084) (lf 123159932780596))) (node (node (node (lf 1207006483456303108) (lf 1026940568519524410) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 125908377182403) (lf 16845881406) (lf 125908377182403) (lf 125908377182403)) (lf 137455329968348) (lf 8412679153700431380508)) (node (node (lf 101165137297544) (lf 8486484176279750525014) (lf 101165137297544) (lf 101165137297544)) (node (lf 1531270608053633044) (lf 7969759133148945661972) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3244351) (lf 981879282806980652)) (node (node (lf 125355869642884) (lf 138002266423308) (lf 125355869642884) (lf 125355869642884)) (node (lf 123160269373654) (lf 909831589742493738) (lf 123160269373654) (lf 123160269373654)) (lf 15033491496) (lf 15032860724)) (node (node (lf 3557072917) (lf 16443326496) (lf 3557072917) (lf 3557072917)) (lf 16108085478) (lf 8043555121041219354652) (lf 125352782102580)))) (node (node (node (node (lf 1335435) (lf 900819988146356278) (lf 1335435) (lf 1335435)) (node (lf 136352328261814) (lf 1103478676869480486) (lf 136352328261814) (lf 136352328261814)) (lf 2023651) (lf 819740897981153308)) (node (node (lf 11879456905) (lf 1008922877649125440) (lf 11879456905) (lf 11879456905)) (node (lf 119310502109321) (lf 76974940848136) (lf 119310502109321) (lf 119310502109321)) (lf 3178765) (lf 94566456066088)) (node (node (lf 86322065875085) (lf 1117024664016584816) (lf 86322065875085) (lf 86322065875085)) (node (lf 1777753) (lf 7969759136447480545306) (lf 1777753) (lf 1777753)) (lf 3359079) (lf 1116987273641410604)) (node (node (lf 58827831877675) (lf 1130494776001740822) (lf 58827831877675) (lf 58827831877675)) (lf 195719848542244) (lf 1035927978913873974) (lf 963880277192015924))) (node (node (node (lf 10000343173) (lf 123158187737146) (lf 10000343173) (lf 10000343173)) (node (lf 35738356244535) (lf 16443064362) (lf 35738356244535) (lf 35738356244535)) (lf 8121147479) (lf 85769020981276)) (node (node (lf 10537312403) (lf 9150539933640156676168) (lf 10537312403) (lf 10537312403)) (node (lf 1062970472097464460) (lf 12349145096) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3195163) (lf 105557411708968)) (node (node (lf 1335331) (lf 134702523547656) (lf 1335331) (lf 1335331)) (node (lf 14564368585) (lf 828753601907441700) (lf 14564368585) (lf 14564368585)) (lf 3375481) (lf 954857687458938924)) (node (node (lf 97318390243469) (lf 137999044313114) (lf 97318390243469) (lf 97318390243469)) (lf 1108016365720846502) (lf 123159664713814) (lf 981901273039798324))) (node (node (node (lf 1188989886728839172) (lf 123158993141818) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 1597507) (lf 134703329247300) (lf 1597507) (lf 1597507)) (lf 25233924214) (lf 7822338307344378200092)) (node (node (lf 14429708439) (lf 981896877409255500) (lf 14429708439) (lf 14429708439)) (node (lf 14698602707) (lf 1071950179198124044) (lf 14698602707) (lf 14698602707)) (lf 3309867) (lf 125359358771240)) (node (node (lf 29140078370853) (lf 134699569905676) (lf 29140078370853) (lf 29140078370853)) (node (lf 14832853205) (lf 1071975469576552484) (lf 14832853205) (lf 14832853205)) (lf 819740903148535836) (lf 954863182198259764)) (node (node (lf 132503030833297) (lf 134701180551200) (lf 132503030833297) (lf 132503030833297)) (lf 24294285410) (lf 123155771621404) (lf 1080983764853276724))) (node (node (node (lf 95118293049477) (lf 119855223881786) (lf 95118293049477) (lf 95118293049477)) (node (lf 125908377247941) (lf 138004682752062) (lf 125908377247941) (lf 125908377247941)) (lf 3187075) (lf 123155772162076)) (node (node (lf 118759605043336) (lf 1117015867252473942) (lf 118759605043336) (lf 118759605043336)) (node (lf 121510330671253) (lf 118757188632596) (lf 121510330671253) (lf 121510330671253)) (lf 3391821) (lf 94565113954348)) (node (node (lf 1324114368224616482) (lf 1103472078591655956) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 122610177982622) (lf 972881985465417790) (lf 122610177982622) (lf 122610177982622)) (lf 1116987274916986924) (lf 131948912001076)) (node (node (lf 34638307581975) (lf 16846274592) (lf 34638307581975) (lf 34638307581975)) (lf 16175194349) (lf 774704906270769180) (lf 136347495776308))))) (node (node (node (node (node (lf 286739) (lf 954863182198292534) (lf 286739) (lf 286739)) (node (lf 105015777091751) (lf 1130500274499485732) (lf 105015777091751) (lf 105015777091751)) (lf 974899) (lf 918820090991247388)) (node (node (lf 7526974222789667537028) (lf 136354475212858) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8412634141899923931268) (lf 2056394) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 3318163) (lf 1080949679992946716)) (node (node (lf 8043492070650799079562) (lf 123159932911706) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9003002018649834291348) (lf 6272631657866327261206) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3490133) (lf 8412535047308448284716)) (node (node (lf 126455045701766) (lf 1103489670777962516) (lf 126455045701766) (lf 126455045701766)) (node (lf 15101296856) (lf 122060287705176) (lf 15101296856) (lf 15101296856)) (lf 109960223064116) (lf 954868679756480564))) (node (node (node (lf 7158066364012550996100) (lf 1026943872557416502) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 532539) (lf 1130507971215212582) (lf 532539) (lf 532539)) (lf 2056371) (lf 8486322014807327686684)) (node (node (lf 1812127763) (lf 123158188081216) (lf 1812127763) (lf 1812127763)) (node (lf 112163810721930) (lf 828752500516749320) (lf 112163810721930) (lf 112163810721930)) (lf 3178773) (lf 112155286732840)) (node (node (lf 120956816408716) (lf 1103463281693196296) (lf 120956816408716) (lf 120956816408716)) (node (lf 123709622509781) (lf 11140382752) (lf 123709622509781) (lf 123709622509781)) (lf 3441003) (lf 9150449846254446313516)) (node (node (lf 11476942986) (lf 1103486372377247766) (lf 11476942986) (lf 11476942986)) (lf 15906676933) (lf 15033491514) (lf 1080973869248479284))) (node (node (node (lf 13221601413) (lf 105561572507706) (lf 13221601413) (lf 13221601413)) (node (lf 106115691372703) (lf 138004682588202) (lf 106115691372703) (lf 106115691372703)) (lf 7986798679) (lf 8486367050803601473564)) (node (node (lf 14295408773) (lf 123158724952136) (lf 14295408773) (lf 14295408773)) (node (lf 184725470281800) (lf 107761266884616) (lf 184725470281800) (lf 184725470281800)) (lf 3195173) (lf 126450682773544)) (node (node (lf 11208532131) (lf 16845438984) (lf 11208532131) (lf 11208532131)) (node (lf 16711885001) (lf 96768029491236) (lf 16711885001) (lf 16711885001)) (lf 3506553) (lf 1117015864433901612)) (node (node (lf 1062946280693907620) (lf 1130500273828397082) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 16175128777) (lf 1035953267681312868) (lf 1117009263874179124))) (node (node (node (lf 1155211) (lf 1035944469373550650) (lf 1155211) (lf 1155211)) (node (lf 42336097181763) (lf 134704671424600) (lf 42336097181763) (lf 42336097181763)) (lf 1121531563521802424) (lf 7896161312436369653788)) (node (node (lf 12416376969) (lf 9150548947436481200212) (lf 12416376969) (lf 12416376969)) (node (lf 1744981) (lf 107761535320076) (lf 1744981) (lf 1744981)) (lf 3309873) (lf 819749693805723692)) (node (node (lf 88255274378863047984037892) (lf 1103478675124649996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15101304989) (lf 7969786164642314584102) (lf 15101304989) (lf 15101304989)) (lf 123155772399644) (lf 100064014286900)) (node (node (lf 3691421747) (lf 138000118136864) (lf 3691421747) (lf 3691421747)) (lf 16175177933) (lf 774704901304713244) (lf 15033253940)))) (node (node (node (node (lf 1204357) (lf 1116992771199549494) (lf 1204357) (lf 1204357)) (node (lf 9076653869361651925142) (lf 16443015204) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1666396739890462770) (lf 123155771719708)) (node (node (lf 1187975) (lf 125352782102586) (lf 1187975) (lf 1187975)) (node (lf 1646665) (lf 2007278) (lf 1646665) (lf 1646665)) (lf 3383707) (lf 864785690750451752)) (node (node (lf 1286173) (lf 8486529214475047567450) (lf 1286173) (lf 1286173)) (node (lf 135804653068439) (lf 12349259798) (lf 135804653068439) (lf 135804653068439)) (lf 3318163) (lf 918828887084318764)) (node (node (lf 22542605918217) (lf 1103500665894404116) (lf 22542605918217) (lf 22542605918217)) (node (lf 7181492323) (lf 15973515332) (lf 7181492323) (lf 7181492323)) (lf 9060565044) (lf 1026926274868150324))) (node (node (node (lf 2483101701) (lf 1035927978309894198) (lf 2483101701) (lf 2483101701)) (node (lf 532533) (lf 1103500667102363686) (lf 532533) (lf 532533)) (lf 9224480056518695862450) (lf 918820090991296540)) (node (node (lf 10403111059) (lf 1026926276613275712) (lf 10403111059) (lf 10403111059)) (node (lf 1679437) (lf 91268592222216) (lf 1679437) (lf 1679437)) (lf 3162391) (lf 125351036878888)) (node (node (lf 14966579355) (lf 1103472077786349576) (lf 14966579355) (lf 14966579355)) (node (lf 136903762043081) (lf 118759604551712) (lf 136903762043081) (lf 136903762043081)) (lf 3441009) (lf 1008916279237083180)) (node (node (lf 26941055131661) (lf 16845553686) (lf 26941055131661) (lf 26941055131661)) (lf 196820501061730) (lf 9060728890) (lf 981896874993221684))) (node (node (node (lf 1122439) (lf 123158724673594) (lf 1122439) (lf 1122439)) (node (lf 1581121) (lf 16443113520) (lf 1581121) (lf 1581121)) (lf 16712130775) (lf 864776898818342940)) (node (node (lf 152837887811602) (lf 9150611991234194735176) (lf 152837887811602) (lf 152837887811602)) (node (lf 6107619411) (lf 1071975467697504264) (lf 6107619411) (lf 6107619411)) (lf 3260711) (lf 105561572507688)) (node (node (lf 11476983971) (lf 134705073684488) (lf 11476983971) (lf 11476983971)) (node (lf 190221619183642) (lf 122058140057636) (lf 190221619183642) (lf 190221619183642)) (lf 3416479) (lf 1035922480751755308)) (node (node (lf 1450033) (lf 1130507970409906202) (lf 1450033) (lf 1450033)) (lf 16711983305) (lf 85765799608348) (lf 1026938369496236084))) (node (node (node (lf 1155085) (lf 116556688949306) (lf 1155085) (lf 1155085)) (node (lf 55531042054213) (lf 16443621560) (lf 55531042054213) (lf 55531042054213)) (lf 2007277) (lf 8855392004271011168284)) (node (node (lf 14563844233) (lf 123159530422356) (lf 14563844233) (lf 14563844233)) (node (lf 1531272257522516036) (lf 6272631656766815633428) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3359031) (lf 918828887084269612)) (node (node (lf 94569074278532) (lf 1103489670241091596) (lf 94569074278532) (lf 94569074278532)) (node (lf 123710025195735) (lf 107763280150566) (lf 123710025195735) (lf 123710025195735)) (lf 9060122664) (lf 116553870164020)) (node (node (lf 12282388627) (lf 138001460477984) (lf 12282388627) (lf 12282388627)) (lf 15906480301) (lf 7379472334386467536924) (lf 125351439925300)))) (node (node (node (node (lf 1335431) (lf 8855301946572114755638) (lf 1335431) (lf 1335431)) (node (lf 136902151184567) (lf 134706147655716) (lf 136902151184567) (lf 136902151184567)) (lf 2007251) (lf 1080949679992504348)) (node (node (lf 86871083401350) (lf 918839884214009920) (lf 86871083401350) (lf 86871083401350)) (node (lf 5973286921) (lf 134705074339928) (lf 5973286921) (lf 5973286921)) (lf 3260681) (lf 123156845396008)) (node (node (lf 15944730714125) (lf 1117019166458445926) (lf 15944730714125) (lf 15944730714125)) (node (lf 1108004270019068054) (lf 15973138454) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3424613) (lf 1026915279751823404)) (node (node (lf 1333091880732508168) (lf 137998775877654) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 15504007331) (lf 864791193073483830) (lf 105561572507700))) (node (node (node (lf 4630618117) (lf 954868679756480570) (lf 4630618117) (lf 4630618117)) (node (lf 434205) (lf 1103478677137915946) (lf 434205) (lf 434205)) (lf 2023543) (lf 123155771768860)) (node (node (lf 46732801187861) (lf 9150503904843137646664) (lf 46732801187861) (lf 46732801187861)) (node (lf 121509793800333) (lf 828759097586614280) (lf 121509793800333) (lf 121509793800333)) (lf 3293463) (lf 136347495333928)) (node (node (lf 158333969637404) (lf 1103475376321282056) (lf 158333969637404) (lf 158333969637404)) (node (lf 136904298930389) (lf 1949728) (lf 136904298930389) (lf 136904298930389)) (lf 3391859) (lf 1008922876306948140)) (node (node (lf 97318390292645) (lf 134706147541014) (lf 97318390292645) (lf 97318390292645)) (lf 15504007335) (lf 123158725189704) (lf 1117004865827602484))) (node (node (node (lf 145138219294724) (lf 1117002666804314170) (lf 145138219294724) (lf 145138219294724)) (node (lf 12953567416) (lf 138003608895536) (lf 12953567416) (lf 12953567416)) (lf 16577650871) (lf 1008916278163341340)) (node (node (lf 12282159251) (lf 1008926176989364300) (lf 12282159251) (lf 12282159251)) (node (lf 14698586323) (lf 9395503116) (lf 14698586323) (lf 14698586323)) (lf 3162411) (lf 123159664312360)) (node (node (lf 15235113123) (lf 1103463281961631756) (lf 15235113123) (lf 15235113123)) (node (lf 9224371956933029675210) (lf 118758262374436) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3441023) (lf 864791188308672564)) (node (node (lf 1369155863667154984) (lf 138002266538010) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 136354878750920) (lf 954848888546983964) (lf 1026940568519524404))) (node (node (node (lf 1207006484530044932) (lf 1035947767908483130) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 125907840344261) (lf 138002266832958) (lf 125907840344261) (lf 125907840344261)) (lf 25636626550) (lf 9150548916650155622428)) (node (node (lf 118757323341960) (lf 981902374967394390) (lf 118757323341960) (lf 118757323341960)) (node (lf 1531272257522401300) (lf 12349243412) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3350935) (lf 123156845461548)) (node (node (lf 1368103) (lf 1103500665357533196) (lf 1368103) (lf 1368103)) (node (lf 1008928926708973726) (lf 12349472816) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 94567328546860) (lf 125351036928052)) (node (node (lf 1387137825643986964) (lf 16845979680) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1958118) (lf 1008900885000323100) (lf 126450951569460)))) (node (node (node (node (lf 1597579) (lf 1008922876978036790) (lf 1597579) (lf 1597579)) (node (lf 4228341811) (lf 1130500274633703462) (lf 4228341811) (lf 4228341811)) (lf 2023635) (lf 7379517370382741323804)) (node (node (lf 96766755176584) (lf 954868682575216704) (lf 96766755176584) (lf 96766755176584)) (node (lf 13490495625) (lf 81372987424776) (lf 13490495625) (lf 13490495625)) (lf 3195149) (lf 100059182432296)) (node (node (lf 121506572230797) (lf 136354475262072) (lf 121506572230797) (lf 121506572230797)) (node (lf 48934106603593) (lf 7969849208440028119066) (lf 48934106603593) (lf 48934106603593)) (lf 3408231) (lf 94566456180780)) (node (node (lf 1342104577746755618) (lf 1103475377260806166) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 1603336999258325028) (lf 1080963975187660854) (lf 981894675969933364))) (node (node (node (lf 11074084997) (lf 1026926274868150330) (lf 11074084997) (lf 11074084997)) (node (lf 69823350956091) (lf 16845717546) (lf 69823350956091) (lf 69823350956091)) (lf 8121147447) (lf 1080949679992553500)) (node (node (lf 14295408787) (lf 1008923977697640520) (lf 14295408787) (lf 14295408787)) (node (lf 8707854107422429315212) (lf 972878683709308936) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3178785) (lf 109955995090984)) (node (node (lf 2617548835) (lf 138001058430984) (lf 2617548835) (lf 2617548835)) (node (lf 16711885013) (lf 91270471270436) (lf 16711885013) (lf 16711885013)) (lf 3408249) (lf 9150548925446248644652)) (node (node (lf 130304007577765) (lf 1103472078994309146) (lf 130304007577765) (lf 130304007577765)) (lf 16175128805) (lf 125359359058020) (lf 123159530078260))) (node (node (node (lf 145140367032329) (lf 112157300195386) (lf 145140367032329) (lf 145140367032329)) (node (lf 13624713411) (lf 138001864130628) (lf 13624713411) (lf 13624713411)) (lf 206716307161176) (lf 8043699236229295472668)) (node (node (lf 14429905047) (lf 1026943874033811532) (lf 14429905047) (lf 14429905047)) (node (lf 14430134419) (lf 96766418878476) (lf 14430134419) (lf 14430134419)) (lf 3178801) (lf 136354475212840)) (node (node (lf 55528357437477) (lf 1103472078054785036) (lf 55528357437477) (lf 55528357437477)) (node (lf 14832853197) (lf 909820594357616678) (lf 14832853197) (lf 14832853197)) (lf 85770967138332) (lf 123157516566580)) (node (node (lf 132504104607889) (lf 137999715434528) (lf 132504104607889) (lf 132504104607889)) (lf 199018786078762) (lf 1026906483658653724) (lf 1117012562409111604))) (node (node (node (lf 112710479093893) (lf 125359358771258) (lf 112710479093893) (lf 112710479093893)) (node (lf 125907840311429) (lf 16443277380) (lf 125907840311429) (lf 125907840311429)) (lf 3195139) (lf 1080987066341130268)) (node (node (lf 1270046982634954770) (lf 123159664640086) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 9003002018649834406084) (lf 14899380244) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3342673) (lf 1080958476085526572)) (node (node (lf 1324114369164148775) (lf 1103473178103300116) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 123710025212121) (lf 13154844740) (lf 123710025212121) (lf 123710025212121)) (lf 100064618266676) (lf 136347495383092)) (node (node (lf 65424633159703) (lf 1103473179177041956) (lf 65424633159703) (lf 65424633159703)) (lf 16175194289) (lf 819740897712701468) (lf 8456585268))))) (node (node (node (node (node (lf 1161964990027153412) (lf 123157516599350) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 101717107859607) (lf 134702523777060) (lf 101717107859607) (lf 101717107859607)) (lf 811091) (lf 954848888547082268)) (node (node (lf 7527046280383705464964) (lf 15033417786) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8412670170696942895236) (lf 16443441240) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 3482023) (lf 94561490010152)) (node (node (lf 981871590655615114) (lf 1080987070501879898) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1761367) (lf 91269531746326) (lf 1761367) (lf 1761367)) (lf 3359063) (lf 819749698637578284)) (node (node (lf 1035927981061849222) (lf 16442884116) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1859683) (lf 107764890763326) (lf 1859683) (lf 1859683)) (lf 15033491508) (lf 963875879145439284))) (node (node (node (lf 1089541) (lf 1117015865104990262) (lf 1089541) (lf 1089541)) (node (lf 483381) (lf 1103489671985922086) (lf 483381) (lf 483381)) (lf 1859795) (lf 819740901202378780)) (node (node (lf 10134659219) (lf 1080987068757049408) (lf 10134659219) (lf 10134659219)) (node (lf 119860459298954) (lf 90169080578056) (lf 119860459298954) (lf 119860459298954)) (lf 3195157) (lf 116553870114856)) (node (node (lf 120956816359564) (lf 1130484879457419272) (lf 120956816359564) (lf 120956816359564)) (node (lf 14564384981) (lf 11408850976) (lf 14564384981) (lf 14564384981)) (lf 3457387) (lf 864785694911365164)) (node (node (lf 1417261) (lf 1130507970141470742) (lf 1417261) (lf 1417261)) (lf 15369543845) (lf 15033524282) (lf 1117002666804314164))) (node (node (node (lf 11074183301) (lf 918844280247222330) (lf 11074183301) (lf 11074183301)) (node (lf 12886466742) (lf 1103486374122078256) (lf 12886466742) (lf 12886466742)) (lf 7986798647) (lf 864776897476165660)) (node (node (lf 954848892909928580) (lf 1080987069293920328) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1728595) (lf 118756383326216) (lf 1728595) (lf 1728595)) (lf 3162407) (lf 7114014760)) (node (node (lf 11476967587) (lf 138002266390536) (lf 11476967587) (lf 11476967587)) (node (lf 9150593986187843240136) (lf 7969786163542802956324) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3539321) (lf 123156846067756)) (node (node (lf 1062946280693907596) (lf 134702523695130) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 16711999689) (lf 136348770959466) (lf 116556688949300))) (node (node (node (lf 1269899) (lf 116555346772026) (lf 1269899) (lf 1269899)) (node (lf 46734143692867) (lf 138003206307928) (lf 46734143692867) (lf 46734143692867)) (lf 2056411) (lf 1008922875233206300)) (node (node (lf 14563860617) (lf 1026943874570682452) (lf 14563860617) (lf 14563860617)) (node (lf 48933972369429) (lf 118756651761676) (lf 48933972369429) (lf 48933972369429)) (lf 3391797) (lf 94561892728876)) (node (node (lf 88255274414894044026257412) (lf 1130500272888872972) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14832804045) (lf 12349390886) (lf 14832804045) (lf 14832804045)) (lf 1116978478555529244) (lf 105557411708980)) (node (node (lf 3959857203) (lf 138000520839200) (lf 3959857203) (lf 3959857203)) (lf 16175177901) (lf 6715389547731715719196) (lf 131956428636212)))) (node (node (node (node (lf 1335429) (lf 7527136373262611120182) (lf 1335429) (lf 1335429)) (node (lf 9076626847213796245654) (lf 134703731736612) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 2023669) (lf 1026906483658752028)) (node (node (lf 1302673) (lf 136347898544186) (lf 1302673) (lf 1302673)) (node (lf 5973286981) (lf 2056430) (lf 5973286981) (lf 5973286981)) (lf 3178761) (lf 918828887084204072)) (node (node (lf 18143888236565) (lf 8855473103149164445786) (lf 18143888236565) (lf 18143888236565)) (node (lf 1108007568621101266) (lf 107762206408726) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3514795) (lf 954857684640153644)) (node (node (lf 26940786663433) (lf 134706147524628) (lf 26940786663433) (lf 26940786663433)) (node (lf 15504023779) (lf 1949898) (lf 15504023779) (lf 15504023779)) (lf 9329000500) (lf 1035933474257109044))) (node (node (node (lf 4630585349) (lf 1116992771602710582) (lf 4630585349) (lf 4630585349)) (node (lf 532525) (lf 138003608813606) (lf 532525) (lf 532525)) (lf 2040053) (lf 954848888547131420)) (node (node (lf 14161240211) (lf 8855473088855513284672) (lf 14161240211) (lf 14161240211)) (node (lf 5167947789) (lf 7969741112153366380552) (lf 5167947789) (lf 5167947789)) (lf 3211543) (lf 126450682724392)) (node (node (lf 12819095703) (lf 1130493675550572552) (lf 12819095703) (lf 12819095703)) (node (lf 14564384969) (lf 972881979022753824) (lf 14564384969) (lf 14564384969)) (lf 3457393) (lf 7822338316140471222316)) (node (node (lf 3020251173) (lf 138002266505238) (lf 3020251173) (lf 3020251173)) (lf 1612353544697692198) (lf 900825487650652224) (lf 123158993141812))) (node (node (node (lf 1237127) (lf 1026930672914726970) (lf 1237127) (lf 1237127)) (node (lf 35738356162593) (lf 16845766704) (lf 35738356162593) (lf 35738356162593)) (lf 16712130743) (lf 7527172387765978988572)) (node (node (lf 1252047979033059346) (lf 1008922878454431820) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 5839151171) (lf 81373255860236) (lf 5839151171) (lf 5839151171)) (lf 3309863) (lf 1117004865827602472)) (node (node (lf 12013854883) (lf 138003608567816) (lf 12013854883) (lf 12013854883)) (node (lf 190221619183642) (lf 104464611000356) (lf 190221619183642) (lf 190221619183642)) (lf 3359103) (lf 94566456573996)) (node (node (lf 62125695672361) (lf 1103489671180615706) (lf 62125695672361) (lf 62125695672361)) (lf 16712081609) (lf 864776894657396764) (lf 117654858416180))) (node (node (node (lf 42334217805837) (lf 981902372551442490) (lf 42334217805837) (lf 42334217805837)) (node (lf 55531042086981) (lf 16846274744) (lf 55531042086981) (lf 55531042086981)) (lf 2007261) (lf 9150539909450900865052)) (node (node (lf 14564139157) (lf 8855464092651374805076) (lf 14564139157) (lf 14564139157)) (node (lf 1531272257522515988) (lf 90169885884436) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3408183) (lf 954857684640104492)) (node (node (lf 125355869642914) (lf 16442818572) (lf 125355869642914) (lf 125355869642914)) (node (lf 123710025195679) (lf 118758396592166) (lf 123710025195679) (lf 123710025195679)) (lf 9060171816) (lf 117653516009524)) (node (node (lf 100067571941522) (lf 134703328296992) (lf 100067571941522) (lf 100067571941522)) (lf 16108085478) (lf 7527046286976412385308) (lf 1080989262411497524)))) (node (node (node (node (lf 1597575) (lf 9150449851752004452406) (lf 1597575) (lf 1597575)) (node (lf 16711622839) (lf 138004682539044) (lf 16711622839) (lf 16711622839)) (lf 2007219) (lf 1116978477548339228)) (node (node (lf 9731940489) (lf 918839885556187200) (lf 9731940489) (lf 9731940489)) (node (lf 1477229061188648968) (lf 134706148081752) (lf 1477229061188648968) (lf 1477229061188648968)) (lf 3293449) (lf 1026915279751708712)) (node (node (lf 1946378261) (lf 126458870612070) (lf 1946378261) (lf 1946378261)) (node (lf 1108007568621101206) (lf 10335027226) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3457381) (lf 94565114003500)) (node (node (lf 1333091880732491784) (lf 1103472078725873686) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 1876069) (lf 123157517230134) (lf 918844280247222324))) (node (node (node (lf 4630683653) (lf 963875879145439290) (lf 4630683653) (lf 4630683653)) (node (lf 368669) (lf 1130500274902138922) (lf 368669) (lf 368669)) (lf 8523817079) (lf 1026906483658801180)) (node (node (lf 46732801122309) (lf 1008922878185996360) (lf 46732801122309) (lf 46732801122309)) (node (lf 130305886822541) (lf 96766150443016) (lf 130305886822541) (lf 130305886822541)) (lf 3326231) (lf 8456142888)) (node (node (lf 19327623196) (lf 1103478674856214536) (lf 19327623196) (lf 19327623196)) (node (lf 15101272277) (lf 130856379940896) (lf 15101272277) (lf 15101272277)) (lf 3424627) (lf 8486457131592242069548)) (node (node (lf 97318390292621) (lf 138004682424342) (lf 97318390292621) (lf 97318390292621)) (lf 16577847527) (lf 1117004867103031372) (lf 112158642372660))) (node (node (node (lf 145140366778372) (lf 109959619084346) (lf 145140366778372) (lf 145140366778372)) (node (lf 12953567408) (lf 138004682637360) (lf 12953567408) (lf 12953567408)) (lf 2039929) (lf 8486403079600620503068)) (node (node (lf 14429642899) (lf 981896876067078220) (lf 14429642899) (lf 14429642899)) (node (lf 14295916739) (lf 91268860657676) (lf 14295916739) (lf 14295916739)) (lf 3195179) (lf 1117010363385823272)) (node (node (lf 8338730055520019054755) (lf 1103464381473275916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9224362949183415074970) (lf 972888581193007140) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3473791) (lf 900819985864507444)) (node (node (lf 106114751766673) (lf 1103500666297057306) (lf 106114751766673) (lf 106114751766673)) (lf 136355549855944) (lf 963856087935942684) (lf 1035947767908483124))) (node (node (node (lf 95118293082253) (lf 1080983764853276730) (lf 95118293082253) (lf 95118293082253)) (node (lf 125908377215173) (lf 1103500668712976446) (lf 125908377215173) (lf 125908377215173)) (lf 210015244697662) (lf 1026943870812586012)) (node (node (lf 118759605059732) (lf 1026943874704900182) (lf 118759605059732) (lf 118759605059732)) (node (lf 121510330785989) (lf 7969849205141493235732) (lf 121510330785989) (lf 121510330785989)) (lf 3457353) (lf 1026915279751774252)) (node (node (lf 56628540153895) (lf 134705073717260) (lf 56628540153895) (lf 56628540153895)) (node (lf 123160269373598) (lf 972878686393663536) (lf 123160269373598) (lf 123160269373598)) (lf 819749699241558060) (lf 126450682773556)) (node (node (lf 1499191) (lf 134704670638112) (lf 1499191) (lf 1499191)) (lf 1974385) (lf 8412490002516081475612) (lf 126452293746740)))) (node (node (node (node (lf 1335443) (lf 963870384271835190) (lf 1335443) (lf 1335443)) (node (lf 4228341803) (lf 134702523793446) (lf 4228341803) (lf 4228341803)) (lf 2023603) (lf 7527091322972686172188)) (node (node (lf 1204243) (lf 1008923977160769600) (lf 1204243) (lf 1204243)) (node (lf 14564270217) (lf 82472499068936) (lf 14564270217) (lf 14564270217)) (lf 3244301) (lf 3892740136)) (node (node (lf 121506572181645) (lf 1117019159881777254) (lf 121506572181645) (lf 121506572181645)) (node (lf 66526426882133) (lf 107762474844186) (lf 66526426882133) (lf 66526426882133)) (lf 3424615) (lf 7822284272944942678060)) (node (node (lf 1342130966025822242) (lf 1130496975025029142) (lf 1342130966025822242) (lf 1342130966025822242)) (lf 1603336999258325028) (lf 1116992772206690358) (lf 123158724673588))) (node (node (node (lf 13221568645) (lf 1035933474257109050) (lf 13221568645) (lf 13221568645)) (node (lf 69823350956087) (lf 138002266669098) (lf 69823350956087) (lf 69823350956087)) (lf 8523800679) (lf 1116978477548388380)) (node (node (lf 117108525670547) (lf 1008926176720928840) (lf 117108525670547) (lf 117108525670547)) (node (lf 1062970472097415308) (lf 122058139828232) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3211553) (lf 119852807700520)) (node (node (lf 2885984291) (lf 1103486371437723656) (lf 2885984291) (lf 2885984291)) (node (lf 136904298930377) (lf 7969741127546529169444) (lf 136904298930377) (lf 136904298930377)) (lf 3424633) (lf 1008926174841880620)) (node (node (lf 130304007577741) (lf 1130493676758532122) (lf 130304007577741) (lf 130304007577741)) (lf 16711999717) (lf 126458870685798) (lf 1035944469373550644))) (node (node (node (lf 13490004101) (lf 112158642372666) (lf 13490004101) (lf 13490004101)) (node (lf 14161584323) (lf 2007224) (lf 14161584323) (lf 14161584323)) (lf 25233924184) (lf 1008918477186629660)) (node (node (lf 7896026205551422750854) (lf 1117015866581385292) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 14698569923) (lf 12349177868) (lf 14698569923) (lf 14698569923)) (lf 3211569) (lf 1117018059967332392)) (node (node (lf 55528894308389) (lf 1103473177566429196) (lf 55528894308389) (lf 55528894308389)) (node (lf 14832853149) (lf 7969759143044550311974) (lf 14832853149) (lf 14832853149)) (lf 85771235573788) (lf 1026920777309929524)) (node (node (lf 105564995944592) (lf 134701314785312) (lf 105564995944592) (lf 105564995944592)) (lf 199018786078762) (lf 85769020833820) (lf 119855223881780))) (node (node (node (lf 112711552835717) (lf 126458870415418) (lf 112711552835717) (lf 112711552835717)) (node (lf 125908377182341) (lf 16845930564) (lf 125908377182341) (lf 125908377182341)) (lf 3227907) (lf 1117015863360159772)) (node (node (lf 1270064574820999186) (lf 8855464093750886432854) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 9003002018649834406036) (lf 15973122068) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3375445) (lf 1116987273641361452)) (node (node (lf 1324114369164140578) (lf 1130494775867523092) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 123709958095064) (lf 14497022040) (lf 123709958095064) (lf 123709958095064)) (lf 9060171828) (lf 8456192052)) (node (node (lf 11437512784544503578662) (lf 1130494776941264932) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 16175177905) (lf 85765799706652) (lf 1117024657037197364))))))
set_option maxRecDepth 524288 in
private def p17899 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f409989bf145e04cc00181390982130c29c85290926138c01380a500a9009e01380a5831e2952013ca550052009c052810d05810296047809103a607540d383f701060fc44bc4003800607dc0998c2d14d5000e26789e5014a27144e48251000502964f280a5188630cc25684b3021a04442a485290006123c26681a10972094408941a1831a00b402a411392d6302c50440fd94e603f408989e5137e0244000818d094206844b080a5188630cc258810d022214e400184f304ae090c1118963181628024b0c4cf011e27144b381e08943044c07e89e5137e133c25089c5000607641f889d8894300040c68c43096214e400184f304ae076412183f104462812089c0fd099e26fc4e08a25014a310c2508c3309622584086810f0a7225fc2798bdf13fe2864111824281fb133c52289c1144a044c07e49ff834e315c0dc8a1d13fe064401681d300aa288660784e081fb12844b084cf138226fc048813501fa130c11185291432138c0d281a118ae051c0d38a1d13fe06440e944a1899e27044df8091022204d407e84c3044614a450c84a10342069c014807081fb029407e49bf849a26fc0fb8247148a288252bc2ab14e929160fd8a72944309344df81f7048e133c4e08a25014a08ec11f8a21148a043407e4a45899e27042358641021e25fc4438a3381de0e124dfc24d000628bc0998a25049e28cc50e4003899e023c4f28003138a078c4b3c3fd13b1000e4f289bf188612b425985490a52123c266800312ce12e4014818d00a927960c780008007310c2598529095a152424d89bf13ca000c0004a1787560fd2001c08f031a077c0d38a17012204ec00181a512c604440384a17899a05fc1d583f5140b29146278a1693cb310c259852909b21334047814102fe0eac0ef83f5034e06745028223026629ea4dfc08f137e310c2598529099a00040c7818d0972078c61a83fd142d12e625c814102fe0eac1fa8a56937f0004267818f031a26fc4e2450d805e015a267c12d151512d60488be302f230244cf400581222f8c0bc8c0913c90006000850d099e05e4002800317e1000624b84b50001316e086813693bb279462789dc949304640394a37949207ec4d04a05828213340bf83ab07ea2a6225cca05097228da627c147189d31660a381c698af01940db81a0946728cc62ac3fd07e118ae113862a98a7010c0dc814702d9300e0348c0298a302640ef4c4f80d206d40d14c4d982204d2625c047184131260388c4780ae3116607849e988702940654c418446067261fc7a9044e215a61ec87b044e1f7a61dc12b049130e616582ec97a32f4405481269863019c2358467001a011c0218c308e2f089c38b4c3788d206940e44841844e08b442048b1844a22c2619c1350196139426044db88d6119c61944a389b6143425149bf937e30d604c81bb03bd30ce1c283728c77089c31d4c0b80ca02640dd8c0a89a714c42694c31824e0422617c21904a912262448504985b0944123450b8a9a142a29fc5410a7d30ae0b989c88a03153428046c78d8e089c3584c298256092a0b9c12902e5309e03384670152046c0844c2581521202611c3b907e930860a2816c983f089c2f44bdf811e02445ef4c1d84561c7260dc219042e091a60cc717044e1bea60bc2270e01305629c84ca9827062c0c7892e98231304607c539092530360c7802b00a912762a5849c97d710345f585109817010c04144d78a96135a604c13b0349301e0a0817a82e7019c0b9400180aa000406544df80e2074c24e854b09bd139629c84b0890b12142724c058a9212b2601c14d034930060af88f697db2fb42634bff878205c25fec549098d2fee109825888f711ec25644bb8a9612ea5fcc46917ef071c0e584b980d2051c0d240fd81fa11ec25c4bf588ce041e0338106897b0924241c08f03bd11ee23d84bd026d12060958bd08583063c09a84c109861204241849309c6017416081d497e705e4259852909992fc6065805517df12b45f6c549091d129e2a584a697d715442994be980d206825f3c06b05552f862a985238a9a148a0b9c46717c105be0b7800f02e52f960338be097c705040bc4be1815a042a5efc04101052f76047824a97b701440a2818297af01345eb4bd980a205140c2452f8aae0fe4243c4870a5d2f5e03180f1011e026c12c8248875b0e341d64bd5886e2f2423b4bd3813607825e8c467172b019c085448d871a10e422d853b091a146c1d6454f886e2e52278c43708b5122e2a7848d0a76116a0a8c48b09e1053e0a7815108592eb61b58bac891312242a24bcf977a2f265e4854e979b03741074479886e11e25e5c53d09cf15342734bc9891a14ec22e4bc7888a0c225e2c44f085e08542324bc38e2a089c37b4bc1886e11725dfc14b00492ef6221847889db15442764bbb8186048a166c2cd06992ee621982d3064e0da406182fe976f17dc11a86f68a6f14dc2064bb586ca04925d9c309176313fc283c5510a0d2ebe0ee8094975b01e40924bab863a2ea616482ec974f00340108282974b131c2a484dc974714a4259414b8292052c2164ba186c60afa5cfc3d907a6112c2324b9d809a026c0314317809a0a740314311862e10741884b9b86d611ca5ccc45b07362e5e29e85138a9a144a5cac45b08ee14ec5c9c5510a9d23e6474831f11f10b6616b82d90049) (ReplayFast.packedGroup 6 0x113c2268435081e10643b787530ece08fc117823108ee1b9c2ff8553018614043b682c90ee60bcc1b2847307da0fac3b5826f0ee92736422822d0efd27263bf82330e3926be3b9852f84661c4a230c9c9043209542278259049604cc4d7812f011e073411c80c1137e10d423080f900c60f3c443852f110527264df89c9046a271631a8219089e27124e4c219137e113c3b989c584aa092c0998461070527061b08384937f26fc10c82270456113c4e0860d068609541258133070527064df82190452089c227843504aa096411c81cd049604cc4d786f503b21fac3f3852f8a5e11da4dfc22704560894300878b13770d0c4d649b787120e6a4d9c3890a260e6a4d7c34306ca0dfa4d6c3650709269e10c825504b2075c125812b025e048407b80f300f60d1403149a186c20bf24cfc41908e5266e10c8464932b0e6428785248517119c2394281850200441454991808a0acc12e8282931714f45e0497f8a02144c1cc840705d925e6164850105d925ce21884728633037422a831892d709dc182496784f60ea24b1c45501ba083222ec53d08b925861c983910049254e06182fe929f076412b494b81de048a4a3c1d9080125161c583de869f0b2c1a7494186d62eb404a8065024912fe09a84bf00e124f602280849273011c0b84933806224bc24dc4ad180a126a497c11900e1249e21881708aa30d94093431786820e0a0cfc09b028300fc18b40758282067a01ac035055e01d22a6c29f00c5152e1b484728a930dac04344b183f62fcc2584179827a06845f681788a8300a414882af00ae3114039453983c2021c1f28b9a8a6f04cc04a44bf893a12fa29ac42f08e514ce00a816c8a630e9c14344a3821e00ac25a419f80e2128c0cf426184c2097c216452997de310a293c3690249137e01981b109bd1486165826905d9147e023816c8a37150429b45158a82147a287c5410a2913ee2a684fa800f14e400344a98a7212a2282c50f0a0913e628784f88a2f14c429344fd8a62148227bc53109ed13d62988516881b154420644f38aa2146a262c4f509f9130e29484c288fb152c23e447f8a961312206c5330819001e23f800688fb11f4003408980ca0222043c065010d060e0288182854b01ac15242a980d60aa20c3c051030d06160288184831301440c441a380d2068a17fc43305fd0d5e233835686ab119c1aa40df809e037a042c0650109020e0328082875310c41d4430588660c12180c43306010bf621982fc860710cc1814063809a018a232c42f08c9041603381048207019c081410980ce04220d2c0690349138e01e8b9c89bb000c4a944db8006253a26cc003129513560018944899f000c4a044cd800624e2265c0031265131e001892e8973000c49344b5989a0152259c3ed038912c60fd8c4283570ddc1bc82db06ad00165318a7503560014001894714a227d4075824f01e212ac0b989af131602844fa8bf5021a04d426085390962033418384db152112b605080ca835700140d584ab825a2a42250c0210511124e001893c8557051402884ac827305140b8410b81ba0c52002c9d514ea2a4c09c810b0556000c4a383f107ea023c049825713ea001401c83c500c50aae235846705562a42002ca3f14a211a400242ab86ee0dec0bfc32b070904461a083848217315454940fd8006251a02cc5290955000e07e80590006092c10282490926096400182aa80b32a3c07e811101fa016400184250832092412582511856083a07ec0590006119c07e89cd00ce042c0108a5681fb03f42508059149e274c515817302fe26b2256c3b90309128662a8a8e855711ac23382aa892701644e942c183f6032a155c06717ea042c00980a9054f025404c8126827304e454241ab88ce2a2c1bb81ab1509090e0348094844701ac15341ad83b6025202cc0fd151e016462a8a730223000c124824b07e20fd412681f707ee0eac5278a2b031e04420cec46717cd01660ce8223150a03f403584670556097453f8a2b151e3154527818f028200bc1488058835701ac23382ab04ba005c1538469012a02645d0419d950a04e451e416382c608b40e9417f831e00060fd800082fb00a403a405980b2123c2a484d503560672002c973038e06b4002413980d2069401184670555044e01680568007000c07ecc23151d009e1f88a8e800b093c1118708800700145178027000a024400189f90272315452a824f022604ec0a080fc8273009c002818f18aa295207ec1a51485000e001812f000a29e2013c0051531000e00189b3000b000c098899b000a063c0134005800604c409989a7132a00141278027804e2682002c0030262266c07e800502f60eac1fa89b681fb024409d8141034a267a002c003026204cc4d384cf1322266c00284c70a92137407e8a3703aa0fdc1f889b681fb04c4001802798aa26da002c09108ce12d4265853909e6090c111899f034a008c15589ae8007000c013800501fa07ec09c8000822304440be4139899e26ec0c6818f03f6279c4ee81410446090c2798539099605fc50b89fa82270fd41f883ab07ee05ec088cba503a903f6001811113f10016001800501fa044609989ec81fb000c4fc40a58a9a14d42064005849a009c00184cf137607ec0478c43096614a426684d9000a063c0c689e713ba077c0a08223034e0672013c9e10007)) (q (ReplayFast.packedGroup 6 0x139405c84ad0592099c0fc81fd061214240528143000d0bc60268597158e0c1c00180b3051a024c56482f106ea0d1c2e182d506b610ec181826308b213e414b459786420bc42e145078a86117a244c2b5156d0bee2838472850b12241764155852229f2001c155050a000c2cb8295051a0a4417d8b8882f306340bc45a9839a063c2d9459780060a140aa828d009a2b1c1478ac505f70e1400b800905f616561b182828b0f0f9c2394507802e00242198431050d12e604681e28007000c25c815485a3089c2d4400380060a140aa828d002e0024168837d01de0cdc2cb82870b1625ca168c0ef17010a1617885c302aa013414282d10b720c8c2838ac705222e22283c04d01de16d225cc04d01de2aea142c15505a20bc42e1804d002a16e419184b9050a0b3a25cc28d00a203bc5b38531167215ca168c1550186159411a8586850b2b1c57c8b3d05090b3e028859516dd0a1614a8b5482ab0a34028804d002e00245788a9d0b8a0b3c0aa8285074e0b420aac04d153a2bd414a8afb08c60b3c2e182910b8a014457884b90b8209ec2dd81550b7912e60268a9d0b8a0144578828d0a620b4659e8aee859f013454e829515f617144c38afd09720a344fc41558876116429e853b0a26141c0aa8309073a0b3c168802d027a26fc0d04b3d831a15ca4fcc37d066e27e22a2c40d0a7513e627c854487ff0ffc2394b1787b20f5c1c783a887ff02341ff83d907d6078257cc3a712712b4e2c882350acd14c600b80090a612b2e027804d016603ca55bc2b708e5045655b8b17022a2b5255bc119021e2b4a4fcc58b08e51706027804d064e03d22d8c43708e915c61f68081057d13fe1ad847285e315c417884ff03a30a34231804d002e002419e81d1079227e20e8c5730b6202342e081e303a22dd24fcc2870b6b165c55d44ff85e215c41a28b4085e308642b8833d0ae20d142da84ff077e2adc0598571066227e42dc857106360bc24fcc29113f12ae61c483988b7f076412c42f18b7616fc1648bc717620bc227fc571156e0d14059831b0b6a16e42de833104da16ec16482f10a0613fc27a850702aa0e6255bc04f009a03ca4fcc04d157517162e2829115f117160268a9c8b47161411385a28b2f0a445be458b802e00241d282868ae3162c55b89f90432085c2b88051001200542e28b6f0b2e06340b88b548b8b0234028804d00120054557859702e22aa40c58ab903c60f0c2e24ab78b1601440268009002a2b2c5b88573031a2e145ac82170b2e05c22c5c5730b1608644fc8b808b17162c227821708c9162e59e8ab7078e162a55bcb3d085e02340268017001200542cb817116820a5414784d5158a2a9c143828503160d9c55b81e307fe11ca2cbc3bf0b2d2cf62ca85b5011a002400a83cd079e05c40f185b2936f07944db45b380a201345568b3d03222d8a2cac051009a0a54556458b8b16165411685b28b2b05dc11685948b8b162c0af859902ee17122c5c57d02ee162a5cbc18b031a2ae25b9c093009e0de45b98376936f0e244db844717d5165e2cb81770b7d2dce16d831493f3024c4fc837896bb0da41b582828ae315c4116856c96970d7c23945a58b4a089c2c345a1844e16825a1c18f031a2d0a5a0c5af045a161259cc04d157606345a54b098022005c00e802305b20c0254cc2b315270974154435186a22e52548c09700c52a3e1b18380951704942a880a9172929fe109825494f7013c02680f494f314f4289839885af0b5c1424a75881207d2539c38b0731298e1b2838094af09ac1cc4405880a13d41cd84030812116c5e581f4880b13a42a181f5080a116a52ac3db17c211d2528c3ef151d293e136897e948b04940918041010d26561c5899507b516061c683da89430034250450f8a1e14b22bcc33d08c915d62ba85810af1290e0ae83a0865b0cb44fc4575845215d251fc36b05750c4e19783128aeb089c2ba4a3d80ca002c034801b02e2072251bc06500d2071c0e183eb0a8d149e03280670a4d16061198580945f10f422d4a2b88a20c52512c2410a9d28760358065057528660ae8a1787160e6a502cb41160a07ec59c49ff80d6019c1ad89fe9403066c5b98b0903f62d724ffc2d506ad162649381c88abf07242a3c00b003605c20a8c45b02a2151a2acc5890abe08ac113855893cf00a402b8c4502f916262af85a7044e16222d3c06500ce2ed22afc9e70abe0194033812506ca169a4fdc06500ce04824fcc44d08c927d604581e093db1134198846493cf08d42c049e5829a06124f0c045010d055620184070611054e0a9815508592776095810293b310fc23b49d587162e624e9c3a1139b2e5c22d49c587f2121c2a149bf88fa124206fc3a702e102261d483e907d60222056c129015a037a4d3c241179d11861b58081024d04be2278461137e08941158227045227144e6812f0c1a269c37a49cd844e08ac112844f089a112c21a841d0f1e1e1c30087550f160d9412081e906860bfc3c28bbd05921e442a9838d014927163ca8701134e18624dfc9c5089e11844df8773025f08641a180f704aa04bc12549c5937e11842278235139a269c4e249cd846608d44d789bb0bd126fe4df822d0ee626fc1168231137617fa4dfc83b13a61d9a230c9bf08c22734116883b137e11844e6822d13a708d44dd8628939b26fc23089cd0166) (ReplayFast.packedGroup 6 0x8dc30743b3876605dc35848f7871210e45cc440d83ca111c20648c7845a183a2f5c2330bd518062f2822f0c01222e27a8a7290d710e422d4851863e23da422c231108917c611985f08e3f08cc38f45f7846617da422c2370dd120e61d483cb050520d60e681c4906325fc4c547898426094a2e7c15f0b9d19c61378ba88c570c7c338408d859602322d9c4510775110622082350c5516a62d985a888c7118c116822710611e0611388508b5f00042d74765844a1dca325c2250eed191e3b982250f1518ee113886a8c5f089c41d4615844e210a309c227108917761168227107117163b882250f11170e0f281f4856f037415b45c18456182a046c38d087202322a4c38d087e15222dec5050a3116ee0d2802317cd16e619188c68b6708d4116864a8b53185c11887928b2f14f422d45958a7a117a2c5c43f08e914e61c582c0894f129c29c4589863a1f2a2c2c2390a9d15ce4bf853c8ae300440b8456783ae072a2b2c565044e08b441a45658eda08943c24563844a1dfa2a4c54907c30e341f044ab84da2eaa242c4ab090909f613e856182d60ea22a4c51b0a49151613e82be8a7f00042c244a9886e2e6223dc4a908f50a6e07b829b01e514e630982310f2114ce3bd822b0c2914c627c850f846a089c31a44f98ee61346115860c896b12d425cc227046a18ba25ac60704561db2255c2350c7512a61168235044e18a2253c22d046a191a252c437087a1d9224bc7750456183a23dc47b046208942ff448984362992242c7790456184a23dc60104561d9a231c781044a1da2220c60304561da21ffc31108e50fee1b28a8a86fb110c4d3437788da16221bac031125d00a60148c4886bb00c4524435b86d615c21a8c2190af1042611f8bbc820f119c0848021020e2f9c2554311809a1352057c12d015d04161da8104861300e454842fb843227b217cc0c306050bc61998384859f14fc22d42c182be0e6a15bc32f06210ad628984d0851f007c0068170850b2fbc02b4267807a3082132c13306ed07f602380c683f3111421d8441123d074e1d0850f07f102be057835083a317bc2fb826f0be106a63f882271115015621b805482cb11ec621414f877206220a1c143029e17940af85f6829f056c0ae860e828717242ee81610b9504561b28586820b106c2098421084e040e0a7818481730114041409388720e2453c845a811b151422d4073811a00242a4808280e30dac093405987f60fc202acbc908e9001e0188119097d000e20e842b04210006003800300a2000459280551656016403881bf00e606ec591818d011a002404289f1009a135423983650ae501ce03881bf13e2013426a8473056a024a038c9f1009a135404680090a72020a02cc04f160602840288b2500560a3400b800915aa0164081849f00e201cc0d382ad02862c8c0d0813d092211f4253826501722cc41728282820701640278b0301420144592802b051a303c25481a101722c8c172853101270a4459840598126004c086810280ab000c00080070126004c02a810d00b2040e081811480b3000c003800100aa04340288b25181a125c242818f011a002404181a70462074a02ac04f160602840288b25181a124423f84a7005602e41728051164a063c1468017001200541488b310a620a1c5918397027a05940d381a903462c9a000c00100b2001c001802b051a01440278291026e130460784a900aa07e40e88c0d160e04145b641d1809e2de458581058a62028417280b880b307f40038295052204140008003005602cc146808d002e002414780a100b2094409b84c103be12a42728461017212b417281f70506086c5c4834303a10166082800705220a14001828d052a0a3c0508001005602cc133824d056e0b941b480b9024e129402c8c35180a125416081a1169d0ade1468003000e00041488105050a0a5414780a104ce0934059808d002e002425c81df07fa11841418b8c850b013426a828d00a2005c00482cf14520a145b6428f809a13540278017001226ac5878b13050b118c5ae83fe84cf00ac6198135096a07ec260818d170e12a45a780b905ca14c2082c001000602cc027804d01ea0c6c00382910aca0cdc19583430ac2158c2b382c908760a1422c4001800604640868007011a013c004829100022b44587808505662c42000c013021a024c00180070522099c0828119051a0234028800900020b3c56b8b6d010a0adc028804d09aa0bc451484728003000c049810d0026001c1488267020a0a5408c804d09aa0a341478adf15ca25bc573846305e20ffc56e818f0002277457142f1802e00241ae82f905050a3e003828f011a0024042808307da024c009810506ba013426a82b302aa11ca147c08d0012021404183ed0126004c082835d009a135414682fb0571099e087810d009a1354046800913a2045458f8489010907f6565800283f316a42d9818d1689050e0048532800f01340278a9f0006001c55180a1019a13942608137021a01340278a9f0142033427284c10126004c09b8103021e2a8201bc4550421001e026828d05e2001c563828f158a0e1400b800906c21652003c31b009a0bc419b800706fa2b22003c003009a2a8c4a184d5051a023400484730b162b14003810d02322a6c04283ed0105001e0018037009a013c54f80a100a22ab409b84c10952))) (q (q (ReplayFast.packedGroup 6 0x5241f1810d0ac60ef43ef835f06ca0dac08f811d00e60114141802303460f8c40589e080e70f8c1de8309075210a41c88393034601cc12a810501f60d1c5a080f301b6092a0d1c1d9034a0712039c2a90612019403981a3035e094431741f18426092a0d7c38704ae0ff4082824d042606bc07a831b103a1d3c0f8854f04391d3e046874f0ea1023641684590a7a140442b8229011907c60f8821d8e8a1b740ad87e883e320b4278853d03de269c16580a503e208743b9481d903a128c5a8481d95da2c645908b05140a028c61944a3843e26ba0d7c213049a0324074890b035e232c46484a3103a08cc3a2481d919620b4278881d0a76079456544a390f6209c1208884835f24840d78b1d15862dac59784a315ed248658d8ab116be2ca457984a3831a128a0d7c921035e087c373492183e62c02485cb57117a036c5d7487b903a090429747df87c60c24218847308420ea44c880fc8ac70c241f184310ac60d94588849314661f7a2b1c30907c610c42b1811f023611cc2498419084603bc56a84d90f530c5445e4563877a052418487df06d6158c1f183f5128d1d062808857044e1d043e387a904d21eda42bc86d10f6215c290885e91232c943f4456387c6158a3efc04307c610c423984670fbe05b4040880d844603f23efc1230903008c00f84810c27067400245638086203217cc613045a158a16cc2d905f11e4e1b48bba8ecb0da455041e9957a2ddc0c78b6882931f7c1b2814906360e120a4c7df03d20f8c21881490752108458841498fbe1d941de830907c610c4021816d003e05241b28b11092613643c9821a911f06145a04843823603ea417c43106ad205e447823b105d2036043880b813218ba3efc7210ecb07a41de83e308621d945888421075206ec317410186be04021abc467169504061708101054a0d5a3c9c419129603a42408bd904211d96185822d0ec91e2e2a7822d165907a61de81e88e9f20bc4478a0112411d36229828b0859098640682608e831f1c61c87de85ff0bfc5528b43167507be3de822710c507a60f78c511015023638e87510e9e1cec3a0874d0e0e07a4046428b83d60a2a317c3f508010c661138712861b086c06a80f485ff0bfc3c9428b83da00920f7c08107c610c40f7899104ba0da414582a8861718bc3c542619086090440b425f81fa11ca0f7c3e3086207bc1b480c308e6001461d812283df0f8c1fa8309086203f45888473023e0d7c235804501020a0c18481ef068e22f41b98b9083df098c485830d04be008c5d38319061607bc130430d861a224402a88a8861b0c3442a490b9196242a0f7c1ef01ba03d418d890b1672242c02a8855844a2212405c3f507c61002186c4f10a9e14ec11e823f1726162c405430b86160c3407a46bb910e089c3f542ff8322062c55540bf86d20b6401280bf05fd1a863508225045a1a7a350c6bb0d411e9e42a82270f4d232e48e88cb11d92d3e448822d11912d1631d87c4968311545e64b3d967a21b2485c90b08be2472485c53d0a02242c61c88ec965b08f43b9489b86320d1a448c8a911360c8c44848cb8646232a55acb7b16ee093c596479396c22d0c55a46158c2a08b4112877c8c2b18543c94a3f810228fa406c23f047a203259ec2270f8d184e30987949673122c4544b3186ca14d2595c369024d2c9e0f381e5100d15be113856e964b089c4424b238dba05dc48a4901887224023fbc45b09e21fda35dc2270d752c7e3cf87af05861f9a44cc22d11312c461b28472802f002400b804d05120a82587c38b14ad0f7e0cc83de96170e2c1ed49c5938a2f0245ac26f11692c1e5198258960708cc3db4afd8686266a45ac26d11692be61358a4295e32ebc12c48fd863e23f2346c22d04661a324eec38b13b9141e283839a95df098c296469b8d6e08cc34d451b84661f1a221c1e50886146a4f6c3e5057d141e27a8506934f27b43e9407d80fa01c2390c721134d262e0b0898a8d27057c3494ae58e9608cc3f94a79931608cc53c498b93161c02571c36b153d065e15a819695bb0e3456bc447075f05dc1d74ad581c6048a568c02305c52b2e27682008f0b09b43cb471f8e3e1e124dfc5bd074116c62218474891710dc24585b092c7084c4b1403781ba00da484c00f00460a0a392c725137d15161b583e900fa151247dc1e5087a07fa3fbc4390fed23ae48482cb11d523263f4879f06461ef240ec81d064620622d7c30901e514fe2d7853e917b23ec45e88c891f7238c4758321116d22f618f8323117916be11685ae9193232418e88fa905b10dc21e843910592b1e350822f0d0d2b1604c81e09577049c04b80f48a5b0da4061833b06090b3e167852c956f27142784721846608b43904aad87d22e6a551c0b308092a860618304953f0f9429a4a9d82c2057c34a49bf937e1e4a54dc16102be1a62548c2370c312a2e1b482f88d2705843494a7982ba1ada36dc15b0db5292619d82fe939b149428a83ae908b0f9c4a34601939a29ca2f5c5eb108a18022f5c22d046a17aa2fbc2350bed1c96116872493f3012c14349a7934e1e2a4f6c2330e7d25fe137897e93bb05745cc49d184de222e445850305d91c961198724937f08bc37f49a7845e1bd2393c9a7045a08cc39349a78e0208bc3ca46078dde08dc303498b82be1a6a497c00f0305247e11b85fc8c1f) (ReplayFast.packedGroup 6 0x84c07a80dd0b2d18ee60086d48b2f11bc18d838510590b9e173830e826b24b409a89da85cf0c6c237838505ce0bac218842f104a209c2cb8828861f0c6c05980cd01ea03ec187863b0cca10cc11388048ccb10cc06e87a88c7710cc3dc80dd0eb50c3e2178433061e1f1421e845b0a762e4c3e3847904821db2187c30f085e10cc31d430f83ca0c6c05980cd01ea032421e845b0a8614ec24384ed0406080411c81f701f603d4237840f0866105411a82330cda0c3c0568ad50cc919b621780fb03ee086c12b817501ea156402781310cda20c4219894f0d2205dc39b4831886210bc1e8466d839a104c207843307760ff41fc82a70cd91ea61098898819b20e417587a9063611bc207841510620a7452d838501ca26a418a80cd0f96139405a84c1026d20c618d80b308de0c240938385085e10cc46480b50cfe0c8c41847a9863611bc207842f086610544f489ef01ca0a741c287a8907320e442a485f886200f40b8814702de11b418484e3038d215642a885781ca297a42ac31b081e10cc20a831511c520e618d87f0906f10c421988e70da2057c3de4597886e02342cb4835827a05ea418c8b7016a1952159c2b3051120b6116889e8f9b0ab42504675885e19d2339c4310ce61f3233ac7d1085e10cc47280b50ce9207621886768ce702d433948178d5602d42ed42a788de0a9a3f8c46f07091f7e22982108fbb066441a454b839a043a17ec4330a9509ee1b3827b05f91f4e134883089bf093c26f478b828a24e23afc2d30217115408544ff8866119c27f4169807205a2309c7150dce057c34544e18c26097400244c997520b245d941638992305423f84e102c50c0e1b483028ea311bc091420b828a082c0c1474f8dbe1ad40b086988e8b056c0ae87f08e0b1d143af815b0e091d160af815d0dc91d0622b83d88e33089c38c471f8c46176c0bb8678829b05340c14105820a2f641d442a584ba0a922d6c0dd01f1159e233835f0a6914fe23b82390a7d155e27e8556821f0e2c27a85170e3e0e6a07fc58504ae073455b40a3863e159a046c5130a020e840f982f2805700ac051810f01fe023402b449b89360d72142c4ad00560a122c8c213041d0b4616885908b4316b42c945838e8216842c14741845a08942bf473f86d2254a2aec2350ab91c861b480c3149115ae11a856a8b5b089c2d64135826a304402b42cf859e0fe238fc94502b206640e24567978225e429e453f839a094a13ec3ed04f90af6227821705791436148850c8a4f00f45df44bb83ae025216cc51307410af61a18464850701dc2b341af80ca01ac15e416b81aa083a0b4c097010d023625d849080e704cc124405580e60f8c0d783690e42023429f805500e60a0c38f8169035e149c0b5836905b10e8e1548004850701540d7807306d209cc1f18431074e072c239819f08ce097e15480fc835f01cc0d7836b07c60afc02a8073074606be1f1807300aa2fdc02a8073050606bc38f807304bd06be0d78365011a21544544725902e22ca0d7c07307c606bc1b582bf00aa01cc0d783a3874e0dac1f184310e3e0c2e2b1847284e3088c00241af80aa01cc18581af02d20f8c392825f87c610c4271827104bd06be38f83e3039201a421883a3035e30dc239451f872606ba185c08d06be0d9428f830b06ca1e2a392c1a5038d1c7e1f181c9075216561c981a48a3f232c3a085948507015403983e30506008c1d381488507015403983e30506003c0b5814883f307e448044bf8f7a30e43e94149834a072202ac08d0e4a147c02a831b029201cc1f18431097e2c442b18423134112fe02a808d097e1c7a39ac2250dcd1c7e23183230e3d1cc603180f48e5b0db41bf4727844e217a390c27b057d015602a808d0e4906be1f181ae80ab023402a87268a93089c41b451f811a1c820efc08b03bd09c61f1843108e6119c0ce822304e20afa25fc22d044a08bc373421d88e62f44092414986d20d940a4808d169d05261b2808d06d60da41af8727097e1c92046c07307c610c40468365162204940938149184a253a046c07307c610c4046836908e6147c1f18369029310c423984210ac608741d4408d80e60f8c2188149011a11cc10e851f83b22fe210ec125024e120428f408d829201cc04683e303b2071c0b481a4811b087404641e782562e52046c36b06be0ef404682550472079a046c36b06be084c2a4808d123915261b5835f0a91052603983e30862052423984210752158e1888125024e019c24080a9184a0124002825d0049152644884bf897e26ba2a0c84d0646218a25fcbc10a7a140411487350e621cb4290873e89470aa41c8825d075105261b5835f07c601cc08e83bd0292095411c81e7043b0c6446441e7843a2f5448c88850e8a079c3f4414980e6052446483e3023a0c620f3c8eb122a066c0f38548863308cc18c414980e605241f1811d06be0dac10ec91d08be14f42808857036708a460b4149877a0fd40a441af801e008c41c414980e60934086814916b62cdc5758033036612fa0a4c3e300e604741af810d01e222442a784f1094614f44d3850103de2fa461c8adb0a822aca08fc7dd044e21e2066c0a1019904760ec81ca80e710c41f1807306d211cc2338421023a259c111843107c60da45428472823b10c41f1807306d211cc5dd842306d2046c1d3830280e7)) (q (ReplayFast.packedGroup 6 0x9402280d68343033c0db8a3a826f0764217817d043607dc06781b7002a014c00c843305120a9407a8041021a046c09b89c3133a05944f14137819e014c21781d902fa005410d8289054a03d421980190082046c0fb81a7027e04dc4f58993034226e209bc0cf00a610bc0ec817d002a086c14482a501ea10cc00c8041023604340fb8137134a05944e54137802a04fc0678053085e07640be80f508660064020811b043607dc0d381371362275c0d0c1ad188504de06980cf00a610bc0ec817d01ea10cc00c8041021a086c0fb801508de04dc26084e503410a960fb80e3040e05e44be428983b210bc0be821b03ee0054029846f016603d4103828902f228b20d6c4af09ae31020bec3fd14d9033e00a802d03b2033c02b848f180a05f44b4842f043606b40fb8955054a03a42568956854b06b44aa846f12ea0a2605b8243870a20b20d6c42f043607dc23780ef01c625d44ab81a1870a090a0bec0cf002a00b402b8491093a014c0d389e7006a0ab40be81d9019e069c014810d002a00b402b8491093a00d44f3848f180a0064237842f0866086c0fb81a1035a031c07780e300920e1454089a9048720b406841ad819e069c4f382ad002a00b402b8491093a00d44c282a5131106861568119104a0a944f7417d886210cc52d8a61050209741448049053203ea067c28d07ce00540ac81c903b2069c148829512de033c2188433034205f40a68a8714fa297c0fb8281040e03bc15689ab130e126c4f8417d885e287c516821b01de03a40fb897d133224cc4ef40cf85220a342188433034e124424e817d055a032e1408a7c80830104063402b808a10c421981ac802b0f9c0658015005606ec506402b941a0a343dc8a7c802b032c00c8433034e033c121801513de25b4014810d023207f44c24015836a0ddc237843108660f9c0d3804b05120ab415d801513ce256a00ac431009605c400a8433036a0ddc14482ad0032069c15981fd13ce2554154895917ce0d2401542b388de069c086812500520aa64bb8293825a027a121c43313b6282c4ae8029021a04644bd8049018d033e0658431086606ec5058045019e06b612e82b2819f06ec50740cb83b2069c01780cb019e06ec14880570932283c0dd801907ee131450981ad04460ab416241ad86920d4c4de843300ae00ac24a897b0986010462d80c6819f069c0ec80cb04c60064237843307ce0afc067895d052206d41bb897712e20aa41a4835312b2049401581fd12a9033e0d380b1852200bc05840cb805e276c61a829112b602c66238034814f1abc11386c4813f10c40ed83e7035a090c032855e803310c421781d907ee0a3c41c80b1014e02a400c821b01de07dc04f8a11132e26f462184b71746131424a843108660a543da87cd0589027e2198431013e12840068021050e0a34156883907ee044c24c84c50589027e41c81d9085e006410d81f7016202a405380cb013e273c4d48c431746125414a8112813f07642178019043607dc05880ef014e20e404f846f01960a4c089848f180a0e1441680cf01a70ff44da40cb83b210bc00c821b03ee02c407780a9014e20e44eb8489136214a40894019803202c405380a9138e10c41478a071072007c065813314d1032e4d1840f082e083452c8183143e063409e84b08163006420b841501a602c40ec842f1072014c079821b025a032c23784330702226c00f8019082e105406980b10256103c0ec842f1072014c079821b04220f140c24019802600640d640d78a1a29f2065c0d7107210c4147809f03b22844016830d03ee03544d880cb1746125402b848990720084006843108660a34143829115010c36217848881af103c20a831b061a035c18a430d9072076418d846f070a014c1864879905a02da186c31b08620a3c217887b105a0c345034839801a004c00c801f03b6076441c806307fa0f140c28879035920de43d8a0d105b2244217882d106d2246218842f106e0c7c489815f0db921ee21880b70f9618ec4bd4879881e105c217841501a629b410d80eb042204ac0584855885e086c49d483987fa2542416c31f0fd1209608c89f2902f27945ec81c886ef008c00883768f7311bc21884330502012c15d825d050d1ed6089850d14151ea611e823f100d00fe01f80628eb70d94088474387ce28f239bc23911f51b6e045806500d2078c0e3419b85920c7c177406f833601ac032806900de2b6233aca3702d919ce1f68b9a8cdb0f9c29a4665857e098c4ca45d7818611822cbc3eb12e515861f5827f0ac102160e48099010915d6237817e85cf0b9c3e24559886210bc1ec430f88da01a403281c70ae90b9e13787b4854f006c034800b00ca0ddc2ba40cd8d02057c2f140b7863611bc1c280b7063602cc06680f5054e03743e542a7861e02dc17582a70eba10f421887e10c021f92153c42f016e1fa2100c6ab0fc2057437a40b7816603342cb80b7063603d43a881290ab210bc07d821b009e30a4153825682a316cc1e84135953a1b6c3a140b78b2e0b9c18d80cd061e175c05b87f1016a20740af8816816f02d418d80b7085e1fc433f40b7863602cc07a80db03ca10bc07d821b049a156405b80b5009e03242188323087a0544100823904ae04d425d816e8baf165c173830f016a0bac2eb86750ce610f40af89d28b2f02cc18d80cd01f6) (ReplayFast.packedGroup 6 0xdbc00b42098102083200bc3410796005a000c0010b4508060c88aae828b0d8417841358bee183c37b40e786d20c1206cc4fd15ad03561958382811704d410040458b7223a2003c2ab086a0c245748007008a039c58a4045863600f421a81450306018c5ec8453076a0364047808b008a0134070820901aa03740b882e1004a0efc1bd8b090875039e59a803d086a0c240a2818301b207dc0738aff01d62e0a003c00701d603b45bf4007886a0c240038ae701e22b7a003cb35000e00f421a8309028a060c06c81f715fe039e157849a800f099c0038b1301e22c32003c43509c60c2410580e101ca039c55a8afb15ce001c599443b870622f2157cb8d055e2ba21d2c43b074911f61998361060902f605e8300886b051421a818488a31b4436a831f0db910d601e843485c3119c21682e105be009221ac14517fd0ec618f86d484cf069c133439d807a05c214bc3890a0613d427b84fd073a0a5c0c683b08857085c22785788853010c0b8441f8456089c30b441d91f2246a1ffc38902be0e721dbc2350466307a15cc15d02be1c0205cc2bb01720ae216ec38914ad02ae19780dd01ee0edc00f82dd01560e6c44743f3843603da0e1c06503850ede06e80f70b5a00ec06342d385a62682081c4290205028611a8684813f027c05040df883e105c212842b01bd0ece2998227046a18f21d7c3af0ede08ac30443af846a089c31843a5887a10dc40f40c58586235205ec0bd018a00921cdc45104c1060619d818081a7026c06940cf834e033a193c3270ebd0e061a087f083f3115c0fc411d87ce0472094c12917c90dde026852683470f9c0d1437581862caa0fcc43703f10dbe1b1811086db0a741ad4367867625aa1a9c57308bd0cfe1f382fc859b11241c483ae821304243f24279839a0b3a039c3e703b201cc08e423d80ee02720c0c0c504f20c020abc18102ad0426166823d02121fec57e84a6859b04243fd8435089e112c3b187fd0fea162c2aa8515076508f608489bb0ff5088619b873e82131ff4084858d0b1e13c42a7853d0472142c3bc823d0f22095c11482210df612ec1b8836f0f9e0b343ec431786461482186c44b1335042608487f907020c5c1b187a305861eca162c38915ad0af613786710b7a0e62084c7fd0212122c3fd4109858a11343fe86b107861fd41e487ed07120af457e87630f222b5c2ab8108858b0f0c3e782c5066a1f04164833f0f460c6c3fa8bc70a1214041e484ab0fd90b161e787a3058a0f243f642c58f9e0b143d982d186c60e12162c3c30fea0e242228a570a2213cc1d886b102ee0af43b1416386461f4a019c18b027a06c40198162856b227405a864c85670f2c02a42a9864a0db41c141038206083a149c3a507a507c6113871a80e705bc0b883e718b101461498133024a01cc02883f100ce07c457842a5844e1b2202cc853044e1e92028c133052604940938c2504720a940288379049611545b9831b0b422f541684051852601cc093805107e60ff45834051826601cc028804f076e016420b859104950166149805907fd0a9614980590a690a4e1af836504c90a26137879884f70f9c27f4261865e0c5212dc51309ce29d41cd425386ce2a7a11fc26f073108be15a8a16841b0fb40e5420784ba2f9a102c41d085608320edc581071a27320dac1d904a506b6169827a83430fac1d441978586216a0bec31f0ce105e6207899e82cb08a43b9413f82660de2090c3ed147d016e0958120805f00bc148805a827305345ed81c8826f063c02d40df82a6069206cc14501bd035e026809b0129034e4978062819f0064114822f0ecd028641588ad0476223204fc09f1026090441e409f847e08f4404405f84c21c92020c811048220ea018c2270e1900661168233044e1c2200ac9f1085e076400a81f70436297a00ac01503b2069c01880510142017c42a8929003203cc4928205126612b449f8923095e06dc0dd84d7126a24b409f8c411256027c096894c803302840ec801500be2154494803100320f9c02088170302033c0238926819f00c41f380d2808310cc020811b021a0594495405f8062033c02f81db07ce153401c80d398060722067c03d0089028602f801501ce033a02fca5f006200542378431081e10bc20a81d90436081c02f894901ea1e2c4968385105a0c5403ac63b0f95017e075803103b210bc10d820700ea26342078415062a017a03ac0eb085e0764018821b040a081c02881a700ea26c40508a77095a06dc0dd84af1482284426b813f1882275c1498a9480eb03ac05b830700bf11bc2178433070a22f402f8837008b10c409c4031945201140188074819f03a449d4075809e076400a885501b2027a018c04501c203944c1804503b2038407387f101ca0054532846f039a069c43c8a07186a06d40938969147204641ba803100ea207424f8c1517c6065c50b4045819e01140d380d312de26ac499898681a703ac52f40cf802a250a050c975136224cc4c6404587fa06ec00a846f081e10544a88309053e044418a8a9714da03ac41b4015885e076400a817d043607dc022820507fa05e4518404582fa04dc07480d302fa04dc077804507fa263a022c015034204fc20b840f03b210bc0be821b026e03a4108805103ee033c032802d003210c405084ad095e2e8c23e849504b6015c14683d50302)))) (q (q (q (ReplayFast.packedGroup 6 0x8d4000834b087a116c2a184fd0cd6196c2b483c1058619421a5c34f087a116c29e8235076a150c27e850108620d2c2e9866304662b742f7866107d60e3c1e080870342193c32e82630b710d2e1a782350bce12141a7843d08b608d42a184fd15ba089c31c83c1069e10f41138233046a0ed42f4845b0a7a142c21883eb010e0b0c32982cb06950ed61a782350cbe176c1a7843d08b608d42a184fd0cf62b7433c83c1058619521a7c34f0c1a04241a785db01b208ac1da85f10f5d0d3e084834f0be60364301822b076a08dc1158457162e0fac373434f8bfe042421e85f301b20d3c301c6050c220b0c1e08602869f098c115834f076b0f043bb434f88b6000411b853d0a0210c41a786ed0f2e0fac191808707690d3e22d82370a7a08ac285850108621b9c1f5808705861e74165834f022e0bca2ffc00102121a9c3d580d90f7e0f0416187988a5315b411a8233010e14a22fbc235044e186a2f9c5cb04561a7a294cc390be50ed63d58c390f590e4605e83230ad9060637982370c1500061da82770a520fac0d0842707220e4c000408581b21f8a000c181010a00022efc2350bbd17d648f86e480030cec00045db8bb61aaa1dac52908f612dc2fa83b5077a076412b82390bee10f422d853b09da23ec11a871e8bef08d431143b58bea0ed425b82350cbd0ed62fa84b7076a12dc2fa82c3046a19f22fac4b709f1179e11385cc8bb708d42ed45e58baa17ba294c5f50bce14a42f245f5846614ca2f8c2c30f3d179e25b82350be9176616187ae876f0edc299456d8ada181a2eac237046a1bb22e3c5d9187217521a3c299068d16e61918c38810b01a404245b790fe16ae06c88808af7219443380d9100915a62ea866915ba1882157c2af10cd00262dc800880df171c2b485ab0af601bc2db45cf98722342041c80b010508ee431831f10e1010611d87a90081172618e866e8477221c455823b1051021604281c48b7316e4478826904da23822dcc26b04da234a043c467010d00ee01d8b9c8b4b09ac136872e89c311ac2338469000a13842d241db888e05dc0ed45b1970e0a44560420184022e5c554818f168d08065b28201167d012602482868b4b0afc11145a384da26fc25545a184b2167e12a84d70495039e06180e686cf2ee41b345938b26167c3aa82271005167e11682250ea5167618481ca8b370cec13b83a9084e0c021ccc5130a020e642ccc40705e50b86170808c8b2710f422d859305f10366435838d01b2150a2c9c53b172616c22c8c2470009163e1f5882e8b1b148c585458b88ae160e3ad80548aff0e9c1ad42b388ae0aca2b5c309033e072a296c4c500a90b5e2b587bc844314b43a040e786ca049c03d846104420cdc16b80e686cf0d94061833706ce048c07380ad04fe2aec398457d84c602cc0734371846a173a157c889055e2172080c55d0f1d03561b880d480430084080456388d6158a01cc46b007200ec09343ad888a0eb21efc3df039d15e64ea810880ff01fc02482be8aef13c406385428a7f01e4038452b8a56154c29f83f88ae71f0c11388688adf1a345634333866626b225dc4bb107a089c3c645338a66179411485fe8adb08d42f8456b863e1f2a290c2350a42179a118c231118e190a2afc64b0f1d1576113822d107d156e47e88ec8aaf21444734555846608a43ba454d846a08cc2e4454b8a96172411985ca8a9708d411b8686836706cc4e445498a9208a411386e48a931c0c119875281b7036c1cd45378a1a033e3ba82290ded006600c80cf0e6a1ba2299c2370a5308ac373452784de225a290c233123d139627285158dfa08a43bd450d844e08cc38a45098d2e08cc35644ff81de0952023c043008e049a27bc6f904521dda272c2330e31135e04781e0854b0a9435943b187621b42051cbc10a7a14040518c3911e5131613b852c898715243c344c18c56199a25dc225045a1dd2043c35908e500360068086896f0cdc4e044b18962089c119868a89631a7c1148686895b089c35b44a18d261aa224fc08f06f1126e219846705aa10b224cc841021110a635b822d0d99071e0e28429038d120e00a84828913089c43e41ed844e22320b5c1ed02d508c611882350f1911e6122809488bb02cc18142d3864a0b4a21dc08106d6049221ac1e704ad099e13386bc815f0da411080c3066e0dfc0578122876b08d432a40bd817a08d411b86ea817b180c11985ec8003000405e438380021d321bdc00112c10c4600084ba817f000405f428b80020a2a182c00112810bc60008536812b000404a402580020092170c407047d0abe4bf845c841b057c4db420b841a082a133c2270d45083611482270dd5082e38582330ed1073e1f680810391031e243854b07f1013e1138108809b007c5684017844e1e82004c8bb116a2332000c58300020864000804d0b490006000856d0ade000600480008027062c49840098b4a005c2c180090426004a004c0090b3e031c2ad81cf0b32167c2be804f02be2a8a0e7c3650b3a0c44218847307d615dc0e7820b0782166a063c009018e004c1098582818f08d42be404f868229ea004c34114f600240618ad3145e14ec5c9804f0ad6164a027c479048215742bf40138682004a026c3430027013c02680f880130d044d680130012031c53d414587d60bf200bc145002d082e21c82ce802f) (ReplayFast.packedGroup 6 0x144c34786870d22029e13782e0811b101c046403f807e037c19b89ad014e08cc54840a7866e26b405340df807e000457282b901ee037c521851b04de2c0a07bc7070e661cec21e826f13a5037e27a8543017f116c11984a4817b144c11980bd0741029e60e85fa807f00ec00084f10a7a144c01f80a70aaa08cc521875b017b02f43c287aa817b2be414440a7807e2f0c278853d0eb6029a055c26f0741029e28980a7010a1ca41918a4e814f1bbc395815f0b4a0e82042c26f02c60e840af86ea807f00fc278853d0a2604d41198045948608dc2b6826f0c0900fe278853d0a02144c5db803f0ada0d0403d82350baa01140be83590e5a1bc203dc14303a20e82022c4f10a7a142c11a85d5030209bc1658399022e0d3201fc4f10a7a0e442b68a4f017900ee05783b68003000424582f8803f0ad43ca4001803e0f0400f8001098a0112000c001008a007c3ad80bf01ee0fac01f8239007607342c7808500f6098c08181f908b214f42a1853b0a02121c5c980a680f70fac10983a9020a106c1c9816b0292019403d40a783f203ec61c8ba908ee23d2042c21308620cbc22a80dd010a02ac052403b800203dc1f580450426007c3ad803b038a066406f8c0316820a7414c81f9014e0bfc1d840a788b207a429e86c70a460f8405341038916156a07dc3f90ae503de022801f0eb6028a05fc3cb003d011600f83c1003e01140008213017e0fac1db40bf867609dc218859b0752106c05580e1054100ee1f5803b038902ae21384210205029614e83a8808b05040e68001003e0f2c01081f9059e0eca01fca7f000100ee2ca81a08043084c055401f80420c6c0008457028200ec02a89ad008a0fac0eb8b17007e029413f827301ee01940db80bf003e0512022c021063600ec22b8055135a00040368457008a03fc465406d8426030c1ba816901f5008601d81410002115c02a806d030e0fac0eb8b17007e0084094414580f600940ab83d681ef0fac58b81d7007e03dc1eb41298426030c3c9812901e500861f58b1704e609fc2188467004227fc16a807b07060f5a006c00d07f500160028251092501b622b803b00aa05040e68431030e0fac0eb8b17007e098c48481a3029201b41ab81450d7506961138886828b2f0429e84fb0a0227140a241a387d610c458880870ac62a6407e418788ae00ec02a8141039a13944e281b282a7068c08440f986ca291201dc141000206941c783b703ae068449e803f007603de1f581c900d20e3c0d0845308621584139828b0292126c25180fd01ee054a01dc3b707d606941c781a10282075c49e81870391009e06e8027065600ec07c41a58282115c1db81d907ad061e48481a482af07ac0ab40278656009a0a0cbfb000103de17b8472814b0c6c45e8085842616b2013c0dd01ed000604280010eba089c4034001800210c41b28187004e1524042c0a5010a05020a2c045056214520a0c6c1144a12b2051c319014502960c3800106ca10c4052802787d6009c23940a58962021621e8001010a02942c98141091a0c641f582830946116c29d84ed099a05120a0c00106ce0296042843d000210c41a783eb091a164c2518283014a116c29d84ed099a2c4411384be814b0d3c042814103420e3c05282270af5029621e84590a7a02140f2834f028206841c380a5071e10c41f5848d094600042c982830a7613b42668b110596241406c8902828313dc24680010b260d3c1f58431010a128c141843d08b214ec27684cd16220acc1f580010b260a0c0a082ed05ea0f0446782c3116d0bd622b83d707de0a641678acd03222d6a176c26308b214f4291850107d60bb461c840705ea235c46d89c50fba0f7217ac26308b214f42808c3905ea115c0f9851f07820b0c45f451f87ae0fbc14c8b5a89ef00042c9834f07d610c4042848d09460a0c21e84590a7613b42668b11056610f422c853d03ca13dc13181a1070e0e3c052843d08b2150c27e851f059623a228fc91115ba243a28ac5cf11b113de21e84590a7a14044748c39120d13362108005034208e40a088fb0926304c61684cc897f15041e085b680f70fac1c9837b00f60522246c48d069d08ee113823a891b163c00043b5844e1c421a7c08504660d3c2c980ff03650d3e159871901090ace1598000834708cc38b41878b160002042c1870002164c0d1834f02122c7c1e08084869f0fac14184311622021c21084a30342050407e41a3830e068a1a5c6ed04521daa0d1c593036603fc28a41878002115c29685930a3e068c1de818684031ef43d7879f04d212fa0c3c1090fee150c27b84fd15b9059618d89ac8147059437a400186960004051851f08f6068c2b640a380020d2c28f847b0346061c0518520830f028c1a580010a3e11ec0d185f4814711ec000834b0a3e028c0d185328147143c1a583bd08f60d3c1da847b00020d2c1e5843d08b214f411a853b09da14041de851f030e0f8c2188087091a076408e83090a52080419580a302ee1cdc4a740a38cc2195c13480a28a53174c2e882690b8d123611985ed0a5209a42f743b5887a116411a853b09da178c3418177046623ec2fd8239129d0d3e1de8323046a0f2c32b85d101b219621a5c3b306960d3c11a8759021208d41da848d0ec10ed61e082c30ead0d3e313861f069e1234312434f87820b0c30e434b869e)) (q (ReplayFast.packedGroup 6 0x18ba032c3c90b060d8c1f1843101060ef4043847302f2108c21084250112019410380b881070d8c1f1843108e6022404142738112165a041c3e5074e0ef44f6804301050586382869d0d12058435c424594f21b843a5815b0fe502e61f282bb101602e211bc97b016e28420e9c36b07da074a115c48b10010086109802084531804084422182ee2d9a0fcc36306ca04d20f8c1e104b107ae16b87e883a7020433241c988622ab20dcc26303a5048635a82350bc1022623583eb011204841d381b9057d04860448467084a108420c842307d6019413a856b0b7603f2044c42104fa119c05483eb0242072404484b31532067c07e412188d60fac1d382bf09aa0c241e083cb14a102a62bf812106d610c404083eb08c210ec054807d06f60c2c1d4412180d604820f4c39f0a0a1662023c365023a011c039406588620ea4234842c80a30bc403280508347068c37f41e783ce1d3a0b6c04702d9079e0f3874515361bfa0f3c6df0e8a1d22008c01109aa078e184806317ba138207fc0ff187d075e3c0810883a30564000418b8f36089c425413d898219fa019c13d0066062c0bd414b845a057c365404d809a052a0e1c3450b5d023e04781e2837f0fb4040836b043906de19c8bc4835f2b241488b8a80430cac4d68020834b0dac1f4821c804312dc01041a38e7202d42fc41a182be168a0c3c29709550576250869302ba1bca0b1c3351789055e122825482a3107c3be82350c7d05160a286ff04521df20a2c23303e10076005801d050e06ba034c0690385043603b8592820715742af40bf88ee16342a9407b86d601c409280bb03cd01de046807700f6175c05f40c182ba12c203dc08d00ee02fc03d8413084219ca03dc08d00ee02fc04083ed018201ec22b8397021a040c09c83f102a1043604081a7021a0f641b6828d02a613640a2867282a70a641ad4145929200a44ba40c181020dac0928c29129d02fe03d8153018214f427880bf0e8d03061cb85130116285a03ec0c100f902f65ca80bb00e101ee03d815700ed01ee046807705a22a3c18d80bd00f6117c29e85130466051450b8716828b0e5c4c5861306fa058a05ec081129e0144422407b80ee0b4418d84a5017a116203bc00102b2023403b831b030e01ec0a2808d17322ee41d241458806116c29e825b0afa0b6203dc18700f6089c42d81870002056403d8227028a100c22d853d014e218a0a2c4a90289061e03b831b0002056404684a508b614f428983a104c61d940008159094a116c29e8513074201dc18d808d135a1ebc13787bc80ef00040ac807708be14f428983a1030e098c04683970441061e0008159072e117c29e81870a0e100c1138513142e0aba0ccc0230ae1061e000815908be14f42898181942e042203dc08d072e01dc03d40f9825a298a006c0f9001a2e5203bc18103b2095c11c80770a9e1aea03bc18103b2023412b8001072e1d0c1b2804700e601dc1788a6283030e5c0b5c16f00010236046847a819b08d406640c78252037a046c0c7011a04a2063c0df011b0edc2788543011a0fb424280c7076602340b4c3ed0109055e1cb815682c7089c381415786de1d020a2cb99087a20a20a1c26d0b7102360468235011a04d40ac822b0af210f43a9408d828604d40ac808c828717f421e813502b215e20a0c26f05e504d6000847a804f19dc11a87e0804300840138258820b0e540ab40fb87f606fc588408d811a116c29e851301cf285c242408d887a17da022c0fb092d00fe11585ca806308d42f34001800201140d2803e800304d40738001011a00c2073c13501ce011401f8727044e04144364135808a00fc094c235044e1902073c045007e00040f64045807e0004022848909e214f428982270d8214e4440408d8666039a022c0450119045e1138858811b0234298410f942e2172053c513014d023601f8001096e03ec0468227046a18b2046c4f10a7a144c11a822709721734160826f011903ee11382350c6d00fe01f87eb01f600fc00087b70fe602bc3e3810584de05941a940fb807e037e30c822b0efd00fe06f803e808b0114000807b88ae01ea022c045006103de2c2825681bf13c405ec53d0b1a0422042c1d9021d01ee3ad83d880db07645fd403f80021f8400087b10062000401f8045135a0d043f782c30f4101162c2894e807f000424b4031806206ca01dc233044e1c72018c105007e011401d8233006201ec1198695076e08cc278853d0a26089c0af83a104d601b4385407b815e08cc2f2854d046613c429e851302be096c1d082350166098c135847d0bd900ee022810500f600ec35584f10a7a144c50c8108807700ec022407b80761bd2036c33b00d9011601f84f10a7a041400080450466037c11984f10a7a144c113815f07421c3c137870c808b13c429e851300f6011404286a501f61a9a042c4f10a7a08a42898a430eda09bc1a5404580f60114278853d01ee05743ad80bc80f70114278853d0a261bb43778687010a1d6c07d404589e214f4289854b008a08cc11a807a808b13c429e81170a26011208bc4f10a7a140428986ed0dde05f404280210de104160008bc30002155201fc4b10366000429b8437007e08cc4ee8108807f00fc18c86f481f709bc04583a0807f00fc000803b0d3603de278853d0a96142406f82330d4e1a940b2897e81bf) (ReplayFast.packedGroup 6 0x62410285ac805320b403a401b851a156200bc0170036080c23140178316006c2178055046a005c1ab8654802f015400d80ff08c608641df801704ce09ec11a823302be0bec225842f06e629ac5a68547051e066402682e306ee05c455f804300522b8207fc8c3088203fc0db820b03ae16fc23141d7842e006a07fc1b70756082c1f7801b0316075c59883d3015203fa0ebc21714dd06de1d581d707de08040db84dc8403006c0c58b31040208c417e8c3f118a22fc1c6858100aa07bc29282cb088508c60c58567003508061d581d70316006c5288b311031075e00d8c3f03ae0f2400b8389087e29520ebc01b0756082c13383c9002e062c0c48567103623040bb81c3067e22e4165820d0211062e231826704160fac00b801b08d211c433683ed01fe006c0da831b06520cd40c581d70716080429c82270a32212411888468403006c0da831b0f2e0af43cc401b80361e9c08680210a7a16340eb401b8882006c10580170152118c04180ff817201661138b1e8037005c00d805908c603fc3d340d9864607ba05ac4bb01b202d20d6c1ad04010a261b18a1c832f0c6c22b80eb0602065a05ecbad00f202f2141c1bb000109ce1478000840f01dc022411d86120472041c3eb03b2020a102c21300310086103832704e60374109802108be0c6c22d843909e2115c465891714560adc16d8265040909ce27882f883a709cc532414184de057c0e9840908160e7c2de814084ff0f4411d83d284fb22b4293889c84f70cf40da42798fb6089c43b42778bba1712110c823121a088436c427584660ed2139c0b7130509c60e5839c84a7288402e413d846a04f211dc345036903e61b2812501f20fea11cc0810aa108c62828670840f059422f4203868606d2100c783044a1daa0d6c227045a20ca046c361011a0c9c19281ad05a60aa454985910b2d02361938bb9011907fe13d81d90869072e62c81ca811b16a4046823083eb07641ec41e996a60a4455341e5836a11ea0f1c1170f59042e197810a836b08640da41db847e101c0a041d382be09bc0fa84e909d613d40f440c983ca111c276840d04060b1c06483148387132c0dbc03903c506d6097846483430bc412b4165814612dc0b283af02ca0c7c25a416582ca028a0cbc23b03d505b610a8492815b0d942cb407186d6048c03883091086070c19880ac825708ac3ff41078822041c234846b090205b40dd821d0256119c618817104e609c20c3c22d06e105e623380110745005e00b884e81b3089c02a40bf9646209a051c0550127089c05c405581b21fa432380bf0fce01540518077040d015606c87e90c8e02fc3f380550796024a02ac0d90fd2028c32380770fc214c406c80bf00aa1f9a051c0a30c8e02fc03687e68127024c3f040d98c8e02fc3f386ab0fd603643cf81790fc610fc17d87cb07921f840c381ff06a21ebc20c825282f302fc1e187e681b302fc1e787e6817f042406c87e1071602fc28b83da817f191c05f81790fd208545e2831b01b21f8428181970f5e0b0c3cf81b7065a07bc33887ca832f028c06c81b50fc105e606c87e10146191c22b817907da15dc3f540d981b20fdc0d080a281b3028c1f58431017e0fdc32387e301b21fa410a8bc5079a0c6c3f583ef087e29bc29585010a6202a417e8357040103663f180bf07ee191c21c8196817f1aac0ed87e9017e1f843ae80d90fc60f043cf85d9014602fc0e987e083b702fc3f0875d077e1f8c0ed86aa817f1d7411c87cb08921fac05c8241017d08e6323807705f61fa2103c3bd0fc1061e0f7826d0f9616240c341ff8712295c28884f300ca0b340f7842b0eb9074e05484f8834302e426880a90f5e1f9c1e085f0832f116c29d8b930fce1f8c3f581a113b1024e3f180b909a223dc22b809304c605e41ad8397011505e6084838b0fd21fac0e884a88127024c3f440418082220c0e981970ee502e60bc81ff110902d60e980b48083074c02083cf078a02e443f41d382f209f20d0c23904f21e220bcc48b110d0106020817911061dcc11a8635014602a413a4197832e1b020bcc1ff00821dcc11a80550c6902e610386c0808321f43b980410112221429880b90166118429740b9910e13c429e81a104b5022605c8179085e022410c8b9e836b074c298417990fa06d4227817880831b043b9827f04ee2214426887d10b60b0c020888284ff09dc13ec8850ee6113c1168179107509de43e884d10b609ac3b9888709e214f428981a10741065e22b820710fe08cc38983c1109a08d431a80a9032d09d642d82c31099081e44285ab100d07fe05c812f02f102d63b98077016906d63b986c1021a2214020c041078621fa0d0c15f0d8105e6044899a81731dcc05ac22d10750106403844702ee2c9c0af88f7110a02d4277804103fd02d60af89b2808308e402080a3043206d2044c2fb10e20d1419e80b5011221fc28184fd075a2202044c31b03de0b2417780b3011102d63b9884d03de02e4360408985f621c40448345109a1b0410c833d03de1dcc05c887f088a0c6c0bc849f09922bd4131826904da02d42da885b10fa18d42a2806282f308645c040b9877e068443e408984321b045e2830d100e21fc0bb818916cd021e0e88a1680cb12ac2de82dc803710c41f1808700c9002e00d800b0ce901961de83f500ca088c5c74083877a))) (q (q (ReplayFast.packedGroup 6 0x297c109801300c203c4245843305e202540968751003e00dc00d8b3c806f003c53b8a53049e27da01ac01300c2297c07280f1001e10bc1f9830f034100ce0168017006a297c009800f086210bc0788a5307aa0c2442f83ab077225d45088033145900d619080b6805b297c00980e50056297c01b898d086611bc207841509160e1418a855a805700ac52f401d94be004c00e802d01e200d421980130862103c217841501ca03ac189898d0052013420282d6806b004c219801700560364017c0eb131900b6016801308de02cc093830914be004c07880b3003a0124017402d94be004c0788a5f006e00b400e802f006a012654a843305d607ba01ac0370866004c207842f082a263402a80e5062604f2017c433005e07bc01a801b130900de0758012806b0a74009402f80260a74540402d803a10cc52f801701b22a54015c0f10025007652f801308de03c41bf40139512004c099824b082a00bc085801c802701240178035082e10bc00980370055004e0078049148e00d449f802d003a0a3400983f7049a094c0ea4049805e00d420b8037001e095c024402f803a2a2401780531512003c01a840f082e10bc1bc82570262084403a405387020072025c46f0822019c035809103550126218842f00bd00d600e8013001e11b420083c5055627940e2806e805f0e0409f402b8436296200ec943002e007414884310866032a00ec01702aa003c2368a4d086610c4237801d151227c4541825d005601244fc809d12de261c50682f102320644029402d801e288c0c78a4680370c7c05b401380c6003c218842f10620eac016802f002624dc51a8a1b006a301a009c02f005a20c403180130036250a01acbfd091e01a402e401b803611b4007843102de071c09d83ab00ba123c5fe817b145100be03180571286063c514402d801e10c4016816f028e314c0d38927009600bc49b89650162292a017c02f005a051c493804b086205bc0d38c5300c6250c0c7895f0162289a017c02d18a6051c493804b086205bc0d3894314fa00bc248849d006a25ba016c00f149a004e4a18063145220c40318013141a00b41d5883517fa123c00d81368027022c009892d031e27f2009c1910025022e00789371406063450d406f941a10c421781e709160912031c431085e018c1e84069851a0f62031c3b91519015e0078a4c80a7003c5268a7113e2137c4b74023801e01a4217846d0512169c09a806e802b1b4c13786ce801f003c218842f07b20ff4546400f8046003c1098a5e801f00540ba800f039a10c42178433029a2f6c0a7805300ae018c1c0808b0f8a1f4408481eb0592222c173808f03ce073c2178150811f08bc0c9408b82be2852031c05708de0444218842f1225015e02981cd002a05d40078433074a059422c854309a6064c29e8501004610c403b8189078a10bc02b812b11fe23bc0f9819a80af014c0e6801502ea003c1d2846d029e059422c854309a6064c0ca802d00462f6c000843100ee06241e2818302760a342378113092211fc54b8299057e02640f081a702a6059c11a8ab70d01014e00a8189078a003c0e6846f085e10cc152811108a2014c1d282ce80a710cc0078431085e11b436986b50dbe1b5c3718121059208cc4e886990d9e020409c401580a6008c237843104fe044400a816f07fa018c50a405394be11bc088802304a2003c029805701160a3415084ff01d2250c4c389ab145229c40fd8284811710bc2198347150d015e1e2800f039a10c42178433063600a420e804d03720a82029c19f053e2a1c007842f086610540f58197164901362ab891280870eec13f402388de044421880b5004500a62188028804710bc30a400f801e0374011800f009a010c2078417041e09443ef4023801e0374021800f009a1054515802300a6015c109893a80af11bc218842f033e0a7c0fa83d90612079c4f6816a80a7003c02684150426042c50384e31275008e026800f086210bc20a80530046084c08580f3140e07d46254023801e013401182131345008e016800f009a07dc1838431082e10bc0688ba3092a015c14681f503ce09142c28962801f10c4047816f001e0134021842f0046079c0b5855906de022a011c023140d023e0268431085e07d4153804d0086105406d831080470c1c218842f082a0f641cd832f01c608da007c043082600541e283fd14be16cc0268251002e10c40b7842f0866060c069800f00460a1c0f485b103ce0584122824100ee1c54361815b0ee90136047804d048d023e217804d00eb086c52c843100bf017c086809e809b0134241808e809b10c4026801502de077c06b857500ea022c4964075809a005420a804301ba0e6c52f801718a207dc2378075052a27dc07781270bd501d620a80430736005c218816f18a20c1c219807512ba265c14a829101a2284450584af01de0a0424e897b055a0d7203ac57500c710c4045404d882a042c2ac4043886210bc1e88043060e10c4207842f082a0f5414f831501c203940e94043886210bc1ea8431002a018c0b7804d008611bc217811100ea079c05f89fc80eb005403b84310a6d018e0268043002a10c4217816f043621545b38a07031a15ba026c043002a105c5a08037042612f2021c04d00860cbc218842f07a901362078415030a026c0078063031203741304043802a) (ReplayFast.packedGroup 6 0x7cc001876e808f00f4021c015035900f601480210a7a1404289803d03b609bc11f80ab080607cc114403d802a000400a80210a7a144c0178159021d00e600a8000805f00a4010853b172614f42918015005e00e421b803d008611dc10f89448087089444a403d804214f413780a7045100e601788b1005e0054010853d0a260e5c539822504f900be02780210a7a144c00a8086805312d40038565001207ba011c0210a7a144c0148159142e008c24c40298046008429e85010052005c017800d02861592017c007002a00bc09a4029802a04d43ad8023072e02d2013c04f10b9008e0368006802b005401380150052008c08680210a7a144c01c4027804e00a6011810d0042150c0038169090900560868023002a008429e8513005200f429c8484807b008c00a810d004214f4289800707da0e5c2ef8a170aee033201cca17094d00a60118015021a008429e8513054a057c50b80a0804f008c0c380148047001c2308007002a0434010853d010202cc12d8159004600aa00ac10d0042150c00383ed02120054042810d0212001c1f6822b0aee008408480070a7a144c0c081590a460e2c1ef80de802b0434010853d0a2606040ac85230212001c1c583df08f5001e00c8077004214f42898007142e122c53c4007800e3062007c3550019001e00c8077004214f4119851301820602001c0b50032035422b808d01ba0cac22a817f08e211ac0fc83650db60a3c0cc81fd01ea001c014824900050016233846b001e00141048bfb04ae09646148223024603ac07e4005801e119c0118081101a003c011808108d2108418480a508d6001409180eb047603b43c980e10166002420c84230506299c18a81a9168a237c228814103d5001600780230102076421084690846309c0b98005061208ec39080a5004e084c504829b002a2972013c481084210640c183f10085008e235846902921204092400f88d6003c233800904ae099426d846b04ae2fec12c80eb1852048a007c1bb020e0492002c46704460012004c365137602bc3ad803d004600e4004800f0002084c5fd8157050606f40134039807a1d6c0578023050226ec01c83d8807b1d6c1b285970b1e03e418484d4802b056400081a905ce057c00a4039805a011c18484ce805f0f9c0174035868626ec0f2400b80160692019c00b0b0d00be0058356805b002c08a402b801619ca014c00b06ed009e005821c8027002c588400f821a12ec009800f00ee1432009c013005201dc0134029801e01dc0f68017002600a41398457005a0364015402d8f2607fc1ec402b8016005c0098bc10a7a140401480770e820f9c1ab88dd03de0c5c006402988ae020403e807307b1004e1038013004600a40598551050603da014c207002613c429e84e70046003c03b8227101207442e1402380160d941f682390ce6020421d807f090205c40a44013801e01dc0f6400f801601dc3a08055040e033c08a804708ce0044184808104bd003613b800f0056003413d81ee801b00340098028801b003c00688208027004c017801704d20b94156802b001a086412c8023050200b40ec83c302de0624110815d169100b60078013005e005c16189068047004c015800d005e005c1e483bf03122d9c0bb82c3121d003e01589bb001d004e00981e30056003c006802f043230bc038807b0b42046c21d401b8b6a005a009c02f00560f240da800f001a08642df83c3031205bc110815d002601c457180ed098d004e13a87ac801b003c015802f04ee00dc00681c90026045c015802f001a004c1cb80170586089c00d4013801e00ac0178277006e00340e483c9002e1f6c16187ac801b00341d5800f005600bc13b8037002e0f4c57180230faa1eb413582dd0a32141401687bb1756004a016c02b04ee058c05140238056003c0178277006e00341d583d315c6089c43988590046218419f8274804700ac13b800d005e005c03282fb10dd0036015800d078600b2006c279005600341df802c801b008c005800f005600bc13b800d006a0fdc01b821502ae096407d8059006500de10a81b502da00e45eb8254806b002c10a8157037d003601583f704ee08540078157001a02f40f8400d84ee00ac10a800f02ae00d412c83fb0132003201ac02f018a005a017c02b001e26ec017802b04762282019c397011200aa017c225045a1dc2016c7d7044e21d2015c11f091630f2014c6a9044e1afa011c873044e1f5200fc2c3002d00761368016803721cc1e4887680270bec3e4400f801e089c2e0400f8c6608d43b8400b803a006c18d800b0026003c23784310826103c217846d082a10041c283d1062a0eec01480071419007642b80128037002c0158a9680172a240098a5f08da006c218816f007a249c075800f0396039404b8547000e002c207841705e2084401a401b94be004c078801b150e02dc23782431419006e52f801b002603c4017401b8016297c009840f082a0c6c07280eb07020c54014897a8017004c007846d00361674005401b90be004a005c0130612004c52f80eb01ca03c400b800b08de10bc21981270036007400f89db12ba284408c85c9016d007e0058431085e079a00ec00f12f626040d88ace8037005c207842f0866105439c81a3131a0c7418a873c80170074007801b0016008c025401b803a00b40598033006a)) (q (ReplayFast.packedGroup 5 0x2027c343000101362268000809700144514049800a1912023c00510650116002880e808700142614041800a224a01fc0050c9100e600288ae806f001440a403588ca0002018c0050e45009e00288a6804b00143144023800a200a00dc0051079004e1a2800080230f34000400f842e0002006c0050851002e002847a80131594002c0010432000401a80230a1e001400480930045001612c801117a600c4013800500160a0400d400b80220964562800b0002096400881e1077e0004018856300220a4c00982fb093e2e02005c03100350016000823b00020964002820317d201f417d836b0022078426b89f5060a14fc03c80bb001600e40b7803707a60de40828025001a003a01bc00504b2167c008c001006200fc1b58ae3006e30bc03e8010807f00041e4802700620a0401f800104b207746178031036a11e400d80ed13f500fe0008c2f0792009c0188281036a092c00d830901da016a011c00104060152008c001036a11a40088bd700450016002802a807b000401a8054806308ec000402784f60002011c0010a6a067407e4021877e0002001c3c70003009c0118021004e089c0018000801f00c4007403986922e52006c2a3001900c616f800c805f0d7c006402988ce0032011c0210002002402a4015879e000400a8026802f005c1e18026802f005c1e18014802f0f0c000401583b200841f3802904ae020c011800500560a0400a8017080208f402881ae802b020c1f38015023900a642283c507e9008e01180208003000430a402780020512010c00102a1005618484e304e1000600a800100aa089c0204015802a122c063848b00120be200ac48b0365000600a80010089005600084bb0002028c0048536800f1a84003805509621a7c004803e800f1a8411384b10062000e00480b880030434010853d0a26005400080290269000608680210a7a144c001800706d20004013818104b602cc01781c1024d009e0ac803909320434010853d0a26009c0018b0f14e62bbc00b40018002108c17e8002805f000c08680210a7a144c0138a1707420604131826b04b608b400b80b308fa00e44524001821a005401e81350006030c0178003002a00f409a8001004214f4289830304c629cc0a58108807b0004010853d0a26000c0ac83a104c62a2c23d402f804214f428983a104c6000c50b80010302096c22e84a68003008429e85130006005400081590742098c0178303030202cc12d402f804214f42898015000200a60ac80e6804f010c03b80210a7a144c00a800102b2285c0134023800a0cfa001c10d072e008429e85130a02008c014802f007a011c0ed817d0156) (ReplayFast.packedGroup 4 0xc010800100b5000e01e822d00a2015c0048001000e00740018004800f001c00c800b005602042308563009e133a005c03d046a089c0124007800e00f41138046800f001c00f8001007a000c02c40078002001c00580030071002e00a8007807a002c0038033046a26b401f4007800200f400b8007001a00b41198030801b000401e82350091002e0138001002e012a003c00f005d00060098001001a00f4113801a800300640058013000e0eac0008011015200a40078189006e05dc0114029801e00a2017c03502f100a600380110026006400580a90052007c0224029800202a400883ab03ee05dc0c48023838602b40134013845a00f2006c051001200f4006800f0045003601e800d0026001c1c4820d02ee0b2401483ff0a2208b4021804d019100a6106815f05d2096c28e82c4801b00f400e83ab072e0f4c006802f088e154c23a400d801a0834165803b005204a2017c513157100a6014802e804f010400f802680a312dc02a84b70125008e1168022806b014401a404f81d600d2007c00f006b00d4019c04f014500be0178032806b014c01a4023844e008a002c005020100061e4800080b700140814059800a157202bc00509750066002801880a704bc00040519836)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17899 : (runProg 6 (evenMask 217) (s17899,get4 s17899 0) p17899).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h3 h5 h8 h15 h28 h30 h39 h40 h48 h64 h76 h80 h84 h87 h90 h93 h99 h104 h116 h117 h127 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u23 := (R u39 (R u7 Z316 7) 39)
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u103 := (R u39 Z1977 39)
  have u37 := (R u40 (R u39 (R u7 Z1981 7) 39) 40)
  have u35 := (R u40 (R u39 (R u7 Z1984 7) 39) 40)
  have u47 := (R u40 (R u39 (R u7 Z1986 7) 39) 40)
  have u55 := (R u40 (R u39 (R u7 Z1987 7) 39) 40)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s17899 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5416 u90 90) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1364 u28 28),Z6356,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R Z2928 u104 104) u128 128),(R Z4939 u90 90)⟩,⟨⟨Z293,(R (R (R Z5568 u48 48) u93 93) u117 117),Z293,Z293⟩,⟨Z1759,Z6614,Z1759,Z1759⟩,Z3322,(R Z5046 u127 127)⟩,⟨⟨Z632,(R Z5810 u127 127),Z632,Z632⟩,⟨Z2186,(R Z7169 u55 55),Z2186,Z2186⟩,Z3708,(R (R Z5207 u90 90) u127 127)⟩,⟨⟨Z958,Z6126,Z958,Z958⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R (R Z7751 u28 28) u35 35) u47 47) u99 99),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,(R (R Z4260 u90 90) u93 93),(R Z5340 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5481 u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u30 Z1450 30),(R Z6412 u28 28),(R u30 Z1450 30),(R u30 Z1450 30)⟩,(R u121 Z2958 121),Z4956⟩,⟨⟨(R u1 Z389 1),(R Z5625 u48 48),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1866 u99 99) u104 104),(R (R Z6772 u35 35) u99 99),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,Z3376,(R (R Z5075 u84 84) u90 90)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5871 u117 117) u127 127),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z2250,(R Z7399 u80 80),Z2250,Z2250⟩,Z3789,(R Z5240 u48 48)⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z6192,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4370 u93 93),(R Z5357 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5517 u93 93) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1566,Z6478,Z1566,Z1566⟩,(R u57 Z3030 57),(R (R Z4978 u93 93) u127 127)⟩,⟨⟨(R u76 Z477 76),(R Z5683 u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u40 (R u39 Z2036 39) 40),(R (R Z6849 u35 35) u99 99),(R u40 (R u39 Z2036 39) 40),(R u40 (R u39 Z2036 39) 40)⟩,Z3471,(R (R (R Z5108 u48 48) u84 84) u93 93)⟩,⟨⟨(R u1 Z823 1),Z6000,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u76 Z2286 76),Z7503,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3861,(R Z5291 u127 127)⟩,⟨⟨Z1121,Z6244,Z1121,Z1121⟩,(R u116 Z2695 116),(R Z4662 u48 48),(R (R Z5378 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5543 u93 93),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u65 Z1695 65),(R (R Z6546 u28 28) u37 37),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 Z3105 116),Z5007⟩,⟨⟨(R u76 Z574 76),Z5741,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u121 Z2128 121),(R (R Z6998 u28 28) u47 47),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3547,(R (R Z5182 u84 84) u127 127)⟩,⟨⟨Z882,Z6052,Z882,Z882⟩,⟨(R u126 Z2386 126),(R Z7578 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z4082,(R Z5322 u90 90)⟩,⟨⟨(R (R Z1231 u84 84) u87 87),(R Z6300 u80 80),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,(R (R (R Z2745 u37 37) u55 55) u61 61),(R Z4919 u84 84),(R (R Z5397 u48 48) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5425 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1381,(R Z6364 u28 28),Z1381,Z1381⟩,(R u57 Z2946 57),(R Z4943 u90 90)⟩,⟨⟨Z298,(R (R Z5573 u93 93) u117 117),Z298,Z298⟩,⟨Z1763,(R (R (R Z6642 u35 35) u47 47) u99 99),Z1763,Z1763⟩,Z3337,(R Z5058 u84 84)⟩,⟨⟨(R Z650 u93 93),(R Z5821 u48 48),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z2210 u35 35) u47 47),(R Z7232 u37 37),(R (R Z2210 u35 35) u47 47),(R (R Z2210 u35 35) u47 47)⟩,Z3718,(R Z5222 u93 93)⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R Z6146 u37 37),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u57 Z2509 57),(R (R Z7799 u35 35) u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z4288 u48 48) u90 90),(R Z5344 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5493 u48 48) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z6422 u35 35) u99 99),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,(R u121 Z2962 121),(R Z4966 u93 93)⟩,⟨⟨(R u65 Z418 65),(R Z5636 u48 48),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1922 u117 117),Z6802,(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3415,(R (R Z5080 u84 84) u90 90)⟩,⟨⟨(R u71 Z742 71),Z5962,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2274,(R Z7430 u80 80),Z2274,Z2274⟩,Z3823,Z5247⟩,⟨⟨Z1077,Z6202,Z1077,Z1077⟩,Z2611,(R Z4414 u93 93),(R (R Z5362 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5522 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z6500,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,(R u57 Z3034 57),Z4988⟩,⟨⟨Z493,(R Z5691 u48 48),Z493,Z493⟩,⟨(R u57 Z2086 57),(R (R (R Z6866 u35 35) u47 47) u99 99),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3500,(R (R Z5112 u84 84) u93 93)⟩,⟨⟨(R u65 Z845 65),Z6014,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2295,(R Z7523 u28 28),Z2295,Z2295⟩,Z3866,Z5301⟩,⟨⟨(R Z1127 u94 94),(R Z6256 u28 28),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u116 Z2703 116),(R Z4904 u84 84),(R Z5382 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5548 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1723,(R (R Z6558 u28 28) u47 47),Z1723,Z1723⟩,(R u126 Z3197 126),Z5016⟩,⟨⟨(R u76 Z582 76),(R Z5771 u48 48),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z2145,(R (R (R Z7021 u35 35) u55 55) u99 99),Z2145,Z2145⟩,Z3568,(R Z5195 u90 90)⟩,⟨⟨Z897,(R Z6062 u28 28),Z897,Z897⟩,⟨(R u126 Z2393 126),(R Z7593 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z4116,(R (R Z5328 u90 90) u93 93)⟩,⟨⟨(R u57 Z1248 57),(R (R Z6310 u28 28) u80 80),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u126 Z2815 126),(R Z4923 u93 93),(R (R Z5401 u48 48) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5436 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1393,Z6386,Z1393,Z1393⟩,(R u121 Z2950 121),(R Z4947 u90 90)⟩,⟨⟨(R u71 Z324 71),(R Z5591 u48 48),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u40 Z1831 40),(R (R Z6664 u37 37) u47 47),(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z3352,(R Z5063 u84 84)⟩,⟨⟨Z654,(R Z5832 u117 117),Z654,Z654⟩,⟨(R Z2237 u99 99),(R (R (R Z7272 u35 35) u37 37) u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3775,(R Z5227 u93 93)⟩,⟨⟨Z982,Z6172,Z982,Z982⟩,⟨(R u121 Z2541 121),(R (R Z7850 u47 47) u55 55),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4306 u90 90),(R (R Z5348 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5509 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z6446 u55 55),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4970 u93 93)⟩,⟨⟨Z436,(R (R Z5649 u117 117) u127 127),Z436,Z436⟩,⟨(R (R (R Z1949 u37 37) u46 46) u54 54),Z6825,(R (R (R Z1949 u37 37) u46 46) u54 54),(R (R (R Z1949 u37 37) u46 46) u54 54)⟩,Z3425,(R (R (R Z5084 u84 84) u90 90) u117 117)⟩,⟨⟨(R u71 Z749 71),Z5978,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u76 Z2278 76),(R (R (R Z7461 u35 35) u80 80) u99 99),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3830,(R Z5261 u48 48)⟩,⟨⟨Z1088,Z6218,Z1088,Z1088⟩,(R (R Z2637 u35 35) u52 52),(R Z4442 u48 48),(R Z5367 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5528 u93 93) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1637,(R Z6512 u37 37),Z1637,Z1637⟩,(R u121 Z3058 121),Z4992⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),Z5714,(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R u57 Z2099 57),(R (R Z6910 u35 35) u99 99),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3509,(R (R Z5150 u48 48) u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z6026 u55 55),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2334,(R Z7533 u37 37),Z2334,Z2334⟩,Z3881,(R Z5312 u127 127)⟩,⟨⟨Z1200,(R (R Z6266 u35 35) u99 99),Z1200,Z1200⟩,(R u116 (R Z2714 u84 84) 116),(R Z4909 u84 84),(R Z5388 u90 90)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R Z5552 u48 48) u93 93),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1744,(R (R Z6574 u35 35) u99 99),Z1744,Z1744⟩,(R u126 Z3207 126),(R Z5022 u48 48)⟩,⟨⟨(R u76 Z592 76),Z5777,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z2160 u58 58),(R (R Z7100 u35 35) u99 99),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3579,(R Z5199 u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6078 u37 37),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2434,(R Z7627 u47 47),Z2434,Z2434⟩,(R Z4138 u84 84),(R (R Z5332 u90 90) u93 93)⟩,⟨⟨(R u30 Z1293 30),(R (R (R Z6322 u35 35) u80 80) u99 99),(R u30 Z1293 30),(R u30 Z1293 30)⟩,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z4927,(R Z5406 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5447 u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z1439 76),Z6404,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u121 Z2954 121),(R (R Z4951 u90 90) u127 127)⟩,⟨⟨(R u71 Z363 71),Z5608,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u116 Z1858 116),(R (R Z6708 u47 47) u55 55),(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z3359,(R Z5071 u84 84)⟩,⟨⟨Z663,(R (R Z5848 u48 48) u117 117),Z663,Z663⟩,⟨(R Z2241 u99 99),Z7308,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3782,(R Z5232 u93 93)⟩,⟨⟨Z1023,Z6182,Z1023,Z1023⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z4346,(R Z5353 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5513 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1553,(R Z6454 u28 28),Z1553,Z1553⟩,(R u57 Z3020 57),(R Z4974 u93 93)⟩,⟨⟨(R Z462 u12 12),(R Z5668 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1971 u104 104),Z6835,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z3441,(R Z5096 u84 84)⟩,⟨⟨(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48),Z5988,(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48),(R (R (R (R Z783 u8 8) u12 12) u15 15) u48 48)⟩,⟨Z2282,Z7489,Z2282,Z2282⟩,Z3854,Z5275⟩,⟨⟨Z1108,(R Z6234 u80 80),Z1108,Z1108⟩,(R u116 Z2646 116),(R Z4562 u48 48),(R Z5373 u90 90)⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),(R Z5534 u93 93),(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z6534 u28 28),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4998 u117 117)⟩,⟨⟨(R u76 Z525 76),Z5729,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 Z2119 121),(R Z6976 u37 37),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3522,(R Z5166 u84 84)⟩,⟨⟨Z864,Z6038,Z864,Z864⟩,⟨(R u126 Z2377 126),(R Z7561 u47 47),(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R Z4060 u90 90),(R Z5316 u90 90)⟩,⟨⟨Z1223,(R Z6292 u55 55),Z1223,Z1223⟩,(R u116 (R Z2718 u84 84) 116),(R Z4913 u84 84),(R (R Z5393 u90 90) u117 117)⟩⟩,⟨⟨⟨Z288,(R Z5564 u93 93),Z288,Z288⟩,⟨Z1753,(R Z6592 u47 47),Z1753,Z1753⟩,(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z5037 u48 48)⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5799 u48 48),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z2173,(R (R Z7145 u35 35) u99 99),Z2173,Z2173⟩,Z3658,(R Z5203 u90 90)⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R Z6100 u55 55),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨(R (R Z2452 u103 103) u127 127),(R (R Z7705 u35 35) u99 99),(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,(R Z4200 u93 93),(R (R (R Z5336 u90 90) u93 93) u117 117)⟩,⟨⟨Z1355,(R (R Z6340 u47 47) u80 80),Z1355,Z1355⟩,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),Z4935,(R (R Z5412 u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5418 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1365 u28 28),Z6358,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u57 Z2939 57),(R Z4940 u90 90)⟩,⟨⟨Z294,(R (R Z5569 u48 48) u93 93),Z294,Z294⟩,⟨Z1760,(R (R (R Z6630 u35 35) u37 37) u99 99),Z1760,Z1760⟩,Z3324,(R Z5050 u127 127)⟩,⟨⟨(R Z646 u93 93),(R Z5818 u48 48),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z2187,(R (R (R Z7195 u35 35) u80 80) u99 99),Z2187,Z2187⟩,Z3712,(R Z5208 u93 93)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z6130 u28 28),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R (R Z7753 u28 28) u35 35) u55 55) u99 99),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,(R Z4262 u90 90),(R Z5341 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5482,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1461,Z6414,Z1461,Z1461⟩,(R u121 Z2959 121),(R Z4959 u48 48)⟩,⟨⟨(R u1 Z392 1),(R Z5633 u48 48),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1902,(R (R (R Z6786 u35 35) u80 80) u99 99),Z1902,Z1902⟩,Z3378,(R (R Z5076 u84 84) u90 90)⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5954,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z2256,(R (R (R Z7404 u35 35) u80 80) u99 99),Z2256,Z2256⟩,Z3803,Z5242⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R Z6194 u28 28),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R u116 Z2589 116),(R Z4374 u93 93),(R (R Z5359 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5519 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1574 u15 15) u23 23),(R Z6484 u47 47),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,(R u57 Z3031 57),Z4985⟩,⟨⟨(R u76 Z479 76),(R Z5688 u48 48),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u40 Z2042 40),Z6852,(R u40 Z2042 40),(R u40 Z2042 40)⟩,Z3472,(R (R Z5109 u84 84) u93 93)⟩,⟨⟨(R u1 Z827 1),(R (R Z6002 u35 35) u99 99),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u76 Z2287 76),(R Z7512 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3862,(R Z5292 u48 48)⟩,⟨⟨(R Z1123 u94 94),Z6246,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u116 Z2697 116),(R Z4666 u48 48),(R Z5379 u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5544 u48 48) u93 93),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1712,(R (R Z6548 u28 28) u37 37),Z1712,Z1712⟩,(R u116 Z3117 116),(R Z5008 u117 117)⟩,⟨⟨(R u76 Z575 76),(R Z5754 u48 48),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z2131,(R (R Z7002 u35 35) u99 99),Z2131,Z2131⟩,Z3548,(R (R Z5188 u84 84) u117 117)⟩,⟨⟨Z885,Z6056,Z885,Z885⟩,⟨(R u126 Z2388 126),(R (R Z7581 u35 35) u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z4086,(R (R Z5323 u90 90) u117 117)⟩,⟨⟨(R (R Z1233 u84 84) u87 87),(R Z6302 u80 80),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,(R u126 Z2809 126),(R (R Z4920 u84 84) u127 127),(R (R Z5398 u48 48) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5426 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1384,Z6370,Z1384,Z1384⟩,(R u57 Z2947 57),(R Z4944 u90 90)⟩,⟨⟨(R u71 Z318 71),(R Z5575 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1764,(R (R (R Z6644 u35 35) u47 47) u99 99),Z1764,Z1764⟩,Z3339,(R (R Z5059 u84 84) u93 93)⟩,⟨⟨(R Z651 u93 93),(R (R Z5822 u48 48) u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z2221,(R (R Z7241 u35 35) u99 99),Z2221,Z2221⟩,Z3735,(R Z5223 u93 93)⟩,⟨⟨Z971,(R Z6148 u37 37),Z971,Z971⟩,⟨(R u57 Z2512 57),(R (R (R Z7800 u35 35) u47 47) u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4294 u90 90),(R (R Z5345 u48 48) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5498 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z6424 u35 35) u99 99),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,(R u121 Z2963 121),(R Z4967 u93 93)⟩,⟨⟨(R u65 Z421 65),(R (R Z5637 u48 48) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z6808 u28 28),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,Z3417,(R (R (R Z5081 u48 48) u84 84) u90 90)⟩,⟨⟨(R u71 Z745 71),Z5966,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u76 Z2275 76),(R (R (R Z7437 u35 35) u80 80) u99 99),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3827,Z5248⟩,⟨⟨(R u30 Z1078 30),(R (R Z6206 u35 35) u99 99),(R u30 Z1078 30),(R u30 Z1078 30)⟩,Z2613,(R Z4416 u93 93),(R Z5363 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5523 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z6502,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,(R u121 Z3046 121),Z4989⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R (R Z5692 u48 48) u127 127),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R u57 Z2089 57),(R Z6878 u47 47),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3501,(R (R Z5123 u84 84) u117 117)⟩,⟨⟨(R u65 Z847 65),Z6016,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R (R Z2316 u37 37) u46 46) u47 47) u61 61),(R (R (R Z7524 u28 28) u35 35) u99 99),(R (R (R (R Z2316 u37 37) u46 46) u47 47) u61 61),(R (R (R (R Z2316 u37 37) u46 46) u47 47) u61 61)⟩,Z3868,(R Z5302 u127 127)⟩,⟨⟨(R Z1128 u94 94),Z6258,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u116 Z2704 116),(R (R Z4905 u84 84) u90 90),(R (R Z5383 u48 48) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5549 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1724,(R (R Z6560 u28 28) u47 47),Z1724,Z1724⟩,(R u126 Z3198 126),(R Z5017 u117 117)⟩,⟨⟨(R u76 Z586 76),(R Z5772 u48 48),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z2151,(R Z7033 u55 55),Z2151,Z2151⟩,Z3569,(R Z5196 u90 90)⟩,⟨⟨Z909,(R Z6064 u28 28),Z909,Z909⟩,⟨(R u126 Z2394 126),Z7601,(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R Z4118 u127 127),(R (R Z5329 u90 90) u93 93)⟩,⟨⟨(R u121 Z1276 121),(R Z6314 u80 80),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 Z2816 126),Z4924,(R (R (R Z5402 u48 48) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5437,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z1426 76),(R Z6390 u47 47),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u121 Z2951 121),(R (R Z4948 u90 90) u117 117)⟩,⟨⟨(R u71 Z327 71),(R Z5601 u48 48),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1833,(R (R Z6672 u37 37) u55 55),Z1833,Z1833⟩,Z3353,(R Z5065 u84 84)⟩,⟨⟨(R u30 Z655 30),(R Z5841 u48 48),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z2238,(R (R Z7274 u35 35) u99 99),Z2238,Z2238⟩,Z3776,(R (R Z5228 u48 48) u93 93)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z6174 u80 80),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,(R u121 Z2542 121),(R (R Z4310 u90 90) u127 127),(R Z5350 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5510 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z6448 u55 55),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4971 u93 93)⟩,⟨⟨Z440,(R Z5652 u127 127),Z440,Z440⟩,⟨Z1957,(R Z6828 u55 55),Z1957,Z1957⟩,Z3427,(R (R Z5085 u84 84) u90 90)⟩,⟨⟨(R u71 Z751 71),Z5980,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2279,(R (R (R Z7470 u35 35) u80 80) u99 99),Z2279,Z2279⟩,Z3833,(R Z5267 u127 127)⟩,⟨⟨(R u30 Z1093 30),(R Z6224 u47 47),(R u30 Z1093 30),(R u30 Z1093 30)⟩,(R (R (R Z2638 u35 35) u52 52) u55 55),Z4450,(R (R Z5369 u90 90) u117 117)⟩⟩,⟨⟨⟨Z141,(R Z5529 u93 93),Z141,Z141⟩,⟨(R (R Z1654 u94 94) u128 128),Z6518,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u121 Z3059 121),Z4994⟩,⟨⟨(R u76 Z520 76),Z5715,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u121 Z2112 121),(R (R Z6925 u35 35) u99 99),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3512,(R Z5155 u84 84)⟩,⟨⟨(R u65 Z854 65),(R Z6028 u55 55),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2336,(R (R Z7539 u35 35) u99 99),Z2336,Z2336⟩,Z3882,(R (R Z5313 u90 90) u93 93)⟩,⟨⟨(R (R Z1203 u8 8) u23 23),(R (R Z6268 u35 35) u99 99),(R (R Z1203 u8 8) u23 23),(R (R Z1203 u8 8) u23 23)⟩,(R u116 (R Z2715 u84 84) 116),(R Z4910 u84 84),(R (R Z5390 u48 48) u90 90)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R Z5560 u93 93),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1746,(R (R Z6576 u35 35) u99 99),Z1746,Z1746⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),Z5023⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z5791,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7114,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3609,(R Z5200 u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6080 u37 37),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z2448 u103 103) u127 127),(R Z7654 u37 37),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,(R (R Z4162 u48 48) u84 84),(R (R (R Z5333 u48 48) u90 90) u93 93)⟩,⟨⟨(R u30 Z1305 30),(R (R Z6326 u37 37) u80 80),(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R (R (R Z2876 u87 87) u103 103) u127 127),Z4929,(R (R Z5407 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5450 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6406,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u121 Z2955 121),(R Z4952 u93 93)⟩,⟨⟨(R u71 Z366 71),(R Z5610 u48 48),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1859,(R (R Z6724 u35 35) u99 99),Z1859,Z1859⟩,Z3372,(R (R Z5072 u84 84) u127 127)⟩,⟨⟨Z683,(R Z5850 u48 48),Z683,Z683⟩,⟨Z2242,Z7339,Z2242,Z2242⟩,Z3784,(R Z5233 u93 93)⟩,⟨⟨Z1032,Z6184,Z1032,Z1032⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z4350,(R Z5354 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5514 u48 48) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1554,(R (R Z6466 u35 35) u99 99),Z1554,Z1554⟩,(R u57 Z3021 57),(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R u76 Z467 76),Z5670,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1974 u104 104),(R (R (R Z6841 u28 28) u35 35) u99 99),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3443,(R (R Z5102 u84 84) u93 93)⟩,⟨⟨Z811,(R Z5990 u28 28),Z811,Z811⟩,⟨(R u76 Z2283 76),(R Z7491 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3858,(R Z5276 u127 127)⟩,⟨⟨Z1114,(R Z6236 u80 80),Z1114,Z1114⟩,(R Z2665 u99 99),(R Z4594 u48 48),(R Z5374 u90 90)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),(R (R Z5535 u48 48) u93 93),(R (R Z165 u3 3) u12 12),(R (R Z165 u3 3) u12 12)⟩,⟨Z1659,(R Z6538 u28 28),Z1659,Z1659⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z5002⟩,⟨⟨(R u76 Z526 76),(R Z5731 u127 127),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u121 Z2121 121),(R Z6981 u55 55),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3524,(R (R Z5172 u48 48) u84 84)⟩,⟨⟨Z875,(R Z6042 u80 80),Z875,Z875⟩,⟨(R u126 Z2380 126),(R Z7563 u55 55),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z4062,(R Z5317 u90 90)⟩,⟨⟨Z1224,(R Z6294 u80 80),Z1224,Z1224⟩,(R (R (R (R Z2740 u37 37) u54 54) u55 55) u61 61),(R (R Z4914 u48 48) u84 84),(R Z5394 u90 90)⟩⟩,⟨⟨⟨Z290,(R (R Z5565 u93 93) u127 127),Z290,Z290⟩,⟨Z1755,(R Z6600 u55 55),Z1755,Z1755⟩,Z3318,(R (R Z5038 u48 48) u117 117)⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5800 u48 48),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z2180,(R (R Z7154 u35 35) u99 99),Z2180,Z2180⟩,Z3672,(R (R Z5204 u90 90) u117 117)⟩,⟨⟨(R (R Z940 u3 3) u23 23),Z6114,(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨(R (R Z2453 u103 103) u127 127),(R Z7737 u28 28),(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,Z4248,(R (R Z5337 u90 90) u93 93)⟩,⟨⟨Z1358,(R (R Z6348 u55 55) u80 80),Z1358,Z1358⟩,(R u116 Z2905 116),(R Z4936 u127 127),(R (R Z5413 u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5421 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1372,Z6360,Z1372,Z1372⟩,(R u57 Z2941 57),(R Z4941 u90 90)⟩,⟨⟨Z295,(R (R Z5570 u48 48) u93 93),Z295,Z295⟩,⟨Z1761,(R (R (R Z6632 u35 35) u37 37) u99 99),Z1761,Z1761⟩,Z3326,(R Z5051 u117 117)⟩,⟨⟨Z647,(R (R Z5819 u48 48) u117 117),Z647,Z647⟩,⟨Z2188,Z7203,Z2188,Z2188⟩,Z3713,Z5216⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z6138,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R Z7763 u28 28) u47 47),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,(R Z4266 u90 90),(R Z5342 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5488 u48 48),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z6416,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,(R u121 Z2960 121),Z4961⟩,⟨⟨(R u1 Z398 1),(R (R Z5634 u48 48) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1920 u103 103) u117 117),(R Z6796 u28 28),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,Z3412,(R (R Z5077 u84 84) u90 90)⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5958,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z2269,(R (R (R Z7416 u35 35) u80 80) u99 99),Z2269,Z2269⟩,Z3805,Z5245⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z6198,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,(R u116 Z2598 116),(R (R Z4394 u48 48) u93 93),(R Z5360 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5520 u93 93) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1585,(R Z6492 u55 55),Z1585,Z1585⟩,(R u57 Z3032 57),Z4986⟩,⟨⟨(R u76 Z481 76),(R (R Z5689 u48 48) u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R u40 (R Z2056 u8 8) 40) u48 48),(R (R Z6856 u35 35) u99 99),(R (R u40 (R Z2056 u8 8) 40) u48 48),(R (R u40 (R Z2056 u8 8) 40) u48 48)⟩,Z3489,(R (R Z5110 u84 84) u93 93)⟩,⟨⟨(R u65 Z840 65),(R (R Z6004 u35 35) u99 99),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u76 Z2288 76),(R (R Z7515 u35 35) u99 99),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3863,(R Z5296 u48 48)⟩,⟨⟨(R Z1124 u94 94),Z6252,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u116 Z2698 116),Z4674,(R Z5380 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5546 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1713,(R Z6554 u28 28),Z1713,Z1713⟩,(R Z3120 u128 128),Z5012⟩,⟨⟨(R u76 Z580 76),Z5759,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z2136,(R (R Z7009 u35 35) u99 99),Z2136,Z2136⟩,Z3550,(R Z5193 u90 90)⟩,⟨⟨Z887,Z6058,Z887,Z887⟩,⟨(R u126 Z2390 126),Z7584,(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R Z4094 u48 48),(R (R Z5326 u90 90) u127 127)⟩,⟨⟨(R u57 Z1239 57),(R Z6304 u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 Z2812 126),(R Z4921 u90 90),(R (R (R Z5399 u48 48) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5429 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1390,(R (R Z6374 u35 35) u99 99),Z1390,Z1390⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4945 u48 48) u90 90)⟩,⟨⟨(R u71 Z319 71),(R (R Z5576 u93 93) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1818,(R (R (R Z6650 u35 35) u55 55) u99 99),Z1818,Z1818⟩,Z3341,(R Z5060 u84 84)⟩,⟨⟨Z652,Z5823,Z652,Z652⟩,⟨Z2234,(R (R (R Z7250 u28 28) u35 35) u99 99),Z2234,Z2234⟩,Z3756,(R Z5224 u93 93)⟩,⟨⟨Z973,Z6154,Z973,Z973⟩,⟨(R u57 Z2518 57),(R (R (R Z7802 u35 35) u55 55) u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z4298 u90 90) u117 117),(R Z5346 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5502 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z6434,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,(R u121 Z2964 121),(R Z4968 u93 93)⟩,⟨⟨(R u65 Z424 65),(R Z5642 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1924,(R (R Z6811 u35 35) u99 99),Z1924,Z1924⟩,Z3422,(R (R Z5082 u84 84) u90 90)⟩,⟨⟨(R u71 Z746 71),Z5974,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2276,(R (R Z7449 u28 28) u80 80),Z2276,Z2276⟩,Z3828,(R Z5251 u48 48)⟩,⟨⟨Z1079,(R (R Z6208 u35 35) u99 99),Z1079,Z1079⟩,(R (R (R Z2634 u35 35) u52 52) u55 55),(R (R Z4418 u93 93) u127 127),(R Z5365 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5525 u48 48) u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1606,(R (R Z6506 u35 35) u99 99),Z1606,Z1606⟩,(R u121 Z3047 121),(R Z4990 u127 127)⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),Z5696,(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R u57 Z2095 57),(R Z6880 u55 55),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3503,(R (R Z5126 u84 84) u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z6018 u47 47),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R Z7528 u28 28) u47 47),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3875,(R Z5306 u127 127)⟩,⟨⟨Z1182,Z6260,Z1182,Z1182⟩,(R u116 Z2706 116),(R (R Z4907 u84 84) u93 93),(R Z5384 u90 90)⟩⟩,⟨⟨⟨Z247,(R (R Z5550 u93 93) u127 127),Z247,Z247⟩,⟨Z1726,(R (R Z6566 u28 28) u55 55),Z1726,Z1726⟩,(R u126 Z3204 126),Z5018⟩,⟨⟨(R u76 Z587 76),(R (R Z5773 u48 48) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7083,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3572,(R Z5197 u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6070,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2428,(R (R Z7605 u35 35) u99 99),Z2428,Z2428⟩,(R (R Z4126 u84 84) u90 90),(R (R Z5330 u90 90) u93 93)⟩,⟨⟨(R u121 Z1277 121),(R Z6316 u80 80),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 Z2818 126),Z4925,(R (R Z5404 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5440,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1427,(R Z6398 u55 55),Z1427,Z1427⟩,(R u121 Z2952 121),(R Z4949 u90 90)⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R Z5604 u117 117),(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨(R u40 Z1836 40),(R Z6690 u47 47),(R u40 Z1836 40),(R u40 Z1836 40)⟩,Z3355,(R (R Z5066 u48 48) u84 84)⟩,⟨⟨Z657,(R Z5845 u48 48),Z657,Z657⟩,⟨(R Z2239 u99 99),(R (R (R Z7277 u35 35) u55 55) u99 99),(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3778,(R Z5229 u93 93)⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z6176 u80 80),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,(R u121 Z2548 121),Z4318,(R (R Z5351 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5511 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z6450,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,Z3018,(R (R Z4972 u48 48) u93 93)⟩,⟨⟨Z459,Z5661,Z459,Z459⟩,⟨Z1968,(R Z6829 u28 28),Z1968,Z1968⟩,Z3428,(R (R Z5086 u84 84) u90 90)⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),Z5982,(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨Z2280,(R (R (R (R Z7473 u35 35) u55 55) u80 80) u99 99),Z2280,Z2280⟩,Z3835,(R Z5270 u48 48)⟩,⟨⟨Z1103,(R Z6230 u55 55),Z1103,Z1103⟩,(R u116 Z2643 116),(R Z4486 u48 48),(R Z5371 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),(R Z5530 u93 93),(R (R (R Z162 u3 3) u8 8) u12 12),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z6524 u47 47),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,(R u121 Z3060 121),(R Z4995 u48 48)⟩,⟨⟨(R u76 Z522 76),(R Z5725 u48 48),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 Z2115 121),(R (R (R Z6939 u35 35) u80 80) u99 99),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3517,(R (R Z5158 u48 48) u84 84)⟩,⟨⟨(R u65 Z856 65),Z6030,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2342,(R (R Z7548 u35 35) u99 99),Z2342,Z2342⟩,Z3883,(R Z5314 u90 90)⟩,⟨⟨(R (R Z1207 u8 8) u23 23),(R Z6272 u37 37),(R (R Z1207 u8 8) u23 23),(R (R Z1207 u8 8) u23 23)⟩,(R u116 (R Z2716 u84 84) 116),(R Z4911 u84 84),(R Z5391 u90 90)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z5561 u93 93),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨Z1750,(R Z6580 u37 37),Z1750,Z1750⟩,(R (R (R (R Z3232 u47 47) u55 55) u61 61) u64 64),Z5027⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5795 u127 127),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R (R Z7130 u28 28) u35 35) u99 99),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3613,(R (R Z5201 u48 48) u90 90)⟩,⟨⟨Z917,Z6086,Z917,Z917⟩,⟨(R Z2449 u103 103),(R (R (R Z7690 u28 28) u35 35) u99 99),(R Z2449 u103 103),(R Z2449 u103 103)⟩,(R Z4192 u90 90),(R (R Z5334 u90 90) u93 93)⟩,⟨⟨(R (R Z1312 u28 28) u58 58),(R (R Z6328 u37 37) u80 80),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R Z4930 u48 48),(R (R Z5408 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5466 u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u30 Z1448 30),Z6408,(R u30 Z1448 30),(R u30 Z1448 30)⟩,(R u121 Z2956 121),Z4954⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z5616 u127 127),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u116 Z1860 116),(R (R Z6741 u35 35) u99 99),(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z3373,(R (R Z5073 u84 84) u90 90)⟩,⟨⟨Z687,(R (R Z5852 u48 48) u127 127),Z687,Z687⟩,⟨Z2244,Z7366,Z2244,Z2244⟩,Z3786,(R (R Z5234 u93 93) u127 127)⟩,⟨⟨(R (R Z1044 u5 5) u23 23),Z6186,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,(R (R Z2584 u52 52) u58 58),Z4358,(R Z5355 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5515 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1557,(R (R Z6468 u35 35) u99 99),Z1557,Z1557⟩,(R u57 Z3022 57),(R Z4976 u93 93)⟩,⟨⟨(R u76 Z470 76),(R Z5673 u48 48),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1975,(R Z6844 u28 28),Z1975,Z1975⟩,Z3469,(R (R Z5103 u84 84) u93 93)⟩,⟨⟨(R u1 Z814 1),(R Z5992 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u76 Z2284 76),(R (R Z7494 u35 35) u99 99),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3859,Z5283⟩,⟨⟨Z1115,Z6238,Z1115,Z1115⟩,(R u116 Z2693 116),(R Z4650 u48 48),(R (R Z5375 u48 48) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u12 12),(R (R Z5538 u93 93) u117 117),(R (R (R Z166 u3 3) u8 8) u12 12),(R (R (R Z166 u3 3) u8 8) u12 12)⟩,⟨(R u65 Z1692 65),(R Z6540 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z5004⟩,⟨⟨(R u76 Z529 76),(R Z5732 u48 48),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u121 Z2125 121),(R (R Z6985 u35 35) u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3545,(R (R Z5176 u48 48) u84 84)⟩,⟨⟨Z877,Z6046,Z877,Z877⟩,⟨(R u126 Z2382 126),(R Z7572 u37 37),(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R Z4066 u93 93),(R (R Z5320 u48 48) u90 90)⟩,⟨⟨Z1228,(R Z6296 u80 80),Z1228,Z1228⟩,(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z4915 u84 84),(R Z5395 u90 90)⟩⟩,⟨⟨⟨Z291,(R (R Z5566 u48 48) u93 93),Z291,Z291⟩,⟨Z1757,(R (R Z6602 u35 35) u99 99),Z1757,Z1757⟩,Z3319,(R Z5039 u48 48)⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R Z5801 u48 48) u127 127),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z2183,(R (R (R Z7155 u35 35) u47 47) u99 99),Z2183,Z2183⟩,Z3696,(R Z5205 u90 90)⟩,⟨⟨(R (R Z942 u3 3) u23 23),Z6118,(R (R Z942 u3 3) u23 23),(R (R Z942 u3 3) u23 23)⟩,⟨Z2481,(R (R (R Z7741 u28 28) u35 35) u99 99),Z2481,Z2481⟩,(R Z4254 u90 90),(R (R Z5338 u90 90) u93 93)⟩,⟨⟨Z1361,Z6350,Z1361,Z1361⟩,(R u116 Z2911 116),(R Z4937 u90 90),(R (R (R Z5414 u90 90) u117 117) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5424 u48 48) u93 93),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1375,(R Z6362 u28 28),Z1375,Z1375⟩,(R u57 Z2945 57),(R Z4942 u90 90)⟩,⟨⟨Z296,(R (R (R Z5571 u48 48) u93 93) u127 127),Z296,Z296⟩,⟨Z1762,(R (R Z6638 u35 35) u99 99),Z1762,Z1762⟩,Z3335,(R (R Z5057 u84 84) u90 90)⟩,⟨⟨(R Z649 u93 93),(R Z5820 u48 48),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z2189,(R (R Z7220 u35 35) u99 99),Z2189,Z2189⟩,Z3716,(R Z5221 u127 127)⟩,⟨⟨(R Z967 u84 84),(R (R Z6142 u35 35) u99 99),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2507,(R (R Z7769 u35 35) u99 99),Z2507,Z2507⟩,(R (R Z4286 u48 48) u90 90),(R Z5343 u90 90)⟩⟩,⟨⟨⟨Z35,(R Z5492 u48 48),Z35,Z35⟩,⟨(R u62 (R u30 Z1507 30) 62),Z6418,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,(R u121 Z2961 121),(R Z4962 u117 117)⟩,⟨⟨(R u65 Z415 65),(R Z5635 u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1921 u103 103) u117 117),(R (R Z6799 u35 35) u99 99),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,Z3413,(R (R Z5078 u84 84) u90 90)⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5960,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u76 Z2272 76),(R (R (R Z7427 u35 35) u80 80) u99 99),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3806,(R Z5246 u127 127)⟩,⟨⟨Z1076,Z6200,Z1076,Z1076⟩,(R u116 Z2602 116),(R (R Z4396 u48 48) u93 93),(R Z5361 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5521 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z6498,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,(R u57 Z3033 57),(R Z4987 u117 117)⟩,⟨⟨(R Z491 u90 90),(R Z5690 u48 48),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z2083,(R (R Z6865 u35 35) u99 99),Z2083,Z2083⟩,Z3498,(R (R (R Z5111 u84 84) u93 93) u117 117)⟩,⟨⟨(R u65 Z843 65),(R Z6008 u37 37),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2289,Z7518,Z2289,Z2289⟩,Z3864,(R (R Z5297 u48 48) u127 127)⟩,⟨⟨(R Z1126 u94 94),(R Z6254 u28 28),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u116 Z2700 116),(R Z4716 u117 117),(R (R Z5381 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5547 u93 93) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1714,(R Z6556 u28 28),Z1714,Z1714⟩,(R u126 (R u121 Z3156 121) 126),(R Z5014 u48 48)⟩,⟨⟨(R u76 Z581 76),(R Z5768 u48 48),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z2140,(R (R Z7018 u35 35) u99 99),Z2140,Z2140⟩,Z3564,(R (R Z5194 u90 90) u93 93)⟩,⟨⟨Z889,Z6060,Z889,Z889⟩,⟨(R u126 Z2391 126),(R (R (R Z7590 u28 28) u35 35) u99 99),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z4114,(R (R Z5327 u90 90) u93 93)⟩,⟨⟨(R u57 Z1242 57),(R Z6308 u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u126 Z2813 126),Z4922,(R (R Z5400 u48 48) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5432,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1391,(R Z6378 u37 37),Z1391,Z1391⟩,(R u121 Z2949 121),(R Z4946 u90 90)⟩,⟨⟨(R u71 Z320 71),(R (R Z5586 u93 93) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u40 Z1829 40),(R (R (R Z6652 u35 35) u55 55) u99 99),(R u40 Z1829 40),(R u40 Z1829 40)⟩,Z3351,(R Z5062 u84 84)⟩,⟨⟨Z653,Z5829,Z653,Z653⟩,⟨(R Z2236 u99 99),(R (R Z7265 u35 35) u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3763,(R Z5225 u93 93)⟩,⟨⟨Z976,(R Z6166 u55 55),Z976,Z976⟩,⟨(R u121 Z2535 121),(R (R (R (R Z7822 u35 35) u37 37) u55 55) u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4300 u90 90) u117 117),(R Z5347 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5508 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z6440 u47 47),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4969 u93 93)⟩,⟨⟨(R u65 Z431 65),Z5644,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u40 Z1937 40),Z6814,(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z3424,(R (R Z5083 u84 84) u90 90)⟩,⟨⟨(R u71 Z748 71),Z5976,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u76 Z2277 76),(R Z7457 u80 80),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3829,Z5258⟩,⟨⟨(R u30 Z1081 30),(R Z6212 u37 37),(R u30 Z1081 30),(R u30 Z1081 30)⟩,(R (R Z2635 u52 52) u55 55),Z4422,(R (R Z5366 u48 48) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5526 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1614,(R (R Z6508 u35 35) u99 99),Z1614,Z1614⟩,(R u121 Z3048 121),Z4991⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z5710 u48 48),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R u57 Z2097 57),(R (R Z6894 u35 35) u99 99),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3505,(R Z5146 u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z6020 u47 47),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z2320 u37 37) u46 46) u61 61),(R (R Z7532 u35 35) u99 99),(R (R (R Z2320 u37 37) u46 46) u61 61),(R (R (R Z2320 u37 37) u46 46) u61 61)⟩,Z3880,(R (R Z5309 u117 117) u127 127)⟩,⟨⟨Z1195,Z6262,Z1195,Z1195⟩,(R u116 Z2709 116),(R Z4908 u84 84),(R (R Z5386 u90 90) u117 117)⟩⟩,⟨⟨⟨Z267,(R Z5551 u93 93),Z267,Z267⟩,⟨Z1729,(R (R Z6568 u28 28) u55 55),Z1729,Z1729⟩,(R u126 Z3205 126),Z5019⟩,⟨⟨(R u76 Z588 76),Z5776,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z7088 u35 35) u99 99),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3574,(R Z5198 u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z6074 u35 35) u99 99),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2431,(R (R Z7614 u35 35) u99 99),Z2431,Z2431⟩,(R (R Z4134 u84 84) u93 93),(R (R Z5331 u90 90) u93 93)⟩,⟨⟨(R (R Z1282 u90 90) u93 93),(R Z6318 u80 80),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),Z4926,(R Z5405 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5441,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z1430 76),(R Z6400 u55 55),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u121 Z2953 121),(R Z4950 u90 90)⟩,⟨⟨(R u71 Z361 71),(R Z5607 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1842 u35 35) u52 52),(R Z6698 u55 55),(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,Z3357,(R Z5067 u84 84)⟩,⟨⟨(R u30 Z658 30),(R (R Z5846 u48 48) u127 127),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R Z2240 u99 99),(R (R (R Z7300 u35 35) u80 80) u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3780,(R (R Z5231 u93 93) u117 117)⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z6178,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,Z2560,(R Z4342 u48 48),(R Z5352 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5512 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z6452,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R u57 Z3019 57),(R Z4973 u93 93)⟩,⟨⟨Z460,(R Z5665 u48 48),Z460,Z460⟩,⟨Z1969,(R (R Z6832 u35 35) u99 99),Z1969,Z1969⟩,Z3430,(R (R (R Z5087 u84 84) u90 90) u127 127)⟩,⟨⟨(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48),Z5986,(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48),(R (R (R (R Z780 u8 8) u12 12) u15 15) u48 48)⟩,⟨(R u76 Z2281 76),(R (R Z7485 u55 55) u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3837,Z5272⟩,⟨⟨Z1105,(R Z6232 u55 55),Z1105,Z1105⟩,(R u116 Z2644 116),Z4548,(R (R Z5372 u90 90) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R (R Z5531 u93 93) u127 127),(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z6532 u55 55),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,Z3071,Z4997⟩,⟨⟨(R u76 Z523 76),(R Z5728 u117 117),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u121 Z2117 121),(R (R Z6964 u35 35) u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3519,(R Z5163 u84 84)⟩,⟨⟨Z859,Z6034,Z859,Z859⟩,⟨Z2346,(R Z7553 u37 37),Z2346,Z2346⟩,Z3884,(R Z5315 u90 90)⟩,⟨⟨Z1222,Z6278,Z1222,Z1222⟩,(R u116 (R Z2717 u84 84) 116),(R Z4912 u84 84),(R Z5392 u90 90)⟩⟩,⟨⟨⟨Z287,(R Z5563 u93 93),Z287,Z287⟩,⟨Z1752,Z6586,Z1752,Z1752⟩,(R (R (R Z3233 u55 55) u61 61) u64 64),(R Z5036 u48 48)⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5796 u48 48),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z2167,Z7141,Z2167,Z2167⟩,Z3656,(R Z5202 u90 90)⟩,⟨⟨Z926,(R Z6090 u47 47),Z926,Z926⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z7693 u28 28),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,Z4194,(R (R Z5335 u90 90) u93 93)⟩,⟨⟨Z1341,(R Z6334 u80 80),Z1341,Z1341⟩,Z2878,Z4931,(R (R Z5411 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5480 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u30 Z1449 30),(R Z6410 u28 28),(R u30 Z1449 30),(R u30 Z1449 30)⟩,(R u121 Z2957 121),Z4955⟩,⟨⟨Z387,(R Z5618 u48 48),Z387,Z387⟩,⟨(R u116 Z1864 116),(R (R Z6757 u35 35) u99 99),(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z3375,(R (R (R Z5074 u84 84) u90 90) u93 93)⟩,⟨⟨Z696,(R Z5868 u127 127),Z696,Z696⟩,⟨Z2245,(R (R Z7370 u35 35) u99 99),Z2245,Z2245⟩,Z3787,Z5237⟩,⟨⟨(R (R Z1046 u5 5) u23 23),Z6188,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,(R (R Z2585 u54 54) u58 58),Z4362,(R (R Z5356 u48 48) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5516 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1560,(R Z6472 u37 37),Z1560,Z1560⟩,(R u57 Z3029 57),(R Z4977 u93 93)⟩,⟨⟨Z473,(R Z5680 u48 48),Z473,Z473⟩,⟨(R Z1976 u104 104),(R (R Z6845 u28 28) u47 47),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3470,(R (R Z5107 u84 84) u93 93)⟩,⟨⟨(R u1 Z817 1),Z5994,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2285,Z7497,Z2285,Z2285⟩,Z3860,(R Z5285 u48 48)⟩,⟨⟨Z1118,Z6240,Z1118,Z1118⟩,(R u116 Z2694 116),(R Z4654 u48 48),(R Z5377 u90 90)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5541 u93 93) u127 127),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u65 Z1694 65),(R (R (R Z6542 u28 28) u35 35) u99 99),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z5005 u48 48)⟩,⟨⟨Z545,(R Z5736 u48 48),Z545,Z545⟩,⟨(R u121 Z2126 121),(R (R (R Z6994 u28 28) u35 35) u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3546,(R Z5181 u84 84)⟩,⟨⟨Z879,Z6050,Z879,Z879⟩,⟨(R u126 Z2384 126),Z7574,(R u126 Z2384 126),(R u126 Z2384 126)⟩,(R Z4068 u93 93),(R Z5321 u90 90)⟩,⟨⟨(R (R Z1229 u84 84) u87 87),(R Z6298 u80 80),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,(R (R (R Z2744 u37 37) u54 54) u61 61),(R (R Z4917 u84 84) u117 117),(R (R Z5396 u90 90) u127 127)⟩⟩,⟨⟨⟨Z292,(R (R Z5567 u48 48) u93 93),Z292,Z292⟩,⟨Z1758,(R (R Z6604 u35 35) u99 99),Z1758,Z1758⟩,Z3321,(R Z5040 u48 48)⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z5804,(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z2185,(R (R (R Z7157 u35 35) u55 55) u99 99),Z2185,Z2185⟩,Z3707,(R Z5206 u90 90)⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z6120,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R (R Z7750 u28 28) u35 35) u99 99),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,(R (R Z4258 u90 90) u93 93),(R (R (R Z5339 u90 90) u93 93) u127 127)⟩,⟨⟨(R Z1363 u28 28),Z6352,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u116 Z2917 116),(R (R Z4938 u90 90) u93 93),(R Z5415 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17899 ok17899)
