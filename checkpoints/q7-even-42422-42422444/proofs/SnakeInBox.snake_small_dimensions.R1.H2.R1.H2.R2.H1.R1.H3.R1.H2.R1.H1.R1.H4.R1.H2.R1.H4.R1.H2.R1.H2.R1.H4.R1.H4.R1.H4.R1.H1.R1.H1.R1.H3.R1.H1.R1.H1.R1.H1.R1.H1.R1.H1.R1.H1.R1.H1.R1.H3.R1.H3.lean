import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s26329 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033491552) (lf 57349) (lf 57349)) (node (lf 125906229502117) (lf 918833287144243252) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874249) (lf 9150666050922397696102) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905708437688) (lf 7231871362397781671968) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 221195) (lf 1026919677798285336) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 1008922871206674486) (lf 4228259887) (lf 4228259887)) (node (lf 101553901350691461298487312) (lf 1103512761730449446) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3195179) (lf 972878685722574886) (lf 3195179) (lf 3195179))) (node (node (lf 1237139) (lf 8412526031313100505116) (lf 1237139) (lf 1237139)) (node (lf 30239992635415) (lf 9150539929242110165056) (lf 30239992635415) (lf 30239992635415)) (node (lf 1859683) (lf 882780299124572168) (lf 1859683) (lf 1859683)) (node (lf 837755301926486044) (lf 130854232637544) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 6375596059) (lf 8412616112101741101100) (lf 6375596059) (lf 6375596059)) (node (lf 55530505150531) (lf 9150666036628746534988) (lf 55530505150531) (lf 55530505150531)) (node (lf 15906480301) (lf 7453367388276404027404) (lf 15906480301) (lf 15906480301)) (lf 900822189384204346))) (node (node (node (lf 1597573) (lf 126453166162010) (lf 1597573) (lf 1597573)) (node (lf 11879620745) (lf 136351522422836) (lf 11879620745) (lf 11879620745)) (node (lf 113813212455107) (lf 1103500665089097736) (lf 113813212455107) (lf 113813212455107)) (node (lf 3187075) (lf 7453367399271520305184) (lf 3187075) (lf 3187075))) (node (node (lf 112711552868493) (lf 954868679756480536) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583343) (lf 7114276918) (lf 16040583343) (lf 16040583343)) (node (lf 14564368581) (lf 16443179088) (lf 14564368581) (lf 14564368581)) (node (lf 3211591) (lf 7305703380186586021930) (lf 3211591) (lf 3211591))) (node (node (lf 98966516678788) (lf 9150485866255372320796) (lf 98966516678788) (lf 98966516678788)) (node (lf 104466155454634) (lf 9150620994035402981440) (lf 104466155454634) (lf 104466155454634)) (node (lf 55531914428452) (lf 6272568601973985820684) (lf 55531914428452) (lf 55531914428452)) (node (lf 918828887084204043) (lf 8781560015069509140550) (lf 918828887084204043) (lf 918828887084204043))) (node (node (lf 53328528777241) (lf 123156845821996) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747322053) (lf 9150593983432754987092) (lf 117111747322053) (lf 117111747322053)) (node (lf 62129856913489) (lf 7010483406417541988374) (lf 62129856913489) (lf 62129856913489)) (lf 954868683447631936))) (node (node (node (lf 2483134469) (lf 1117019160754192486) (lf 2483134469) (lf 2483134469)) (node (lf 102816082649251) (lf 12482723894) (lf 102816082649251) (lf 102816082649251)) (node (lf 130305886822541) (lf 1103472078725873686) (lf 130305886822541) (lf 130305886822541)) (node (lf 3244301) (lf 7969759141945038684196) (lf 3244301) (lf 3244301))) (node (node (lf 1433745) (lf 1008918473160097816) (lf 1433745) (lf 1433745)) (node (lf 12953460909) (lf 8265042167208377647162) (lf 12953460909) (lf 12953460909)) (node (lf 136903762026697) (lf 16442523728) (lf 136903762026697) (lf 136903762026697)) (node (lf 3318163) (lf 909820590197129258) (lf 3318163) (lf 3318163))) (node (node (lf 48380659310614) (lf 7822230229749414133804) (lf 48380659310614) (lf 48380659310614)) (node (lf 864796144299262110) (lf 126457259802696) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 135805726941383) (lf 6272631652368769122316) (lf 135805726941383) (lf 135805726941383)) (lf 1116987274648551468)) (node (node (lf 1008894837821505680) (lf 918833285130797108) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 56630151028807) (lf 131956428636256) (lf 56630151028807) (lf 56630151028807)) (node (lf 974899) (lf 7969876227838769135638) (lf 974899) (lf 974899)) (lf 109960491647048))) (node (node (node (lf 581639) (lf 864785690750451736) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 1008916274136809526) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 1103475378200330276) (lf 7449731143) (lf 7449731143)) (node (lf 3293467) (lf 891802891542118436) (lf 3293467) (lf 3293467))) (node (node (lf 5435957261) (lf 125351037190168) (lf 5435957261) (lf 5435957261)) (node (lf 12550840499) (lf 8855464078357723643962) (lf 12550840499) (lf 12550840499)) (node (lf 123160269275294) (lf 6125039683181291503624) (lf 123160269275294) (lf 123160269275294)) (node (lf 105562444922904) (lf 104465953521726) (lf 105562444922904) (lf 105562444922904))) (node (node (lf 18143888236557) (lf 94565113970732) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 116561923440716) (lf 1597507) (lf 1597507)) (node (lf 66528037642341) (lf 8781415867995595816972) (lf 66528037642341) (lf 66528037642341)) (lf 1080962875944468532)) (node (node (lf 15235113123) (lf 8486367063997741006900) (lf 15235113123) (lf 15235113123)) (node (lf 57729259987013) (lf 1117018059967332442) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007269) (lf 7010528444612839030810) (lf 2007269) (lf 2007269)) (lf 112159515033676)))) (node (node (node (node (lf 548869) (lf 15435874315) (lf 548869) (lf 548869)) (node (lf 10846928735012479320070) (lf 8265096207105371308084) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 119310502125705) (lf 1103466580228128776) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007277) (lf 7453250305681208459296) (lf 2007277) (lf 2007277))) (node (node (lf 1269899) (lf 112155286749208) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 1080980466318344246) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 134702523875376) (lf 6107603027) (lf 6107603027)) (node (lf 3211569) (lf 7969876236634862157862) (lf 3211569) (lf 3211569))) (node (node (lf 10403111059) (lf 1035913683047727132) (lf 10403111059) (lf 10403111059)) (node (lf 16711622837) (lf 131954281152576) (lf 16711622837) (lf 16711622837)) (node (lf 7181492323) (lf 891787498379329544) (lf 7181492323) (lf 7181492323)) (node (lf 85771235835932) (lf 891820485338775620) (lf 85771235835932) (lf 85771235835932))) (node (node (lf 10805829787) (lf 9150485875051465343020) (lf 10805829787) (lf 10805829787)) (node (lf 55531042086981) (lf 126458065109076) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129856897071) (lf 891789697402585100) (lf 62129856897071) (lf 62129856897071)) (lf 12483387450))) (node (node (node (lf 1597575) (lf 136348770959450) (lf 1597575) (lf 1597575)) (node (lf 101166882275492) (lf 98963160776756) (lf 101166882275492) (lf 101166882275492)) (node (lf 112163810721930) (lf 1103464381473275916) (lf 112163810721930) (lf 112163810721930)) (node (lf 3260675) (lf 7969885240535582031904) (lf 3260675) (lf 3260675))) (node (node (lf 7526974222789667537028) (lf 105560230330392) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62126769446957) (lf 1035951066443415606) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526963769429) (lf 134702925938750) (lf 66526963769429) (lf 66526963769429)) (node (lf 3342663) (lf 8781442906086034505770) (lf 3342663) (lf 3342663))) (node (node (lf 954862087519223940) (lf 136349911810076) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 855786745484361882) (lf 112163608428616) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1099008066820260004) (lf 5903651734897633214476) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 11543863340) (lf 8781623065464292442182) (lf 11543863340) (lf 11543863340))) (node (node (lf 87045020344130017658339344) (lf 94565114265644) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 117111478853765) (lf 1035944469642133588) (lf 117111478853765) (lf 117111478853765)) (node (lf 62129789796432) (lf 8781370837496880168982) (lf 62129789796432) (lf 62129789796432)) (lf 105562445135936))) (node (node (node (lf 1122437) (lf 136348770959466) (lf 1122437) (lf 1122437)) (node (lf 837764100167843978) (lf 918839882200645686) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 129756131049612) (lf 134700241387542) (lf 129756131049612) (lf 129756131049612)) (node (lf 3162383) (lf 7453277329477995986980) (lf 3162383) (lf 3162383))) (node (node (lf 1695883) (lf 14227767320) (lf 1695883) (lf 1695883)) (node (lf 132504104607917) (lf 112162668904506) (lf 132504104607917) (lf 132504104607917)) (node (lf 136354476007636) (lf 134706147213416) (lf 136354476007636) (lf 136354476007636)) (node (lf 3342697) (lf 972878686393663536) (lf 3342697) (lf 3342697))) (node (node (lf 50031738724379) (lf 8412526040109193527340) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362584096) (lf 1117002666804461640) (lf 4362584096) (lf 4362584096)) (node (lf 1108016365720846534) (lf 738667311682322444) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 900818890580885556)) (node (node (lf 1335331) (lf 1008905279020384308) (lf 1335331) (lf 1335331)) (node (lf 113812943986883) (lf 131956697071716) (lf 113812943986883) (lf 113812943986883)) (node (lf 64877763379250) (lf 891795196571336726) (lf 64877763379250) (lf 64877763379250)) (lf 1080973870792310856))) (node (node (node (lf 1630343) (lf 11543085080) (lf 1630343) (lf 1630343)) (node (lf 130303739125901) (lf 1080973869248479286) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714443) (lf 134701180911652) (lf 16040714443) (lf 16040714443)) (node (lf 3244321) (lf 972867685371740196) (lf 3244321) (lf 3244321))) (node (node (lf 3288604689) (lf 123152416636952) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 7822320312737077985344) (lf 12550824083) (lf 12550824083)) (node (lf 53332689952801) (lf 720650712538939400) (lf 53332689952801) (lf 53332689952801)) (node (lf 116557561364504) (lf 972885284000301124) (lf 116557561364504) (lf 116557561364504))) (node (node (lf 10805813403) (lf 7527136367765052981292) (lf 10805813403) (lf 10805813403)) (node (lf 5570617411) (lf 9150539935839179931724) (lf 5570617411) (lf 5570617411)) (node (lf 13282196226605860044872) (lf 7969786150348663422988) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 116557292929078)) (node (node (lf 10773132750418740527108) (lf 7822320306140008218676) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120453641) (lf 1026943867457142880) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121147495) (lf 972878684917268506) (lf 8121147495) (lf 8121147495)) (lf 1117004867103031372)))) (node (node (node (node (lf 286739) (lf 16107044875) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 8855392017465150701620) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 972888033719779464) (lf 1103475376321282056) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16577716415) (lf 792721500716531744) (lf 16577716415) (lf 16577716415))) (node (node (lf 24740957921293) (lf 123151745204248) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702695) (lf 15301640246) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 134701986218032) (lf 1744981) (lf 1744981)) (node (lf 3326257) (lf 891803992664358950) (lf 3326257) (lf 3326257))) (node (node (lf 14161240211) (lf 8486367050803601473564) (lf 14161240211) (lf 14161240211)) (node (lf 34638576050203) (lf 8486511185782886891584) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007363) (lf 909801898499457032) (lf 15504007363) (lf 15504007363)) (node (lf 1080949681804935196) (lf 972885277557784644) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 10671579287) (lf 9150503889449974857772) (lf 10671579287) (lf 10671579287)) (node (lf 97926681115941660810297348) (lf 1008922871206723668) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132507192058063) (lf 909804097522712588) (lf 132507192058063) (lf 132507192058063)) (lf 1035930178205564986))) (node (node (node (lf 1335443) (lf 1080987065200279648) (lf 1335443) (lf 1335443)) (node (lf 101166882259080) (lf 8855446060660679245876) (lf 101166882259080) (lf 101166882259080)) (node (lf 44535388921869) (lf 1103478675124649996) (lf 44535388921869) (lf 44535388921869)) (node (lf 3178761) (lf 1071944679627227168) (lf 3178761) (lf 3178761))) (node (node (lf 139275) (lf 13422362648) (lf 139275) (lf 139275)) (node (lf 91882494649641645491191824) (lf 126450951569462) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526426865689) (lf 134703328591940) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178833) (lf 101166479114282) (lf 3178833) (lf 3178833))) (node (node (lf 86871553228934) (lf 8855446047466539712540) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638576148511) (lf 954873078205808712) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892455) (lf 7453178237092054122508) (lf 1892455) (lf 1892455)) (node (lf 1008900883859898412) (lf 1071967769371410506) (lf 1008900883859898412) (lf 1008900883859898412))) (node (node (lf 106113677910173) (lf 8486511174787770613804) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377182341) (lf 9150666041026793046100) (lf 125908377182341) (lf 125908377182341)) (node (lf 132507192107185) (lf 828753600967917590) (lf 132507192107185) (lf 132507192107185)) (lf 105562445267008))) (node (node (node (lf 11074117765) (lf 900805692213133336) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 1035933474257109046) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 1103472079396962336) (lf 5436465227) (lf 5436465227)) (node (lf 3326223) (lf 882806693040783396) (lf 3326223) (lf 3326223))) (node (node (lf 1433759) (lf 1117009263874179096) (lf 1433759) (lf 1433759)) (node (lf 16174686353) (lf 123157785346106) (lf 16174686353) (lf 16174686353)) (node (lf 51683154083914) (lf 6493884492663606050824) (lf 51683154083914) (lf 51683154083914)) (node (lf 3252619) (lf 882802289357127728) (lf 3252619) (lf 3252619))) (node (node (lf 102814874558611) (lf 9150395803058917769260) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691389089) (lf 1026930673317609544) (lf 106115691389089) (lf 106115691389089)) (node (lf 1108016365720617126) (lf 6494019602851450667020) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 12080701492)) (node (node (lf 11208532131) (lf 837768493851426868) (lf 11208532131) (lf 11208532131)) (node (lf 927851487757353094) (lf 16643981418) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2023651) (lf 6272613645666841002010) (lf 2023651) (lf 2023651)) (lf 954875280517398604))) (node (node (node (lf 9740205138888510980100) (lf 94565113888792) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 792728653582860428) (lf 112156226453558) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1071978770998051014) (lf 134702523793446) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3195173) (lf 828755801064947750) (lf 3195173) (lf 3195173))) (node (node (lf 10805715085) (lf 1117018059967332376) (lf 10805715085) (lf 10805715085)) (node (lf 434226) (lf 8855337980866691924032) (lf 434226) (lf 434226)) (node (lf 53332622835744) (lf 6493992579054663139336) (lf 53332622835744) (lf 53332622835744)) (node (lf 123154631229464) (lf 1071965575314260038) (lf 123154631229464) (lf 123154631229464))) (node (node (lf 87971467575436) (lf 864785693569187884) (lf 87971467575436) (lf 87971467575436)) (node (lf 15235326147) (lf 131955086458956) (lf 15235326147) (lf 15235326147)) (node (lf 60480320978986) (lf 891813890684928012) (lf 60480320978986) (lf 60480320978986)) (lf 1138742)) (node (node (lf 15369281699) (lf 8412616116499787612212) (lf 15369281699) (lf 15369281699)) (node (lf 48933703852101) (lf 1117015860944126048) (lf 48933703852101) (lf 48933703852101)) (node (lf 16712130791) (lf 882790196339834906) (lf 16712130791) (lf 16712130791)) (lf 1008922873824018516)))) (node (node (node (node (lf 1106053) (lf 16644137080) (lf 1106053) (lf 1106053)) (node (lf 12416589991) (lf 125356405981236) (lf 12416589991) (lf 12416589991)) (node (lf 58829979623499) (lf 1103489669972656136) (lf 58829979623499) (lf 58829979623499)) (node (lf 16510599358) (lf 972878685319921696) (lf 16510599358) (lf 16510599358))) (node (node (lf 81000834017446539126980612) (lf 136347495350296) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 16643981366) (lf 12819226795) (lf 12819226795)) (node (lf 5906276420) (lf 134702926594110) (lf 5906276420) (lf 5906276420)) (node (lf 3195205) (lf 91266445082662) (lf 3195205) (lf 3195205))) (node (node (lf 12147990661) (lf 7822320292945868685340) (lf 12147990661) (lf 12147990661)) (node (lf 105015911276715) (lf 1026926275271098432) (lf 105015911276715) (lf 105015911276715)) (node (lf 55531981545509) (lf 972852293282758664) (lf 55531981545509) (lf 55531981545509)) (node (lf 837764098019508268) (lf 999906876395864132) (lf 837764098019508268) (lf 837764098019508268))) (node (node (lf 14966579351) (lf 954857686116761644) (lf 14966579351) (lf 14966579351)) (node (lf 125907571876035) (lf 1117009263874228308) (lf 125907571876035) (lf 125907571876035)) (node (lf 16040911055) (lf 6272586621870053474326) (lf 16040911055) (lf 16040911055)) (lf 900825487650652224))) (node (node (node (lf 1089541) (lf 1080989262411497483) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 1080962874132480052) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 43985633099788) (lf 134699570298892) (lf 43985633099788) (lf 43985633099788)) (node (lf 3293449) (lf 828755800930730020) (lf 3293449) (lf 3293449))) (node (node (lf 81605370723245044590002182) (lf 1080973869248479256) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132503030849709) (lf 7379562422871689527354) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526426767385) (lf 1103512763877933126) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293521) (lf 7969885246033140170794) (lf 3293521) (lf 3293521))) (node (node (lf 18143619768329) (lf 9150611967044938924060) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953575599) (lf 9150539933640156676168) (lf 12953575599) (lf 12953575599)) (node (lf 61029808136231) (lf 7453205258689818394636) (lf 61029808136231) (lf 61029808136231)) (node (lf 94565113888779) (lf 1071975465952804952) (lf 94565113888779) (lf 94565113888779))) (node (node (lf 123705863938193) (lf 9150620983040286703660) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670170696942895236) (lf 16643981402) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175186096) (lf 972878684648833046) (lf 16175186096) (lf 16175186096)) (lf 918844284206678088))) (node (node (node (lf 13221798021) (lf 85769020735512) (lf 13221798021) (lf 13221798021)) (node (lf 26391299309580) (lf 918844280247222326) (lf 26391299309580) (lf 26391299309580)) (node (lf 5302214727) (lf 1103486373048336416) (lf 5302214727) (lf 5302214727)) (node (lf 3293463) (lf 7305793448880598712356) (lf 3293463) (lf 3293463))) (node (node (lf 1187857) (lf 15435874328) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 102261695660090) (lf 3691421747) (lf 3691421747)) (node (lf 1826911) (lf 7305586267904576503816) (lf 1826911) (lf 1826911)) (node (lf 94567328481304) (lf 7969885249331675054128) (lf 94567328481304) (lf 94567328481304))) (node (node (lf 837756402579759242) (lf 11543167020) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 106115624272032) (lf 9150620998433449492552) (lf 106115624272032) (lf 106115624272032)) (node (lf 57731273498697) (lf 7453250294686092181516) (lf 57731273498697) (lf 57731273498697)) (lf 1008905281906409524)) (node (node (lf 11476983971) (lf 105565196386356) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177349128326) (lf 1117015860944044122) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1859763) (lf 6272640667264605274138) (lf 1859763) (lf 1859763)) (lf 1026932871938015243))) (node (node (node (lf 13490069641) (lf 918833285130780696) (lf 13490069641) (lf 13490069641)) (node (lf 1062946280693858444) (lf 112157300195382) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62128917192781) (lf 134701315129382) (lf 62128917192781) (lf 62128917192781)) (node (lf 3227943) (lf 882806693175001126) (lf 3227943) (lf 3227943))) (node (node (lf 11879587985) (lf 7084324429206577840156) (lf 11879587985) (lf 11879587985)) (node (lf 12148170917) (lf 116561118134336) (lf 12148170917) (lf 12148170917)) (node (lf 123709958062240) (lf 972878683709308936) (lf 123709958062240) (lf 123709958062240)) (node (lf 136348770959384) (lf 118759604551760) (lf 136348770959384) (lf 136348770959384))) (node (node (lf 4228128799) (lf 7822320301741961707564) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 9150593979034708475980) (lf 14161633475) (lf 14161633475)) (node (lf 16175177933) (lf 101164465848332) (lf 16175177933) (lf 16175177933)) (lf 131950724382774)) (node (node (lf 15369347237) (lf 9150485879449511854132) (lf 15369347237) (lf 15369347237)) (node (lf 48933166948361) (lf 1080989262411546724) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121139304) (lf 7231862355198526914592) (lf 8121139304) (lf 8121139304)) (lf 116557561544788))))) (node (node (node (node (node (lf 90117) (lf 15301927012) (lf 90117) (lf 90117)) (node (lf 125905692565637) (lf 9150503893848021368884) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745161) (lf 1117024657037197418) (lf 57730333745161) (lf 57730333745161)) (node (lf 1121531563521802424) (lf 747685504442744864) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 352267) (lf 98963160465432) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 1026937269984591926) (lf 7449485359) (lf 7449485359)) (node (lf 101553901350691461298454544) (lf 1103478677137915946) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3244331) (lf 999900283486847014) (lf 3244331) (lf 3244331))) (node (node (lf 1269907) (lf 810733701947621404) (lf 1269907) (lf 1269907)) (node (lf 34638307581975) (lf 12885639232) (lf 34638307581975) (lf 34638307581975)) (node (lf 6913040483) (lf 7969876220142187741192) (lf 6913040483) (lf 6913040483)) (node (lf 900805696709787676) (lf 7453376426261984362564) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 4228112407) (lf 8486403088396713525292) (lf 4228112407) (lf 4228112407)) (node (lf 46734412161093) (lf 14227816532) (lf 46734412161093) (lf 46734412161093)) (node (lf 1080994217999302828) (lf 882782498147827724) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 918836583665713163))) (node (node (node (lf 1138823) (lf 9329000538) (lf 1138823) (lf 1138823)) (node (lf 12416491657) (lf 1008905279020679220) (lf 12416491657) (lf 12416491657)) (node (lf 927853687049044106) (lf 1103503963624030216) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3195139) (lf 882793493264105504) (lf 3195139) (lf 3195139))) (node (node (lf 112710479093893) (lf 12885426200) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 131948912263222) (lf 1450033) (lf 1450033)) (node (lf 1098997070630109380) (lf 134704671424600) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3227975) (lf 7453277332776530870314) (lf 3227975) (lf 3227975))) (node (node (lf 116558702723204) (lf 9150503880653881835548) (lf 116558702723204) (lf 116558702723204)) (node (lf 104466155454618) (lf 1116998268758081600) (lf 104466155454618) (lf 104466155454618)) (node (lf 125909316706469) (lf 6493929530858903093260) (lf 125909316706469) (lf 125909316706469)) (node (lf 954857688331354156) (lf 972886377069412422) (lf 954857688331354156) (lf 954857688331354156))) (node (node (lf 53330676293661) (lf 125355869110316) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840344261) (lf 1026937270387376212) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129856913457) (lf 7305631311597431685142) (lf 62129856913457) (lf 62129856913457)) (lf 12886007872))) (node (node (node (lf 4630618117) (lf 131948912394251) (lf 4630618117) (lf 4630618117)) (node (lf 6862972516324592599178) (lf 1008908577555300406) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129756131049668) (lf 1103478675795738646) (lf 129756131049668) (lf 129756131049668)) (node (lf 3260685) (lf 765702103586127908) (lf 3260685) (lf 3260685))) (node (node (lf 1695889) (lf 1026932871938015256) (lf 1695889) (lf 1695889)) (node (lf 11879686289) (lf 8412616119798322495546) (lf 11879686289) (lf 11879686289)) (node (lf 136904298930377) (lf 134706147213392) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178857) (lf 972870984980430890) (lf 3178857) (lf 3178857))) (node (node (lf 48380659310600) (lf 98967589650476) (lf 48380659310600) (lf 48380659310600)) (node (lf 1581121) (lf 13422641224) (lf 1581121) (lf 1581121)) (node (lf 135805726941351) (lf 828752500785184780) (lf 135805726941351) (lf 135805726941351)) (lf 1116987274916986924)) (node (node (lf 1008911880453079196) (lf 954862082686631988) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12027628456416746422278) (lf 136354475212896) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 811091) (lf 882787997316579350) (lf 811091) (lf 811091)) (lf 1026930675263766600))) (node (node (node (lf 1122439) (lf 900814488306286616) (lf 1122439) (lf 1122439)) (node (lf 130304007577771) (lf 1026930672914726966) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449862223) (lf 1103478676735262756) (lf 7449862223) (lf 7449862223)) (node (lf 3326235) (lf 7969885242734605287460) (lf 3326235) (lf 3326235))) (node (node (lf 2214731785) (lf 136347495645208) (lf 2214731785) (lf 2214731785)) (node (lf 12148170915) (lf 9150611983537613340730) (lf 12148170915) (lf 12148170915)) (node (lf 1843297) (lf 828750301493461000) (lf 1843297) (lf 1843297)) (node (lf 109960491499544) (lf 1071961177267748926) (lf 109960491499544) (lf 109960491499544))) (node (node (lf 2147721242) (lf 1116987273641377836) (lf 2147721242) (lf 2147721242)) (node (lf 4765294659) (lf 954875277229064268) (lf 4765294659) (lf 4765294659)) (node (lf 62129454227529) (lf 828759097855049740) (lf 62129454227529) (lf 62129454227529)) (lf 1116991672963498036)) (node (node (lf 8338730055520019054755) (lf 864790091615698996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 40136939708425) (lf 1117019159478976602) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007253) (lf 7453250302382673575962) (lf 2007253) (lf 2007253)) (lf 1080976068271767563)))) (node (node (node (node (lf 155659) (lf 868363) (lf 155659) (lf 155659)) (node (lf 10847144907794593103878) (lf 8412670159695316156468) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119310502109321) (lf 1103469878763061256) (lf 119310502109321) (lf 119310502109321)) (node (lf 1999084) (lf 765699902952259616) (lf 1999084) (lf 1999084))) (node (node (lf 1400971) (lf 116553870131224) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 1117009263874179126) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 1103489672657010736) (lf 14295916739) (lf 14295916739)) (node (lf 3244337) (lf 882796793409601574) (lf 3244337) (lf 3244337))) (node (node (lf 12013723795) (lf 7379562406379015110684) (lf 12013723795) (lf 12013723795)) (node (lf 16711688377) (lf 136352327729216) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 7969885227341442498568) (lf 15504023779) (lf 15504023779)) (node (lf 1026906486276390940) (lf 909834882237677636) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 10805829783) (lf 7822338316140471222316) (lf 10805829783) (lf 10805829783)) (node (lf 46734412128261) (lf 14227947604) (lf 46734412128261) (lf 46734412128261)) (node (lf 61030076833839) (lf 891789699013197836) (lf 61030076833839) (lf 61030076833839)) (lf 102263910252602))) (node (node (node (lf 1204363) (lf 1026943867054456843) (lf 1204363) (lf 1204363)) (node (lf 96768164659336) (lf 1080962874132348980) (lf 96768164659336) (lf 96768164659336)) (node (lf 113263322349706) (lf 1103472078054785036) (lf 113263322349706) (lf 113263322349706)) (node (lf 3318163) (lf 891800694129475616) (lf 3318163) (lf 3318163))) (node (node (lf 7527046280383705464964) (lf 1080969471201902616) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446929) (lf 1080987063388209206) (lf 62126769446929) (lf 62126769446929)) (node (lf 53332287332377) (lf 1103490773510832196) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162443) (lf 909828291207708714) (lf 3162443) (lf 3162443))) (node (node (lf 116560313417860) (lf 8412724189696705167388) (lf 116560313417860) (lf 116560313417860)) (node (lf 1564735) (lf 918844282260521032) (lf 1564735) (lf 1564735)) (node (lf 1099004218327990436) (lf 6272586616372495335436) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 94567060422700) (lf 972888576092667978) (lf 94567060422700) (lf 94567060422700))) (node (node (lf 87046200935750735069642768) (lf 1080958476085837868) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907571875973) (lf 9150621005030519259220) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129789796400) (lf 6272631657866327261206) (lf 62129789796400) (lf 62129789796400)) (lf 1026926274868150283))) (node (node (node (lf 11074084997) (lf 1117024658043895920) (lf 11074084997) (lf 11074084997)) (node (lf 837765199679471754) (lf 954868679756480566) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1062962225558880396) (lf 1103500666028621846) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3211535) (lf 7969786163542802956324) (lf 3211535) (lf 3211535))) (node (node (lf 1302663) (lf 116554273030168) (lf 1302663) (lf 1302663)) (node (lf 132503030833297) (lf 9150503897146556252218) (lf 132503030833297) (lf 132503030833297)) (node (lf 136354006204616) (lf 5903588682303826657288) (lf 136354006204616) (lf 136354006204616)) (node (lf 3162479) (lf 101166881767472) (lf 3162479) (lf 3162479))) (node (node (lf 85231410240267290920763402) (lf 8486313016404165951532) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738289045536) (lf 1008916274808094792) (lf 35738289045536) (lf 35738289045536)) (node (lf 1108016365720846502) (lf 6272640659568023879692) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 900818890849321012)) (node (node (lf 2617548835) (lf 98963160481844) (lf 2617548835) (lf 2617548835)) (node (lf 127007083520195) (lf 136354743648356) (lf 127007083520195) (lf 127007083520195)) (node (lf 2023669) (lf 7969903249436533407766) (lf 2023669) (lf 2023669)) (lf 1117002667811340360))) (node (node (node (lf 1122313) (lf 94564040146968) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 1117002666804314166) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 1103500666968145956) (lf 14966972615) (lf 14966972615)) (node (lf 3277089) (lf 90166933454884) (lf 3277089) (lf 3277089))) (node (node (lf 5436088337) (lf 1080987063388209176) (lf 5436088337) (lf 5436088337)) (node (lf 837768498751226002) (lf 109964048269376) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53332287299617) (lf 8191075019440519381000) (lf 53332287299617) (lf 53332287299617)) (node (lf 1105944) (lf 909835988728627270) (lf 1105944) (lf 1105944))) (node (node (lf 88521223397517) (lf 105564659515436) (lf 88521223397517) (lf 88521223397517)) (node (lf 13356277955) (lf 123158993305676) (lf 13356277955) (lf 13356277955)) (node (lf 13282196226605860028488) (lf 792710507210866700) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 116557561364534)) (node (node (lf 10773348923200854310916) (lf 109963242962996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57730333745223) (lf 9150612004428334268512) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121147447) (lf 101165405372442) (lf 8121147447) (lf 8121147447)) (lf 14228185172)))) (node (node (node (node (lf 548883) (lf 16107266160) (lf 548883) (lf 548883)) (node (lf 11879637157) (lf 9150539922645040398388) (lf 11879637157) (lf 11879637157)) (node (lf 118760746303624) (lf 1103478674856214536) (lf 118760746303624) (lf 118760746303624)) (node (lf 16040845503) (lf 792721502327144480) (lf 16040845503) (lf 16040845503))) (node (node (lf 42334217805837) (lf 126450682740760) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819243183) (lf 15435874358) (lf 12819243183) (lf 12819243183)) (node (lf 48384216547396) (lf 1103500667773452336) (lf 48384216547396) (lf 48384216547396)) (node (lf 3277119) (lf 7969903258232626429990) (lf 3277119) (lf 3277119))) (node (node (lf 12147990675) (lf 864776897476165660) (lf 12147990675) (lf 12147990675)) (node (lf 34088820293674) (lf 1008911876761583680) (lf 34088820293674) (lf 34088820293674)) (node (lf 15504007331) (lf 972852292208951304) (lf 15504007331) (lf 15504007331)) (node (lf 1116978478823964700) (lf 999906875724660804) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 12819095707) (lf 116559775957036) (lf 12819095707) (lf 12819095707)) (node (lf 97926681115943860034904068) (lf 1026937269984641108) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 132507192058031) (lf 8781559983183671934988) (lf 132507192058031) (lf 132507192058031)) (lf 102263910383674))) (node (node (node (lf 1597587) (lf 1117015862219309152) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 9150593965840568942644) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 1103486371706159116) (lf 42336231399437) (lf 42336231399437)) (node (lf 3211529) (lf 6272640672762163413028) (lf 3211529) (lf 3211529))) (node (node (lf 253963) (lf 1008916274136809496) (lf 253963) (lf 253963)) (node (lf 11216124835161333678096) (lf 131948912394294) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526963769417) (lf 134703462613062) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211601) (lf 7453340383171314171946) (lf 3211601) (lf 3211601))) (node (node (lf 86871553228934) (lf 9150593952646429409308) (lf 86871553228934) (lf 86871553228934)) (node (lf 11732412989545260630046) (lf 8265096218100487585864) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 61029942616135) (lf 693631315408535564) (lf 61029942616135) (lf 61029942616135)) (node (lf 1026915279751708683) (lf 118754235842640) (lf 1026915279751708683) (lf 1026915279751708683))) (node (node (lf 123705863954589) (lf 9150593961442522431532) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412670172896167502018) (lf 15033172058) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175186156) (lf 6494019608349008805910) (lf 16175186156) (lf 16175186156)) (lf 1080969473014235200))) (node (node (node (lf 13221601413) (lf 10469212184) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 105560230330422) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 1103473178908606496) (lf 5436465223) (lf 5436465223)) (node (lf 3162391) (lf 909828290805055524) (lf 3162391) (lf 3162391))) (node (node (lf 1695903) (lf 737304) (lf 1695903) (lf 1695903)) (node (lf 132504104607889) (lf 12483117114) (lf 132504104607889) (lf 132504104607889)) (node (lf 51683154083866) (lf 7453115184498247565320) (lf 51683154083866) (lf 51683154083866)) (node (lf 3187075) (lf 7969876242132420296752) (lf 3187075) (lf 3187075))) (node (node (lf 102815008776339) (lf 900814488306368556) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691323553) (lf 8855464086054305038408) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870067985174806694) (lf 828755799320117260) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 12080021515)) (node (node (lf 11476967587) (lf 7379562419573154644020) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 136355548954736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2023635) (lf 7453205266386399789082) (lf 2023635) (lf 2023635)) (lf 112159514902604))) (node (node (node (lf 9740205143287027277830) (lf 1080958476085461016) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1062946280693907620) (lf 1008918473160097846) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192783) (lf 1103486373450989606) (lf 62128917192783) (lf 62128917192783)) (node (lf 3227941) (lf 7453250308979743342630) (lf 3227941) (lf 3227941))) (node (node (lf 11879456909) (lf 1117019159478976536) (lf 11879456909) (lf 11879456909)) (node (lf 3557179428) (lf 9150485886046581620800) (lf 3557179428) (lf 3557179428)) (node (lf 53332220182560) (lf 828753600028393480) (lf 53332220182560) (lf 53332220182560)) (node (lf 125353654517784) (lf 111063023091786) (lf 125353654517784) (lf 125353654517784))) (node (node (lf 1302559) (lf 8855301941074556616748) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 136353133035596) (lf 13624729795) (lf 13624729795)) (node (lf 60480320782378) (lf 909828289194442764) (lf 60480320782378) (lf 60480320782378)) (lf 9328869430)) (node (node (lf 125905692565667) (lf 8486403092794760036404) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874309) (lf 9150666047623862812768) (lf 57729796874309) (lf 57729796874309)) (node (lf 2023655) (lf 7969903251635556663322) (lf 2023655) (lf 2023655)) (lf 1008922874092453972)))) (node (node (node (node (lf 1138821) (lf 123154631229530) (lf 1138821) (lf 1138821)) (node (lf 11879637129) (lf 126455917625396) (lf 11879637129) (lf 11879637129)) (node (lf 58829979639883) (lf 1103490769484300296) (lf 58829979639883) (lf 58829979639883)) (node (lf 15973728446) (lf 101165808025632) (lf 15973728446) (lf 15973728446))) (node (node (lf 81000834017453136398098442) (lf 900822184887795736) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040452267) (lf 123151745499190) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530437) (lf 134703329247300) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227973) (lf 972868785957175334) (lf 3227973) (lf 3227973))) (node (node (lf 14295474309) (lf 109961632350236) (lf 14295474309) (lf 14295474309)) (node (lf 105015911276699) (lf 8855464081656258527296) (lf 105015911276699) (lf 105015911276699)) (node (lf 57731139018789) (lf 999873891047030792) (lf 57731139018789) (lf 57731139018789)) (node (lf 864785690750451723) (lf 909835981749305414) (lf 864785690750451723) (lf 864785690750451723))) (node (node (lf 14966841503) (lf 8855392013067104190508) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289283) (lf 8486511196778003169364) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040911023) (lf 828747003898052630) (lf 16040911023) (lf 16040911023)) (lf 918839882200645643))) (node (node (node (lf 872488965) (lf 1117018061242564708) (lf 872488965) (lf 872488965)) (node (lf 96218878664867) (lf 1116991671688314932) (lf 96218878664867) (lf 96218878664867)) (node (lf 42336164282380) (lf 134699570495500) (lf 42336164282380) (lf 42336164282380)) (node (lf 3326217) (lf 7010528450110397169700) (lf 3326217) (lf 3326217))) (node (node (lf 1187979) (lf 1117002666804314136) (lf 1187979) (lf 1187979)) (node (lf 12953460911) (lf 9150449853951027707962) (lf 12953460911) (lf 12953460911)) (node (lf 12691792317210304249880) (lf 134703731048522) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3342673) (lf 909820588586516522) (lf 3342673) (lf 3342673))) (node (node (lf 48930482233367) (lf 9150666010240467468316) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953575583) (lf 13422510152) (lf 12953575583) (lf 12953575583)) (node (lf 131407143526599) (lf 720652911562194956) (lf 131407143526599) (lf 131407143526599)) (lf 94567328989228)) (node (node (lf 123708011454621) (lf 1116987273641803820) (lf 123708011454621) (lf 123708011454621)) (node (lf 8412670172895966150788) (lf 125359358771296) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175169712) (lf 101165136936982) (lf 16175169712) (lf 16175169712)) (lf 954873081494143048))) (node (node (node (lf 73735) (lf 1080949679992307736) (lf 73735) (lf 73735)) (node (lf 24741830492172) (lf 954873077803057206) (lf 24741830492172) (lf 24741830492172)) (node (lf 6375989323) (lf 134700912476192) (lf 6375989323) (lf 6375989323)) (node (lf 3326231) (lf 882795692287361060) (lf 3326231) (lf 3326231))) (node (node (lf 1140957193) (lf 868376) (lf 1140957193) (lf 1140957193)) (node (lf 3959857203) (lf 8412724206189379584058) (lf 3959857203) (lf 3959857203)) (node (lf 53332690034719) (lf 7231817306008113594376) (lf 53332690034719) (lf 53332690034719)) (node (lf 98965375057944) (lf 891809490222497840) (lf 98965375057944) (lf 98965375057944))) (node (node (lf 837755303000948874) (lf 94564040228908) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 106115624206496) (lf 1080973869248757832) (lf 106115624206496) (lf 106115624206496)) (node (lf 66528037642343) (lf 765688907835981836) (lf 66528037642343) (lf 66528037642343)) (lf 1026919680415924276)) (node (node (lf 12013854883) (lf 864790090541957172) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 1035953265466703962) (lf 1646665) (lf 1646665)) (node (lf 1728691) (lf 828753601236353050) (lf 1728691) (lf 1728691)) (lf 1026932874555457612))) (node (node (node (lf 900799099506311300) (lf 954862082686615576) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 1117004865827602486) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 1103500667102363686) (lf 62128917192777) (lf 62128917192777)) (node (lf 3260711) (lf 891813892429758502) (lf 3260711) (lf 3260711))) (node (node (lf 792721505079361672) (lf 8264916049926136627228) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12416622757) (lf 954868680159297600) (lf 12416622757) (lf 12416622757)) (node (lf 15101313184) (lf 101164197412872) (lf 15101313184) (lf 15101313184)) (node (lf 774704907143184412) (lf 130854232637520) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 6375612447) (lf 109962706092076) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 9150611993433217990732) (lf 15235375299) (lf 15235375299)) (node (lf 16175177901) (lf 1071957875780075532) (lf 16175177901) (lf 16175177901)) (lf 136348502523958)) (node (node (lf 12148056197) (lf 112162266251316) (lf 12148056197) (lf 12148056197)) (node (lf 57729259970569) (lf 1117018059967381604) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121139288) (lf 738678305187987488) (lf 8121139288) (lf 8121139288)) (lf 1080980468130512980))))) (node (node (node (node (node (lf 155653) (lf 15301959780) (lf 155653) (lf 155653)) (node (lf 125906229436549) (lf 116560312827956) (lf 125906229436549) (lf 125906229436549)) (node (lf 119310502125765) (lf 1103458883646619656) (lf 119310502125765) (lf 119310502125765)) (node (lf 1121531563521802424) (lf 747685506053357600) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 614411) (lf 1080962874132037656) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 1035944469373550646) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461164236816) (lf 134701583564842) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3309867) (lf 101166210678822) (lf 3309867) (lf 3309867))) (node (node (lf 1466515) (lf 900805692213346332) (lf 1466515) (lf 1466515)) (node (lf 12953526453) (lf 123158187999296) (lf 12953526453) (lf 12953526453)) (node (lf 7181475939) (lf 8191237149027105013768) (lf 7181475939) (lf 7181475939)) (node (lf 918820095219302428) (lf 891820483728162884) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 6375596055) (lf 900814490588217388) (lf 6375596055) (lf 6375596055)) (node (lf 55530505183301) (lf 123159530176596) (lf 55530505183301) (lf 55530505183301)) (node (lf 1957999) (lf 882782499758440460) (lf 1957999) (lf 1957999)) (lf 918836587893719098))) (node (node (node (lf 1204359) (lf 131950455947354) (lf 1204359) (lf 1204359)) (node (lf 12416589961) (lf 1026919677798596660) (lf 12416589961) (lf 12416589961)) (node (lf 927853687049044106) (lf 134699302060040) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 3227907) (lf 882793494874718240) (lf 3227907) (lf 3227907))) (node (node (lf 112711552966797) (lf 1008911876090232856) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416622125) (lf 136347495645238) (lf 35737416622125) (lf 35737416622125)) (node (lf 1777753) (lf 16443179112) (lf 1777753) (lf 1777753)) (node (lf 3260743) (lf 7969786166841337839658) (lf 3260743) (lf 3260743))) (node (node (lf 116560313417874) (lf 10469851164) (lf 116560313417874) (lf 116560313417874)) (node (lf 104466155389082) (lf 9150666030031676768320) (lf 104466155389082) (lf 104466155389082)) (node (lf 130307497435301) (lf 828744804203675660) (lf 130307497435301) (lf 130307497435301)) (node (lf 11543830572) (lf 108858631127110) (lf 11543830572) (lf 11543830572))) (node (node (lf 35736342700049) (lf 131952938975276) (lf 35736342700049) (lf 35736342700049)) (node (lf 112713432342661) (lf 8855464092651374805076) (lf 112713432342661) (lf 112713432342661)) (node (lf 62129856716849) (lf 8191075027137100775446) (lf 62129856716849) (lf 62129856716849)) (lf 12886040640))) (node (node (node (lf 4630814725) (lf 131950724382826) (lf 4630814725) (lf 4630814725)) (node (lf 783720904639398026) (lf 1116994970222805046) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 112713499443340) (lf 134702523662358) (lf 112713499443340) (lf 112713499443340)) (node (lf 3293453) (lf 8781415881189735350308) (lf 3293453) (lf 3293453))) (node (node (lf 1302667) (lf 1080976068271767576) (lf 1302667) (lf 1302667)) (node (lf 16174686381) (lf 8855337977568157040698) (lf 16174686381) (lf 16174686381)) (node (lf 1117015867454554312) (lf 134704670769240) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3228009) (lf 909828291610361904) (lf 3228009) (lf 3228009))) (node (node (lf 1269787) (lf 810742496966901804) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 131954818023496) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143297191) (lf 7453223273088327909388) (lf 131407143297191) (lf 131407143297191)) (lf 98965375074356)) (node (node (lf 1008911880453079184) (lf 12080037940) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 98531217785703672605851654) (lf 126459138850916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811059) (lf 891795194960723990) (lf 811059) (lf 811059)) (lf 1026930672914726923))) (node (node (node (lf 1237127) (lf 918828887084204056) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 1035937872303685686) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 134702523777060) (lf 13893198023) (lf 13893198023)) (node (lf 3178785) (lf 891802893152731172) (lf 3178785) (lf 3178785))) (node (node (lf 3288473609) (lf 1026943867054456856) (lf 3288473609) (lf 3288473609)) (node (lf 12148170899) (lf 1116994970223198266) (lf 12148170899) (lf 12148170899)) (node (lf 53332690018385) (lf 7010483398720960593928) (lf 53332690018385) (lf 53332690018385)) (node (lf 112159514787864) (lf 909834889216999492) (lf 112159514787864) (lf 112159514787864))) (node (node (lf 1946370060) (lf 9150422824656682041388) (lf 1946370060) (lf 1946370060)) (node (lf 5033730115) (lf 8265096220299510841420) (lf 5033730115) (lf 5033730115)) (node (lf 66527500738633) (lf 7010555458514021908492) (lf 66527500738633) (lf 66527500738633)) (lf 102263909990454)) (node (node (lf 1351717) (lf 8855301945472603127860) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 136347495776346) (lf 48933703852103) (lf 48933703852103)) (node (lf 2007221) (lf 765696606027989018) (lf 2007221) (lf 2007221)) (lf 1080976070084001868)))) (node (node (node (node (lf 286731) (lf 1138794) (lf 286731) (lf 286731)) (node (lf 15503515811) (lf 8486457135990288580660) (lf 15503515811) (lf 15503515811)) (node (lf 118760746303684) (lf 1103472077786349576) (lf 118760746303684) (lf 118760746303684)) (node (lf 16577847519) (lf 765699904562872352) (lf 16577847519) (lf 16577847519))) (node (node (lf 1663115) (lf 442392) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 737334) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 1103490772168654896) (lf 14295916691) (lf 14295916691)) (node (lf 3260721) (lf 7453376409769309945894) (lf 3260721) (lf 3260721))) (node (node (lf 14161207443) (lf 105563585773596) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261812) (lf 1116998268757950528) (lf 136352328261812) (lf 136352328261812)) (node (lf 15369789635) (lf 891787499989942280) (lf 15369789635) (lf 15369789635)) (node (lf 1035913685531148316) (lf 7969903274725300846660) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 12819112095) (lf 112161729380396) (lf 12819112095) (lf 12819112095)) (node (lf 97926090784102505085681668) (lf 131955623329876) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13503521126143398363182) (lf 909804095912099852) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 1026922976333217803))) (node (node (node (lf 1335435) (lf 1026943869671735392) (lf 1335435) (lf 1335435)) (node (lf 101166211170440) (lf 8486511179185817124916) (lf 101166211170440) (lf 101166211170440)) (node (lf 1679437) (lf 1103473177566429196) (lf 1679437) (lf 1679437)) (node (lf 3326211) (lf 87967910199328) (lf 3326211) (lf 3326211))) (node (node (lf 7527046286980976582794) (lf 1116998268757737496) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11215908654132681342992) (lf 1117015860944044086) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426865737) (lf 134703328395332) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195211) (lf 101166478917674) (lf 3195211) (lf 3195211))) (node (node (lf 84022336846697872777953286) (lf 8486511165991677591580) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356244535) (lf 9150503904843137646664) (lf 35738356244535) (lf 35738356244535)) (node (lf 9003074083391570215076) (lf 6493947545257412608012) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 94564040146955) (lf 111057654382666) (lf 94564040146955) (lf 94564040146955))) (node (node (lf 87046201075363972919820304) (lf 1116987273641672748) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125908377247941) (lf 1080980466318524500) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129789599792) (lf 6493992586751244533782) (lf 62129789599792) (lf 62129789599792)) (lf 1026926277485690944))) (node (node (node (lf 13221568645) (lf 1117024658312331376) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 12885426230) (lf 1417261) (lf 1417261)) (node (lf 129756131000460) (lf 134700241584150) (lf 129756131000460) (lf 129756131000460)) (node (lf 3244303) (lf 792723701350400036) (lf 3244303) (lf 3244303))) (node (node (lf 1433735) (lf 1008922871206674456) (lf 1433735) (lf 1433735)) (node (lf 12953460881) (lf 8265096210403906191418) (lf 12953460881) (lf 12953460881)) (node (lf 136354476007624) (lf 6051162634893771505672) (lf 136354476007624) (lf 136354476007624)) (node (lf 3285391) (lf 1071957878195994672) (lf 3285391) (lf 3285391))) (node (node (lf 85232590831888008332066826) (lf 810742498040643628) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362469408) (lf 9150593976835685220424) (lf 4362469408) (lf 4362469408)) (node (lf 1071983720075411622) (lf 828753600296828940) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 918833289358835764)) (node (node (lf 2885984291) (lf 1080962874132054068) (lf 2885984291) (lf 2885984291)) (node (lf 127007486189767) (lf 131956831289446) (lf 127007486189767) (lf 127007486189767)) (node (lf 2007267) (lf 82470352060438) (lf 2007267) (lf 2007267)) (lf 1117002668079775816))) (node (node (node (lf 9739988966106397196292) (lf 1008900880973791256) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130304007577741) (lf 954875276826345526) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714439) (lf 134701181108260) (lf 16040714439) (lf 16040714439)) (node (lf 3326241) (lf 972867686445547556) (lf 3326241) (lf 3326241))) (node (node (lf 5436219409) (lf 1117015860944044056) (lf 5436219409) (lf 5436219409)) (node (lf 1482805) (lf 8265042170506912530496) (lf 1482805) (lf 1482805)) (node (lf 53332622901328) (lf 720650714149552136) (lf 53332622901328) (lf 53332622901328)) (node (lf 9328869400) (lf 972886383511928902) (lf 9328869400) (lf 9328869400))) (node (node (lf 10537361549) (lf 864785692495446060) (lf 10537361549) (lf 10537361549)) (node (lf 13624713411) (lf 125358016593996) (lf 13624713411) (lf 13624713411)) (node (lf 61030076604459) (lf 855785093665898508) (lf 61030076604459) (lf 61030076604459)) (lf 442375)) (node (node (lf 11611185315) (lf 900818887560986676) (lf 11611185315) (lf 11611185315)) (node (lf 48933166964745) (lf 1035951066711900256) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798647) (lf 882790194729222170) (lf 7986798647) (lf 7986798647)) (lf 116557292978260)))) (node (node (node (node (lf 548899) (lf 16644104312) (lf 548899) (lf 548899)) (node (lf 12416508069) (lf 12080332852) (lf 12416508069) (lf 12416508069)) (node (lf 118760746287240) (lf 134702523547656) (lf 118760746287240) (lf 118760746287240)) (node (lf 16510730462) (lf 891813892027105312) (lf 16510730462) (lf 16510730462))) (node (node (lf 80999653353768227677749252) (lf 7113981976) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 868406) (lf 16040468655) (lf 16040468655)) (node (lf 5906276434) (lf 134701986414640) (lf 5906276434) (lf 5906276434)) (node (lf 3350935) (lf 909818391173873702) (lf 3350935) (lf 3350935))) (node (node (lf 14295474323) (lf 8855301932278463594524) (lf 14295474323) (lf 14295474323)) (node (lf 34088820293658) (lf 8855446067257749012544) (lf 34088820293658) (lf 34088820293658)) (node (lf 1035953273856082082) (lf 999873890375827464) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 810742499986800684) (lf 107759119499332) (lf 810742499986800684) (lf 810742499986800684))) (node (node (lf 14966579355) (lf 954857685043019820) (lf 14966579355) (lf 14966579355)) (node (lf 112713432342723) (lf 1035944469373599828) (lf 112713432342723) (lf 112713432342723)) (node (lf 16175194319) (lf 76972793921548) (lf 16175194319) (lf 16175194319)) (lf 1080966174479351866))) (node (node (node (lf 1597603) (lf 125351439925259) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 8855464075059188760628) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388872717) (lf 1103489670241091596) (lf 44535388872717) (lf 44535388872717)) (node (lf 3227913) (lf 828753601907441700) (lf 3227913) (lf 3227913))) (node (node (lf 385035) (lf 1026930672914726936) (lf 385035) (lf 385035)) (node (lf 11879702701) (lf 136347495776310) (lf 11879702701) (lf 11879702701)) (node (lf 53332287234073) (lf 1103500669249847366) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244369) (lf 7453367404769078444074) (lf 3244369) (lf 3244369))) (node (node (lf 10134634630) (lf 8486529180390187106332) (lf 10134634630) (lf 10134634630)) (node (lf 106115691405487) (lf 8486457146985404858440) (lf 106115691405487) (lf 106115691405487)) (node (lf 61029942616103) (lf 6272613637970259607564) (lf 61029942616103) (lf 61029942616103)) (node (lf 1026915282369413164) (lf 122052770775120) (lf 1026915282369413164) (lf 1026915282369413164))) (node (node (lf 123708011454623) (lf 8486529189186280128556) (lf 123708011454623) (lf 123708011454623)) (node (lf 7822338331541218279556) (lf 15301640282) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132507124990128) (lf 828755799991205910) (lf 132507124990128) (lf 132507124990128)) (lf 1116998269764829248))) (node (node (node (lf 1351813) (lf 1026906483658555416) (lf 1351813) (lf 1351813)) (node (lf 26941055082509) (lf 1080969471201902646) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 1103478676466827296) (lf 6376005711) (lf 6376005711)) (node (lf 3227927) (lf 101166076264484) (lf 3227927) (lf 3227927))) (node (node (lf 1695919) (lf 15033171992) (lf 1695919) (lf 1695919)) (node (lf 8855301943827497320592) (lf 131953878499386) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 51683154018330) (lf 5903633718300100444168) (lf 51683154018330) (lf 51683154018330)) (node (lf 3219847) (lf 882802290967740464) (lf 3219847) (lf 3219847))) (node (node (lf 6862900449933387776138) (lf 918828887084285996) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115288670369) (lf 9150611991234194735176) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129454243941) (lf 7010528436916257636364) (lf 62129454243941) (lf 62129454243941)) (lf 98965375369268)) (node (node (lf 12013838499) (lf 7527136372163099492404) (lf 12013838499) (lf 12013838499)) (node (lf 1035937878814244998) (lf 1026943867054456922) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2023603) (lf 6272631660065350516762) (lf 2023603) (lf 2023603)) (lf 1008918476045942860))) (node (node (node (lf 9731907717) (lf 1116987273641295896) (lf 9731907717) (lf 9731907717)) (node (lf 1062946280693907596) (lf 1026932871938015286) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53331750395977) (lf 1103489671985922086) (lf 53331750395977) (lf 53331750395977)) (node (lf 3162407) (lf 828759099599880230) (lf 3162407) (lf 3162407))) (node (node (lf 10805715081) (lf 136347495776280) (lf 10805715081) (lf 10805715081)) (node (lf 434212) (lf 7822338327135587500096) (lf 434212) (lf 434212)) (node (lf 123710025179297) (lf 6494019600652427411464) (lf 123710025179297) (lf 123710025179297)) (node (lf 9329000472) (lf 972888582535184458) (lf 9329000472) (lf 9329000472))) (node (node (lf 2214846491) (lf 9150449846254446313516) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 1117004865827717196) (lf 14161600707) (lf 14161600707)) (node (lf 58830449360938) (lf 101164465651724) (lf 58830449360938) (lf 58830449360938)) (lf 123154631229494)) (node (node (lf 125906229436579) (lf 900818888634728500) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120437257) (lf 8855473108646722584676) (lf 44535120437257) (lf 44535120437257)) (node (lf 2039929) (lf 84669375315994) (lf 2039929) (lf 2039929)) (lf 1026937272601968724)))) (node (node (node (node (lf 1204357) (lf 125351037190155) (lf 1204357) (lf 1204357)) (node (lf 12416508041) (lf 12080463924) (lf 12416508041) (lf 12416508041)) (node (lf 99739700883462732043010058) (lf 1103492968507588616) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135255903944894) (lf 1071957877122252832) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 95118293082253) (lf 12482723864) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226791) (lf 125351037190198) (lf 12819226791) (lf 12819226791)) (node (lf 14564368595) (lf 134703463465030) (lf 14564368595) (lf 14564368595)) (node (lf 3342661) (lf 828759099868315690) (lf 3342661) (lf 3342661))) (node (node (lf 14295670941) (lf 8265042150715703230492) (lf 14295670941) (lf 14295670941)) (node (lf 105015911211163) (lf 9150611986836148224064) (lf 105015911211163) (lf 105015911211163)) (node (lf 57181383442500) (lf 5903633720499123699724) (lf 57181383442500) (lf 57181383442500)) (node (lf 864785695783780396) (lf 7969903275824812474438) (lf 864785695783780396) (lf 864785695783780396))) (node (node (lf 1318945) (lf 9150539918246993887276) (lf 1318945) (lf 1318945)) (node (lf 125907840311491) (lf 1008922871877861460) (lf 125907840311491) (lf 125907840311491)) (node (lf 1080995317645164718) (lf 6125039690877872898070) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 918839886428602432))) (node (node (node (lf 2483101701) (lf 126453166194790) (lf 2483101701) (lf 2483101701)) (node (lf 102816082665643) (lf 9150666023434607001652) (lf 102816082665643) (lf 102816082665643)) (node (lf 130305886871749) (lf 1103466581167652886) (lf 130305886871749) (lf 130305886871749)) (node (lf 3178765) (lf 7305676355290286866468) (lf 3178765) (lf 3178765))) (node (node (lf 1187975) (lf 954875276826345496) (lf 1187975) (lf 1187975)) (node (lf 16174686383) (lf 7822320309438543102010) (lf 16174686383) (lf 16174686383)) (node (lf 123709622493385) (lf 134703731245130) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178841) (lf 7969903260431649685546) (lf 3178841) (lf 3178841))) (node (node (lf 48929945346057) (lf 7379508371979579588652) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819325103) (lf 123158724870216) (lf 12819325103) (lf 12819325103)) (node (lf 131407143526567) (lf 7969714092754625363980) (lf 131407143526567) (lf 131407143526567)) (lf 1080958476085461003)) (node (node (lf 123708011454609) (lf 9150666019036560490540) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412670172896167501956) (lf 126458870415456) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 974947) (lf 7305793441184017317910) (lf 974947) (lf 974947)) (lf 13422878792))) (node (node (node (lf 188423) (lf 1116978477548142616) (lf 188423) (lf 188423)) (node (lf 26391299260428) (lf 13422362678) (lf 26391299260428) (lf 26391299260428)) (node (lf 7449731147) (lf 134700912672800) (lf 7449731147) (lf 7449731147)) (node (lf 3195163) (lf 7969876235535350530084) (lf 3195163) (lf 3195163))) (node (node (lf 2214731789) (lf 16107044888) (lf 2214731789) (lf 2214731789)) (node (lf 3557187603) (lf 8486511182484352008250) (lf 3557187603) (lf 3557187603)) (node (lf 15101321423) (lf 693629114774667272) (lf 15101321423) (lf 15101321423)) (node (lf 9328574488) (lf 96764003221552) (lf 9328574488) (lf 9328574488))) (node (node (lf 837756402512576650) (lf 1008900880973873196) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 869299194036617376) (lf 1117002666804592712) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 62129454243913) (lf 7969759128750899150860) (lf 62129454243913) (lf 62129454243913)) (lf 1035926879670681652)) (node (node (lf 15235080355) (lf 8265006135112823734324) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453701) (lf 125351439925338) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108019663920054450) (lf 6494019610548032061466) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1035940073810214988))) (node (node (node (lf 1138699) (lf 12080021528) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 14227767350) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 1103503965637296166) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3309863) (lf 909828290939273254) (lf 3309863) (lf 3309863))) (node (node (lf 1204243) (lf 9150359765465805717532) (lf 1204243) (lf 1204243)) (node (lf 1098979476296319140) (lf 8265096213702441074752) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709958062240) (lf 7305793433487435923464) (lf 123709958062240) (lf 123709958062240)) (node (lf 810733704162213916) (lf 118759604682840) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 2080595991) (lf 900814489514475564) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 9150621000632472748108) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906676941) (lf 7453340366678639755276) (lf 15906676941) (lf 15906676941)) (lf 136348770959414)) (node (node (lf 15369412773) (lf 918833286070501428) (lf 15369412773) (lf 15369412773)) (node (lf 57730333810761) (lf 9150666049822886068324) (lf 57730333810761) (lf 57730333810761)) (node (lf 8121024600) (lf 738678306798600224) (lf 8121024600) (lf 8121024600)) (lf 1117009265149542484))))) (node (node (node (node (node (lf 286725) (lf 15436144742) (lf 286725) (lf 286725)) (node (lf 8412526040113556504708) (lf 954862083089530932) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 110514274869385) (lf 1103464381204840456) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905573990584) (lf 7231889376796291186720) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1155211) (lf 109955995058200) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 116555346772022) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 134701583761450) (lf 1728595) (lf 1728595)) (node (lf 3178801) (lf 1071957877524906022) (lf 3178801) (lf 3178801))) (node (node (lf 1728659) (lf 10469425180) (lf 1728659) (lf 1728659)) (node (lf 136902151184565) (lf 125357211287616) (lf 136902151184565) (lf 136902151184565)) (node (lf 6778806339) (lf 882780300735184904) (lf 6778806339) (lf 6778806339)) (node (lf 10470121500) (lf 7969885260326791331908) (lf 10470121500) (lf 10470121500))) (node (node (lf 6375858207) (lf 8855337969871575646252) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 125358553464916) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129856929895) (lf 7453376395475658784780) (lf 62129856929895) (lf 62129856929895)) (lf 954865384912748602))) (node (node (node (lf 1335431) (lf 131950724382810) (lf 1335431) (lf 1335431)) (node (lf 828759099600830600) (lf 1035926877187555380) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 113263389532298) (lf 1103512759717183496) (lf 113263389532298) (lf 113263389532298)) (node (lf 3252619) (lf 891800692518862880) (lf 3252619) (lf 3252619))) (node (node (lf 6346382602072256233604) (lf 1026926274868150296) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62126769446959) (lf 1026943867054456886) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332287332425) (lf 134706147819630) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293511) (lf 792726999885283370) (lf 3293511) (lf 3293511))) (node (node (lf 116560313335940) (lf 131951865233436) (lf 116560313335940) (lf 116560313335940)) (node (lf 102816283967642) (lf 7822338331533634011208) (lf 102816283967642) (lf 102816283967642)) (node (lf 1099008066820260036) (lf 7453160222693544607756) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 11543085067) (lf 972886378143219782) (lf 11543085067) (lf 11543085067))) (node (node (lf 53330676293657) (lf 136350985551916) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377215173) (lf 9150611997831264501844) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129454063665) (lf 720658410730946582) (lf 62129454063665) (lf 62129454063665)) (lf 105562176700480))) (node (node (node (lf 9463472261) (lf 136348502524010) (lf 9463472261) (lf 9463472261)) (node (lf 837765199746654346) (lf 900825483422728246) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1062962225558880396) (lf 1103489670912180246) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3326221) (lf 828759099465662500) (lf 3326221) (lf 3326221))) (node (node (lf 1433739) (lf 1117004865827602456) (lf 1433739) (lf 1433739)) (node (lf 106114751766673) (lf 9150485882748046737466) (lf 106114751766673) (lf 106114751766673)) (node (lf 123159866671304) (lf 134705073422430) (lf 123159866671304) (lf 123159866671304)) (node (lf 3309929) (lf 101166881570864) (lf 3309929) (lf 3309929))) (node (node (lf 50029859676187) (lf 8264952087519248678956) (lf 50029859676187) (lf 50029859676187)) (node (lf 4362584112) (lf 136352864600136) (lf 4362584112) (lf 4362584112)) (node (lf 135805189808295) (lf 7969732107153134878732) (lf 135805189808295) (lf 135805189808295)) (lf 864790093830291508)) (node (node (lf 1008911880453062800) (lf 98962086740020) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12027736546106405347334) (lf 15301689444) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 679987) (lf 7969885235038023893014) (lf 679987) (lf 679987)) (lf 1035937874786959432))) (node (node (node (lf 1368199) (lf 954857684640038936) (lf 1368199) (lf 1368199)) (node (lf 130303739125925) (lf 109958276907062) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966972619) (lf 1103490771363348516) (lf 14966972619) (lf 14966972619)) (node (lf 3211553) (lf 909817290051633188) (lf 3211553) (lf 3211553))) (node (node (lf 5435957257) (lf 1035951066443415576) (lf 5435957257) (lf 5435957257)) (node (lf 12550824099) (lf 9150666026733141884986) (lf 12550824099) (lf 12550824099)) (node (lf 53332690018337) (lf 7305631303900850290696) (lf 53332690018337) (lf 53332690018337)) (node (lf 116557292929048) (lf 107764488208452) (lf 116557292929048) (lf 116557292929048))) (node (node (lf 2147721228) (lf 7379562415175108132908) (lf 2147721228) (lf 2147721228)) (node (lf 5033746499) (lf 954875278302806092) (lf 5033746499) (lf 5033746499)) (node (lf 66528037642313) (lf 7453277316283856453644) (lf 66528037642313) (lf 66528037642313)) (lf 109960223064118)) (node (node (lf 55528894341157) (lf 7527172400960118521908) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874311) (lf 1117024657037197402) (lf 57729796874311) (lf 57729796874311)) (node (lf 2023543) (lf 828759098794573850) (lf 2023543) (lf 2023543)) (lf 1117004866834595916)))) (node (node (node (node (lf 548875) (lf 16107233392) (lf 548875) (lf 548875)) (node (lf 15503581351) (lf 954862084163272756) (lf 15503581351) (lf 15503581351)) (node (lf 110514207752328) (lf 1103473177297993736) (lf 110514207752328) (lf 110514207752328)) (node (lf 16577847487) (lf 7231916398394055458848) (lf 16577847487) (lf 16577847487))) (node (node (lf 1155085) (lf 6040240152) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 15033172022) (lf 11879702699) (lf 11879702699)) (node (lf 116562394103954) (lf 1103492971191943216) (lf 116562394103954) (lf 116562394103954)) (node (lf 3309873) (lf 7969885243834116915238) (lf 3309873) (lf 3309873))) (node (node (lf 12013756563) (lf 8412580074508629049372) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 8412724209487914467392) (lf 1531963) (lf 1531963)) (node (lf 15369789603) (lf 909801896888844296) (lf 15369789603) (lf 15369789603)) (node (lf 85771235967004) (lf 909834883848290372) (lf 85771235967004) (lf 85771235967004))) (node (node (lf 14966595743) (lf 918828889097732140) (lf 14966595743) (lf 14966595743)) (node (lf 97926681079912863791333380) (lf 136353669906516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175194343) (lf 7969903243938975268876) (lf 16175194343) (lf 16175194343)) (lf 1026922978950807610))) (node (node (node (lf 1597579) (lf 123154631311456) (lf 1597579) (lf 1597579)) (node (lf 101166882275464) (lf 1008905279691817012) (lf 101166882275464) (lf 101166882275464)) (node (lf 44535388921925) (lf 1103475376589717516) (lf 44535388921925) (lf 44535388921925)) (node (lf 3350935) (lf 972865487422292000) (lf 3350935) (lf 3350935))) (node (node (lf 7527046286980775231620) (lf 918844280247222296) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11216124826914795126800) (lf 1117018059967332406) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48933972287513) (lf 1103500669115629636) (lf 48933972287513) (lf 48933972287513)) (node (lf 3342667) (lf 972878685991010346) (lf 3342667) (lf 3342667))) (node (node (lf 10256524826167014998022) (lf 1008892085552283676) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 34638576148527) (lf 116561655005256) (lf 34638576148527) (lf 34638576148527)) (node (lf 1099008066820014244) (lf 828747003226963980) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 94567328858156) (lf 972888577166475338) (lf 94567328858156) (lf 94567328858156))) (node (node (lf 87046201075363972919787536) (lf 8412724198492798189612) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907840311429) (lf 1117009263874359380) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129386946608) (lf 828752501456273430) (lf 62129386946608) (lf 62129386946608)) (lf 1035933476740448320))) (node (node (node (lf 1155205) (lf 774704900767711256) (lf 1155205) (lf 1155205)) (node (lf 26941055131685) (lf 1026926274868150326) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 134700510019610) (lf 1695823) (lf 1695823)) (node (lf 3293455) (lf 855785095276511268) (lf 3293455) (lf 3293455))) (node (node (lf 1695879) (lf 1026937269984591896) (lf 1695879) (lf 1695879)) (node (lf 16174817457) (lf 9150539925943575281722) (lf 16174817457) (lf 16174817457)) (node (lf 52232909840411) (lf 6272523563778688778248) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309935) (lf 7305793455477668479024) (lf 3309935) (lf 3309935))) (node (node (lf 102815008792731) (lf 8855247897879028072492) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691389105) (lf 8486529204579442917448) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108012517094375590) (lf 7453232280287582666764) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 954862086109429812)) (node (node (lf 2886000675) (lf 8412553066105004310580) (lf 2886000675) (lf 2886000675)) (node (lf 127007486173379) (lf 136354877866086) (lf 127007486173379) (lf 127007486173379)) (node (lf 2007219) (lf 972859989864153110) (lf 2007219) (lf 2007219)) (lf 954875280248963148))) (node (node (node (lf 79791760533807327459983364) (lf 1026915279751708696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130303739076749) (lf 13690830902) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 1103512761596231716) (lf 16040845519) (lf 16040845519)) (node (lf 3178789) (lf 6494019617145101828134) (lf 3178789) (lf 3178789))) (node (node (lf 9731940489) (lf 1080989262411497496) (lf 9731940489) (lf 9731940489)) (node (lf 3557179428) (lf 8412616123096857378880) (lf 3557179428) (lf 3557179428)) (node (lf 53332622901280) (lf 6272631650169745866760) (lf 53332622901280) (lf 53332622901280)) (node (lf 123154362794008) (lf 108864000032838) (lf 123154362794008) (lf 123154362794008))) (node (node (lf 10805813389) (lf 8265006130714777223212) (lf 10805813389) (lf 10805813389)) (node (lf 14161584323) (lf 13691076684) (lf 14161584323) (lf 14161584323)) (node (lf 60480320979018) (lf 882806691430170636) (lf 60480320979018) (lf 60480320979018)) (lf 1105974)) (node (node (lf 12148056227) (lf 8265042163909842763828) (lf 12148056227) (lf 12148056227)) (node (lf 57729259986953) (lf 9150621011627589025888) (lf 57729259986953) (lf 57729259986953)) (node (lf 2040055) (lf 7969876230037792391194) (lf 2040055) (lf 2040055)) (lf 116557561413716)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16643981323) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11208532105) (lf 123157382692916) (lf 11208532105) (lf 11208532105)) (node (lf 1663051) (lf 1103486371437723656) (lf 1663051) (lf 1663051)) (node (lf 16510730430) (lf 909828290536620064) (lf 16510730430) (lf 16510730430))) (node (node (lf 81000833945388945089052676) (lf 131948911968280) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 16107044918) (lf 11745452199) (lf 11745452199)) (node (lf 5704925252) (lf 1103512762401538096) (lf 5704925252) (lf 5704925252)) (node (lf 3178821) (lf 8781559997477323096102) (lf 3178821) (lf 3178821))) (node (node (lf 14295670931) (lf 9150449837458353291292) (lf 14295670931) (lf 14295670931)) (node (lf 32438948806682) (lf 9150593972437638709312) (lf 32438948806682) (lf 32438948806682)) (node (lf 1876069) (lf 74773770665992) (lf 1876069) (lf 1876069)) (node (lf 810742500255236140) (lf 972885278631592004) (lf 810742500255236140) (lf 810742500255236140))) (node (node (lf 12819095703) (lf 8265096202707324796972) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853827) (lf 1080980466318393428) (lf 117111478853827) (lf 117111478853827)) (node (lf 16175194287) (lf 972854492306014220) (lf 16175194287) (lf 16175194287)) (lf 1116994971498381370))) (node (node (node (lf 7158066364012550996100) (lf 125353654567012) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 9150620987438333214772) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 43985633099844) (lf 1103490769752735756) (lf 43985633099844) (lf 43985633099844)) (node (lf 3260681) (lf 6494019616045590200356) (lf 3260681) (lf 3260681))) (node (node (lf 647179) (lf 1035937872303685656) (lf 647179) (lf 647179)) (node (lf 106114751783085) (lf 1117024657037197366) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769369) (lf 134703462809670) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260753) (lf 7969876238833885413418) (lf 3260753) (lf 3260753))) (node (node (lf 10604437638) (lf 8855464061865049227292) (lf 10604437638) (lf 10604437638)) (node (lf 12953575611) (lf 954873079279550536) (lf 12953575611) (lf 12953575611)) (node (lf 57731273252903) (lf 7231844329804901122060) (lf 57731273252903) (lf 57731273252903)) (node (lf 1035922481624170540) (lf 999917871512141912) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 106113677893777) (lf 9150611975841031946284) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412634141899923931268) (lf 868442) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507124990128) (lf 7453250300183650320406) (lf 132507124990128) (lf 132507124990128)) (lf 1116998270033264704))) (node (node (node (lf 1613957) (lf 1035913683047514136) (lf 1613957) (lf 1613957)) (node (lf 26391299309604) (lf 1116998268757737526) (lf 26391299309604) (lf 26391299309604)) (node (lf 7449747535) (lf 134702523744288) (lf 7449747535) (lf 7449747535)) (node (lf 3277079) (lf 972878685588357156) (lf 3277079) (lf 3277079))) (node (node (lf 7600842271574581133446) (lf 15301640216) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466419) (lf 136351925076026) (lf 1466419) (lf 1466419)) (node (lf 50033282596890) (lf 828744803935240200) (lf 50033282596890) (lf 50033282596890)) (node (lf 85771235328024) (lf 891809488611885104) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 711654513434574986) (lf 954857684640120876) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115624272048) (lf 8855473093253559795784) (lf 106115624272048) (lf 106115624272048)) (node (lf 66527500755045) (lf 7305676342096147333132) (lf 66527500755045) (lf 66527500755045)) (lf 1008905281637974068)) (node (node (lf 15235063971) (lf 7822284277342989189172) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177416278150) (lf 1035951066443415642) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1859795) (lf 828752501724708890) (lf 1859795) (lf 1859795)) (lf 1026932874287022156))) (node (node (node (lf 13490004101) (lf 900818886352863256) (lf 13490004101) (lf 13490004101)) (node (lf 1062944631225090188) (lf 1035940071326974006) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843418185) (lf 1103490771497566246) (lf 62127843418185) (lf 62127843418185)) (node (lf 3211559) (lf 855785095410728998) (lf 3211559) (lf 3211559))) (node (node (lf 11879456905) (lf 1117024657037197336) (lf 11879456905) (lf 11879456905)) (node (lf 12416622771) (lf 9150503900445091135552) (lf 12416622771) (lf 12416622771)) (node (lf 15101313240) (lf 7453250292487068925960) (lf 15101313240) (lf 15101313240)) (node (lf 131950724382744) (lf 1071967774337515594) (lf 131950724382744) (lf 131950724382744))) (node (node (lf 2214846487) (lf 7527172396562072010796) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 8486511192379956658252) (lf 15235342531) (lf 15235342531)) (node (lf 16175177957) (lf 972878683977744396) (lf 16175177957) (lf 16175177957)) (lf 9329000502)) (node (node (lf 12148121765) (lf 8855337974269622157364) (lf 12148121765) (lf 12148121765)) (node (lf 57730333745221) (lf 9150621013826612281444) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528373178456) (lf 972862188887408666) (lf 66528373178456) (lf 66528373178456)) (lf 116557293109332)))) (node (node (node (node (lf 1335429) (lf 125353654517850) (lf 1335429) (lf 1335429)) (node (lf 12416589989) (lf 131953475846196) (lf 12416589989) (lf 12416589989)) (node (lf 99740291179273090748661770) (lf 134699301863432) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3162371) (lf 7305793446681575456800) (lf 3162371) (lf 3162371))) (node (node (lf 112710479126669) (lf 1116994970222805016) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452263) (lf 126450683035702) (lf 16040452263) (lf 16040452263)) (node (lf 14295916741) (lf 134703731900490) (lf 14295916741) (lf 14295916741)) (node (lf 3162439) (lf 7010555475006696325162) (lf 3162439) (lf 3162439))) (node (node (lf 14295670917) (lf 8412616103305648078876) (lf 14295670917) (lf 14295670917)) (node (lf 102816351084699) (lf 1035933474525855808) (lf 102816351084699) (lf 102816351084699)) (node (lf 57181383442468) (lf 6051207673089068548108) (lf 57181383442468) (lf 57181383442468)) (node (lf 900814492534374444) (lf 909835983359918150) (lf 900814492534374444) (lf 900814492534374444))) (node (node (lf 35736342732825) (lf 11543461932) (lf 35736342732825) (lf 35736342732825)) (node (lf 125908377182403) (lf 8855446078252865290324) (lf 125908377182403) (lf 125908377182403)) (node (lf 1974385) (lf 828750302432985110) (lf 1974385) (lf 1974385)) (lf 954868683179196480))) (node (node (node (lf 4630585349) (lf 1117019160485757030) (lf 4630585349) (lf 4630585349)) (node (lf 102815948431523) (lf 900822184887795766) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713566560397) (lf 1103469879702585366) (lf 112713566560397) (lf 112713566560397)) (node (lf 3195149) (lf 7453250307880231714852) (lf 3195149) (lf 3195149))) (node (node (lf 1302673) (lf 13690830872) (lf 1302673) (lf 1302673)) (node (lf 132504104607919) (lf 109963645616186) (lf 132504104607919) (lf 132504104607919)) (node (lf 136904298930389) (lf 134704670638160) (lf 136904298930389) (lf 136904298930389)) (node (lf 3342681) (lf 8191264189316566958122) (lf 3342681) (lf 3342681))) (node (node (lf 48930482233353) (lf 7527082324569524437036) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819325087) (lf 125357748158536) (lf 12819325087) (lf 12819325087)) (node (lf 127008828350631) (lf 720652913172807692) (lf 127008828350631) (lf 127008828350631)) (lf 1080958477897957420)) (node (node (lf 864779649745649808) (lf 900818886352879668) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1630279) (lf 15033253984) (lf 1630279) (lf 1630279)) (node (lf 974931) (lf 882787995705966614) (lf 974931) (lf 974931)) (lf 13422911560))) (node (node (node (lf 319495) (lf 94561624227864) (lf 319495) (lf 319495)) (node (lf 97318390292645) (lf 109957203165238) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 1103473179177041956) (lf 6375989319) (lf 6375989319)) (node (lf 3277083) (lf 882795693897973796) (lf 3277083) (lf 3277083))) (node (node (lf 3288473613) (lf 16643981336) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 8486529196882861523002) (lf 3959873587) (lf 3959873587)) (node (lf 15101321375) (lf 693629116385280008) (lf 15101321375) (lf 15101321375)) (node (lf 102263909990424) (lf 909831590682116158) (lf 102263909990424) (lf 102263909990424))) (node (node (lf 1286173) (lf 1035922479140749356) (lf 1286173) (lf 1286173)) (node (lf 106115221553312) (lf 9150666034429723279432) (lf 106115221553312) (lf 106115221553312)) (node (lf 66527500755017) (lf 765688909446594572) (lf 66527500755017) (lf 66527500755017)) (lf 98965375500340)) (node (node (lf 12013887651) (lf 8412580087702768582708) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964805) (lf 1080989262411497562) (lf 48933166964805) (lf 48933166964805)) (node (lf 2040053) (lf 828755800259641370) (lf 2040053) (lf 2040053)) (lf 112157300195339))) (node (node (node (lf 106507) (lf 98962086723608) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 116554273030198) (lf 3288719399) (lf 3288719399)) (node (lf 101553901283135817486237712) (lf 134701315325990) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3162411) (lf 101166210482214) (lf 3162411) (lf 3162411))) (node (node (lf 1812127763) (lf 7084360458003596869660) (lf 1812127763) (lf 1812127763)) (node (lf 34638307680279) (lf 954868681233039424) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101264032) (lf 7453367386077380771848) (lf 15101264032) (lf 15101264032)) (node (lf 85771235541020) (lf 1071975470918910040) (lf 85771235541020) (lf 85771235541020))) (node (node (lf 4228112411) (lf 8265042159511796252716) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 1117004865827848268) (lf 1613893) (lf 1613893)) (node (lf 15906676909) (lf 7305793435686459179020) (lf 15906676909) (lf 15906676909)) (lf 864793392365174842)) (node (node (lf 15369281669) (lf 8265060178308352278580) (lf 15369281669) (lf 15369281669)) (node (lf 48933703852041) (lf 1117019159479009382) (lf 48933703852041) (lf 48933703852041)) (node (lf 136905708437720) (lf 828753601639006240) (lf 136905708437720) (lf 136905708437720)) (lf 1138778))))))
set_option maxRecDepth 524288 in
private def p26329 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20c11c414d810205321e2c0610789025603f8094883f021420f43c380c20f0a1e3c061078d04be02e812e883b021420e409780fe025a04dc07f01351b2e23c84368d8b1b4436246738da219ca364c6d31ff1187e369861e8d8f1b4c36546ab8da61aaa34ac6950d911afe34a86be8d771a5435d469d8d2a1a72360c6c10d9d1a6636086c68cd71b3433546238daa188a338c6d50d3118b636a8670802f18b400b46298c52005a311c623002d187e30f80169f73017c7dc4fe1831a3f82818c5f10bfd3e3e0458f8e9f1b022c7c642ab81160aaa302c5df0c093e0e02a8f82815f021c05740ab810e02aa294c5e10a513d2e0338f4a884b02342124429811a10a2108c0670421092e045824a8487022c121424581160912123c08b048d0926045824887a701a41e9407b80c601ea054c0870151029e04380a6815b021c056413380ca04ca293c5e10a4d14be2f0852e8a571784295452d8bc214b2251c5e309450bf62f282fc8c07177c3014f4981123d220abc08902ad0556044815482b702240ad43d580d20f521ebc06907ad40be2f88f989edf17947b74f6b86e63daa0e3c04d038d3cf60338f3ca05b15f4305502b827e06aa814c101026b019409a50278c1615f41828206a04b0a040748345055904de032818b026d408e2c0844287b301a41ec46af8d2a1aba810c0330775407e0c580d6a03b00d41dd4f5181163d42105c05f0415189600b86250c81406e33a8098a0330af406b50178b4a11fa0aec08902b9405634f86309f730a147dc50138d421ab636a86aca023022c14780d6884f0234213500f81f20702215c08d08554036033829101ad402e1fa847ca01303cc2264fff9ffe10aa803c03b01311a0e31a86828c4f039422c8626a007114402d83672005401602d900387d20f12800c6b108fd3ffe01480d69ffb03cc2dd464981160a6c125803508d210aa312c6d10c4902e605c86490da618c40384ff389d23fca7fdc6350d69189e1f7805b0c4d3fe632480b89f7b3ef41054ff78c6a1a2a7e2c0e300e7016c039412d8272038c13f812c8cfb0d14159465989d2120a096c05b025a1b0433e82090022001c7e2412d80b618e432c812c8d271b343494fb581723ed40d7464b802e02e432586228d0b1b043424ff582020666032819902651a6e368869a8d531a5435446758cea02e27e5c31101723f2c0a54f5981723d6423e4ff38172120c7accf590c913fc631a8640846f0c4411b4fef810608da7f6c6bb0d2a191a7e7c6850d821912135c08701e609ac7e7462b8c561aea7f5c4891fd312c424a464f8c9e02e27f3c2db05e13f960dd835a9fc7155c2fc4fb38c5e0d7a0aec10302b918be0788fb2832f03bc317413180ca065c0984fe186a203d40df467f8da619fa33cc6d10cf13f6e33486358da218d2343c68705653f4616d82ee8d031a047e882ae9ee701247b9463f8daa18fa7dbcfb7055d3f3e02880a68d47017c7ed46758c921b4c31e465181be0954157462f810e011c053462b817218bc32846218cea19f4310862b0c621a9c7e7464d8c9a02e2313c0b90c92193431086270c621a8c7e7cfcf00e13f7e36886a29fbb19f436086a69fb7073c1054fd9832e3f5e0328136825b01b4002812c9fab02541568fd38c7e3f4636a86888cab1b4432a468f8c561a3a7e7c00907893ece043816f1f65194e36986529f9301747e4465f8d9a197a7e1cfc30ce93f3636986748cbb1b5432e469f8da61a7a7e5c65d0c971b543254fb59f6a19920acc08902b13f2607f8fc7817219343138655025d3f16096806d0ca63f0e36986309f77022c7dd4f69811a3da27e0c62b0cf93efe282856e9f7b19f405c862b0c9d3eee14c82469f73073c1044fb781721a1c7dac6d30c913ece02780a69f6307f47bf4faf811205727d6c58f0c2d07762f183a10945076e0ed81dd0bb93eae2f786018bbe0c2c30045ff8bbe13042ff4fa9813e11327d3c14902c53e9615183469f47177c3004fa183ae00da7cfc1a706913e760d183489f3717bc30b4f998bbe17fa7cbc1bb09fd3e56191832505ce091215fc2d3057e035a7c9c031006614527c8c09f037205c27c7c1e105360912155c2990485069615581a506993e3614b82449f1715f41d684429f13007401983b49f0f0c8c193808b03a60a641224f85866e0c8a7c1c2f9020a04827adc4530b4e3d6a211c37308453e06046846506e610aa7bfc5e5060a0bf27becf7d1a260f9c6854f7d9eea345c1f58d089ef7001c000827f04160abc33a86d30d0d3de605f80c309c13dde06180d303813dd61fe83e51a190f4603483d09ee7018c07a807a9ee30024002800108a60f941e1812f0d4a195e36686569edf0b8417e4f6d8192033c01b41d783aa075c2ee4f6b80d211941e84f6988ce10aa7b3c5b30b760a547b2c46f01ad3d8e083848e9ec3063c2704f5b801200041f383c31eb611fa302c5f10c09071e07a8063081601ea0e1c1c7017e070a303c4c30c0d3d7e2ef85ef0c053d7623e8f5b8d3e3d6636986b08847023423284229eaf17940fe852e840b08140fa80369eab17ac25b85fa9ea710642684f518536091a7a7c5810c153d3620c84d69e97151479e4f498222055a7a3cbc109522e327a2c5eb0bf53d0e245848d006d3d062fd85c105dd3cfe16f832d06253cf60ec829704213cee23b847b16f1) (q (ReplayFast.packedGroup 6 0x45823a2c2c11a82021c045827504e215fc0f28745060a3f443b04d55897a128a3a2c1e50e8935462b08d4b8bd617e23a2c3051a9617ac7e887449a9717e42b088048ecb189c1858819010e022c3b287190bd635043ca85f90ac20b043c781f904e13506043808b05924552696c2d905e1189e31387888d83021c044915c8c4f0c2c40c914b010e022c04483051bb2455c1aa83511a5a1a1c3138d988d0f3f9c3a24627860a455c1aa83511a5a031c046808700fa022c01686870d82189c6a082551a420c0c6a54d419b660c0c73746278422087431346c1810e022c74f82551aa9189e298817f065e1b046ac8d211aa2357c667805d0c4e03946ab85451ac2168c22e46c18a6209540208db319ea3a9c751805d01b642c475085451d5242f422e86310ace01c222ec45d0c9f1634360864e8d0f0c148ab835506a234b41a180c7011a021c045802d1aca38ec7198dab1a8238fc71b817f065e084410e805d01be390c2988cef0c4e38f42a28e450b4642f43434d659aca3f447aa86da9acb093400d802d040e178410a915703760d448138db70fa934b604382351a5a0c446b28ddc9a5b08d46968ddd9fa21d7a6ecc3051bab00ac00d81209b3334ac6cc8ddd1bc20c0c12a8dd9042a37528b1c23510193596129824f1ac934b6043808904a6093c6965161811a021c224515f8a0a147a8aec1bb02e136de046808b0eea206c6db882e9d6712a487446e98dd21dac7aa87f29c6738ec6d583031c6536de11a84191b6e3aca739c235083238fa6dbcdb7060639ca8adc505046a10642ba5159891212ac24a5157810e02240b851558af609d28a9c235062d42c622c90b0a2a307dc13b514f8bca182a8a6c03b00de3fc4367514b80560314099514989523d128a3c4890929451602980aa862708d4189514383be07842ee51418bba0784193513f810a116c364513d81e60984055513b81f244e60c680d6a26f10f4305513581f244ce0c780d6a26311b41eb512f831a0a4c1a98340a25b012c03d4b578aca15845ab512b8ab6157c2ab8b52a253122426951278a0a14823ebcf3d04551f0e88980d701120c9a3dcc7c30f720e1c3eb47c387120e0c3e15125935a2f9c891c2a9068d3fbe1278fee8d0316942b68680a24300ec21880969f9f09447e7511f80aa049a7e7c0951f9e3fba805c2850ada402a88ec65f0c86025a88dc17d01fe052a88cc2930681445e7fd847ea22b3fc404a511381160a6406b5111821e3eba887c6230c653f1e02e8fc6a21b016401b423984fa07341278238a217118429983c4a213169415951078322042409950ff88ca43fa882c26d01e602aa881c5030a3d04ae0fb82fc824b04ac00e8124a203175c29350ff86e60f4a1dec5770b750ece1d98021077943f616c82eea1f7176429650f985c20c9a87bc4a509ed43d62e7860aa1e706ec1ac50f186560c8a877c2d705e143b62878036a1d70b3c1af50e9892a439e2df85faa1cb069c27950e38a1e143401b50e18c36437e2cb859521bb436427d50db8b2e035a86cc1b90366035a86bc0f9037d435625285faa1a7067427d50d183fa0bf2867c3a70945433616485b6a1970b6c18b50c983a60912863c085010642fa862c5e70bf5430e23c8438a183184419150bf8a0a15d27e0c48909ad1a9e02f86a71fbe3f04326800d041542f6042845d0d9142ee04380f101ad42e61b5840507a142de02980a8a16b109c215836d089942ce31f86a0a1630d9c1f790af878a405403850ad85060a346b250ab807e03941fd8070a153037c21980431ee9429e6c985391b0d429602380a8a14716042255077812a41dc0d550a1820606240b48154a13f0384021843501311a0612781cd0d0142762e5860aa13700f403850998066041408383d90a7714ec2a085dca12f178c305437786ee0dd42ee4fcb81060a1c7e550959f86082a849c371076942462ca8614a11f102403d508d88aa1b22845c18d0681422601d83f5086a01bc843cff1012d407e032901ea10b03440df508383360d02840c5790c1541fe2bd82769ecb066c7b2507d824604ac08282fca0f713ac23e507986c60f0a83bc63f0ccd41d61b883b8a0e7082c00a83c4a0e311ac1ec4f6585423d92837c46b07ad41b60398ffb08f941ae7ed81aaa0d311ac1e8500b84a6402a833c435012d419606080bf0681418e29b8d90a0c30ee482fc57d0891417631886532075416e27581aaa0b30dac1e85057806a0eda82ac2df0629414e00483c2a0a3177c30550018d924002827c51b03d541360188206a07f40fc1a0504b86d60f62824c30f0295411e0eb82069f733f0c7dc50458c6a01c2821c46d06d60f4a820c5e50bbe0c3281fc2a10c2940f61b183c4a07705f407f812ea0730e84221468184fa1a0411c50378d6211f281ac32b069140ce31a8072a0370dac1dc500b8082073404a8fcf0471401e0af81968d071a0c038437186e20dbc2ee500583021b227fcc26f0c153ef613f80df008209547de4fdd88ee10da7eacfdd07893ef603f8fd49eeb01fc80d4f5b80be3ef2313c0850c4d18860308620846f020c11b46d581ce402a32cc4550cb119f6140867c8da703b47ad412d82ee04b2368c45320091b3e03f90068d9b0ffc7ba46078bbe181a038c05b00e101b602d806c80df016c037414b8102052a104c05f0411026603f80988473) (ReplayFast.packedGroup 6 0xe2489351758ac615742b38bf69efb0fa43154f238d4a3df2366c6a51a2e1b3468c46a59e461a92895cbab07122df25acc5550ac615845ac4b4f96aa44ac5a7411182223eba852c0ef214945ce0ca8158a2e317741b8916f8a2600da8b6c365085e10727c6c1d91f1945ae02283f30a360e3a084c109026145a60e882108c97020407f817d0c95459e2f485f8a2cb0b642e446618a7219828b1c6410ce607aa8aec4890925353e03f80851a9d42be24785dc8c4b0d9c312506b85520d32315c62b07ea0fec7924d09843e14a2672c3fb195501b60bb80e300d90fae2c080a6804b0fac012806900c6339467e8d0907e63432672c06319ca33ac6834ce587c20f74672504587e634226d1c19d09b213ea675c3e719d51e8e181812c80db04e4835806c87d7368c1fd83f507d61e8a756c2550131368e1f5802500d218ae6d18f0487d70fbc1f483e31e2a00961f583db0049120631584809b4b08d479f43eb80d2018c75686cd07d6369468443eb87d60fb468b4eada08a3ab46d2504580d2018c7be8d18a043073c7ad4f2387da3ab61f783e91e651a8e14286a29b53212c15487b49b4b01a43524da18af6182a1e0c27f039609547ba80990782190433c820a804b128401284a11b41368e2008f089b4300a400c83b90afa0ed26cec5c105e11a9635283ff08023c9a352cf2308063c92005c6a51fbe195c326800b025d33ae1f08d0099cb018c68b4ce18a1614a2012c0250032453c093480187c63c523d1c0691e4915462a885d10a991bbe0e58eac8c430d9c20e428b8f461bac14581391bbe1294277880085171e8c8ae80cb1f5602f437581c50dde4084073806900ce01946d28da71b46367422985370c423354145820a99ab005400390ae85170a2c1448da90c2636823d1c0cb1f5602f437581c500ca018c3d1902119a91e8e0658fab017a1bac0e2806900ce018c8b187a3100240846758ced19c2339c2f785370606201c8228ce4a2c745746ef8025003217bc7d183090ece1304093515d81963eac05e86eb038a1bbc8b1902122b9458e034806508020fa46e481391c554576034806319da0f9c67351538aee149a8a5c03f00de0e3c3388632a1f742cc04b50bd8afe182a830c06900c6104a7fbcff7055d1bbe2f786ef1f31411630985509f9f19c41c64ceb819602f403181a7038a33aa66bccf90276335a377c4a51f9e13b437750278032009c2be8581040d3f3e7e79027034e2002813c5ef0c021e8a7e7cfcf019602f42f78601038a018c6744fcf804a006436e8309024e17bc30084c11f9d408640081a70f453f3e06580bd038a3f3c81087bc9f9f01946e68fcf1c59408606580bd038a01a403283ef1b8a389c7e7c1390dd51e7e19b835a8dcf1b9c3f881a70f3d3f262bf820121f60bf27d6c50b0a9d3ab613f8f5a9d5718841054ea98bae176c0f143df86c60f7c1e1468583961986145820a862311f482286b4846f011c077807a8297034c06181c480230db421240058622094411b814b000a004475042378cc2197c3428643046e001c04a4333851a0cca750c27d1f9d3a7e1a883209cdf03c40b580a69c8b0dec2ee4e3d8942104a130c29104c207641224e3b837a13ea0aec15d02e138de2f58a969c6742d42244de78292454a6f0c09302cd377e2f78f989bbb163c6ecc5f30c29375e2f485f69b6f0e1c6dac5050a39366e2df84949a5f0634889483382e220be02780aa9037142c29347ff8ab2140c28e47f38b0e14242b747898b02029413a477387320eac01b4765803a4082383c053015d1ba637480908de3021c045857f040209da374c08701160b0436bc1f704e1189e1d1844481231e2404887290d821c1c31387ff0292458c04580891bbd111e0468087005e006c830844481231dc416f80910c4e023404586e90e86111c41486f10fd21b5c42446f190921d0c11a88290bc60c4c18b832b02921c4c3058357023a15f415187631076079c12b444781221ba43a1877105be189c3fe86f10ee61fcc424823506260cac40688410be6185c2c285710a0a20ec2be884d10660234043808b088e1d941d1847b0f9920362f685090b911fce6b286f08fab15e422447758be63eb23b9c48910511dae12a8d528de3189c04887710dd21d0c41982df0ed62134167862706ae1bc4424476b8fd2022c23c88490ecb08d475646ff88623b9a378c32b06251ba631386dd8bde3e8a36dc5f11f450cc623c84ec81231dc439480912296189c19886db0dba0b7c04380890ffe052418b8d2f1b36094412983151bce375c18182131bb51b7638490970bd6189c046808b0dba1c1436b870e8dbb35942be87110e1615842fc46db8e52024431383310056006c09146878b0a186a198c3310d0d1b5e11a84191d551a1e36087f30de212c47a2877489e315dc30543318d82023404585e310360474198882f046a3aac20c902d0fa90cc63ac801b011600b4416820703ce38e411a882e8123024419884f10d0e3d5436b4687823a3d547f386da89e30cc427191490dd1116e16785ba86631bfc198876b0dba45643b94331823a1a1a048c7712296189c0488728865f138430d4091811a021c03e808b01123d5440682df046a0c4c6ef8db51aa63aac198832f012205847e4845108b613c23a2c4a90bf5189e18588190c4e1d943a287289b3312243974d658af2))) (q (q (ReplayFast.packedGroup 6 0x92c06a842a926f12948a3493589522eea492cf45156519260148648920708cc85f4739806600840934649819e10aa2bac37b085515ce30585cb0c290c5e05089d1062e249432481d91f0208cc20b8903217e24dc39c85730aea161c28089cf15be052449a4937974a24dc7608ae0924b19240ec8f810466105c48190bf17be15cc2ba85870a02273c5ed431781420c5c512892504662b4c0a490ca944b028418b8fe715b1274632485b28e731ce42ba43178142240c18b49cf8be6154a481c82b04960354215890186f6334a415c1e11a610c5e11984171056240c85f8317139e28940a489009207274451489031d8305247e04ebf85ae378a75dc4a9095a2d2a75ac3a31035334e1b68526814320bc3058cd30b960cfc05086149d5b15842fe4eab9b3a17e2750c5c30ae90286234842b1d420db4050844c9d4310ac01491129c130e8c67b4de3828a0c8a6c9c1a302cd364628185550a3933ae1608cea9b1b12248b24d87898e3d7a6c0c22f04be08b26bec5f10a9120d625588349acf17bc8484d6188d20b142dc46cd9e461b326add09d2121355e19f909d0c31354e14c90dc95bf42fc2b98ae10b0e2b7a296c1d30a59353e26184f69a63074c2944d278b8a0bc267bc1f90a5d33ae0fc8278914f068445342978ac636da0ecc1d9052e092a669c61b0c3217cc8bc4b578bde1862505c1030251210e0d18b249073129c2548b46906b129c458482f858a16ea415ca0b217e283a405c4950b8e0bc218bc5750b8a141418b89ce8e930e1c3a4431181ce0c42002c2810009202606e90768fff05fc7e547e38aae459a3ecc0df1d411f161c287fe8f5703b4884479b81c640aa3a9c46d21311cf60208eac8e370fbc67546cf8aae2d5a349c0e120cd1a16149913a8cfb15e42dd467b81c2422232cc0eb0cb10cce074867c862711448b64259832a055a088c555220502de06d86ce81630b84190407d832a044200cc1951e91003612c8753062610b4405800d0e7a15fc3d5400d8032020403f80850f3634c40418d59001a15ec7c68d4f00fa0354123831d0c36021403f859108da364440485371b0d01f600c879b00fa01fc00c8083010a1e6c6ac857b1f1a15dc0408d310ea60304122824703a60c746a282d11acd01f603f80851b1a02c46c3857b010635643a9807d1a8a02d60e980b3848a0a6c14785b880fb01a403f8083010a35642bd8f8d1a9e020469880b300fa364c6c885b90a6a0a3c8088685048e06440c9867b061e349c6be869306060cca058c07f010602146ac857b1f1a353c2bb87530162003c05b80b3016a0efc38d8d4503a60914103829b0096429c66986a70da11c6e1df8d4f010a01fc3e28cd300c601f48538551101101f62bb857b010201fc0428d310106356403e85b11ea20a6c18e80d703121c6a3e2c0b1016e02d4042807f07d2418c755479b8ea609644058313085a1e6c39e875304b21e6c00c8313085a01fc04187d90fc611a42328d5700fe020c6b08d5b0f8a02c4007800300fe020c1f480710c621a7c8858d5e8fc71d4c189842d084d1f6621380d5048a00d421447c5999e354c393c2250b711536019812080331d4c12c800d10160c4c21687270fb21cf400c80f109f603cc40587d9010a020c2bb854d1d7e3aec70484e9218e20aa2a6c0c11f1a091412381d30a991ce62e184d68e4f1d4c12c8313085a0064061842680330c4c216879b105d003612c875300fe020c00688430e7215dc8c28834801b1d4c12c807f01061f8c41c800d0032079412d87268033020404280831bc6065403f8d590aee0c4c3ec842d00fa38fc6c080f3220a3b0475d91450032011c75a8cf707ea146c3e2840f057a11ac06b4d81810602142dc85850ae5003641c875304b21f8c3ec8f8d001a0304122824703a60b442a6c5770102021403f854d1a62351418e8d678e3603d4115454d81de08aa006c75304b21f647c688390fc615dc00680b5010a01fc8c08d4f0a9a359c8c181d3040e09146c8804b00b20a6c6698d811b2642ac29a90948a9b020403f80851a6206547c68d4f0b620a3c6c88d93048a14d401381e110124044235854ca30701fc04280811a62065403e822b00c616e43c6c46f0536035a38dc08500fe35f46b38d3906b60d143c6871aa3033e34189842d0156007c0238051048a0a3c11548398ea60c4c216881d88ce109a408c5090ae91f8e18987d9085a1cf639e8583010a01fc041825b087615d40f2837f0a0214aa3efc46b21711f662bf857b0f57431c41c47278e4e1e6e2bd88108e73210c2bd873884b31d4c12c880a8f1b079c3d547838baa0c82399c4bd09ed1cb60dd84fa84b30c4c12c80850106431c2b987f30aea161440485c31bb21cb426c8f5310391cb66ec84d90afe3d4c39647219f463e642a5854908d642e410a852a84b302140418573010a01fc04182590b4a10e2189c08500fe020c399857f0aee15f43ef87e30e4215cc3f985750b0a20242e285f30c2e096419582a90f360c4c3c14733a30201fc04187d90b0215e43998839106a096415487ab0102021404185730fe615d42c288090b8a17cc30b8317066e1e328c0d187230616048c05187810601fc8c2c1e704b5460e8638738a303431c3ef4783866e1e0a8bfc4c10946174c7cc517d8bb2153a8bdc2e1064545e6234829b0b393aae66a8eaaa2ef) (ReplayFast.packedGroup 6 0x45408d91cd0bde2d5c85591af067a46fc5ee51cd96b63ea2669ccd315353ea67d482f0a3970cdc1ac4fa985b23ea454c4b5b96b6440624e8dde9bc70d240d3888c96b7175c5ad910115312d6e2e98a9b16b647146f191c9a39612dc4514de389e2472425b88dd11b621a445f8de311a5472e7a28a4ca393174c7a291c9065618628e4c347152e0aa44ac51c7851e09128e2cd2d151d470e7b084e122ae47060ca9196a37f14342858f6d0b3946f619b8f95064a46ee14d8616a37317ac54751b78bb6174c1918195236b13842378616a367035427051b186423e3c2ee4a9b866e1862539ca9b1e9a29ca278c5e109e146be2f082e70a1e17727eecbf316f22d3420c8fdca35b12d487251ab836e0d6a8d4c57720a1469e0a28f870a55378e1548fa9068e121c2ed832b1bc63d3224dc5d309363e628d2c50f0a1a2b628d1c1451e9946862a7854b233b11b41e8519781a2066c7ca4eb58afa3ad28c7c57d075a206a8b8c5850b5940b62f0902c9b27024c6c9516d8b0a16aa880d0fd03ca14aa21cc479012610e286ac2a90b592ea64cc8aff16ce2ea415484790ab616ba866c4a9228d3f2e285852a9acf17cc8b84895a0ce22525fcc25505e92f7687785dc96b715f48804aa1954215842b38b5095432fe42b28b5a935326a45ee90671541356e0b48156956b013c0534901875a1e262be85268c931e243248a1c8f13356c3c48d5b085219244808fcb084e359c4dd8bfb20ce2ad2863c4cd0945355e25f84f68c9302843248d571ace109a552c1e7224d19263248a211ab610a421390910baa192401a80a10bc6105c305857b0aee40240a28bcb154a135c2e382f3134d2a9655289aca14f05b4192508984361542179c1e705e53ff628985dc920703cc053464981423f2c6ad842708d2424430d85d50bce0cac19b8429004200cc01a84270c9242247fe80d3082e055c481508988d224043a289dea0130c9c191829904893ff686a8ade9f97356c7e5490392060c9a7e5c42906da0de40508fa98946129458f4d9d832e11326adc0a11aaf178c8404d53889a065c20749d181a627425d1c50f03e214a258fcd9d0bf507ce28781f30a51274606189d081433ea46a9857920a202822dbcb1f1331028605085b71bba2e8a6a9c4291aa624062bb89009aa702842db87891332429c5074b1f83ce43f4543452d8a5a09122dbc5b722da16dc213846923092c66541919312ad24d62bd90cc8b6f16dc0508af88b6f3ea40508935082e16dc2c28fbf170d16de2bc8fcb0b6d24d621384690c360cac2348745a1120d1a2b9c4b7119502867d490090ae6028432485791ab610ac1b685b70b2e00d41228d57004211347fe80a68ae715cc6a98ddd084e11a430d832b0e8a13ec49a819d069125867a281e712c124d65918b1f16311d166ee8573084e42442ea85e70f1210a401a80d5048a105c1938145126a2f442fc85570e8a2fb22b9d0091f5215ca804cd67155e109a6a9c337232e186c05090088ae715cc86385790142354a863c573084e10a406a80350f120914863518989122ee2863d0910bce175420b84f7064e12940a291a10bf646722b9cfa90ae5402623484269f5315dc8c44573a31e15e48288572955f15e482845738ae6463c8d184170b6e16147df8aae9aaf15e430587830b9e355c7d487c2955f431c55745b788560db42bc8649011a186c19e833f01ae40242db5197866e186c3c184690b2e465c21545739432105c5d2918f0af215ca8d1c5791f9502862bc80a0a31f105c213842901aa42446b380350baa179c8c7857b048a0c9c0a28935233a17ec25489a120ee2daa8cecfc1233924d68d08935179546867e085fb17c1467e1c4915ca33b2dd483b89ac96570e241c38b2a8a5b143c2964e6f8712124a6a9c4fb1f961924046842b216a0084078860b1cde029c2e783271aa60c8a8cdc059077146660a28233064d35861c184a722b92a960f390fd15492d760f38f408f13358421340a196ba02841628788a32f00d412251958712125a693cd270add464e0f3915ea323172c2e68548a31f3f2c213518d85ae0c9a8c5c5d50bb215228c4c9011f9610aa5d1cba317522a1c7f18baea30f08cc4085185859e16e28c1ca8b15061f8c54250ed894a377a557cd2d155d0ebe2978529075e43b27d2c5b906563e928c0c2cf06ad45de2568b3ca2db0b3c33e516785a2035a89dc7c322130b442dc5103828a058a865cd2d154d431e7598bbaa0330b4480c50ab8bde1852853ca8720ce2e8a7f1c5ed1fc542762f7909989863e6284ac5ef0c2a16142b7405180a202ba844c2a30b7141de1c490bf0876094c8bb4e4586f2391253cc1e705e9263e4c78a7920cf079c87e5063890e1252815c0930875375e2ab8dd69f9711a42d94f2386560d1a760c1e505dd34c6852827899a717547c24b1f8fc62c7a3c1c7830c312f7e0a284d496bb2d74069842b025300cc010812897b73d145464ba58b0a3efa4e3cf45138d2d760508b5d21ea0c9a5aec1570066358421548e58346067c4724ae1858201ec1154adf811a3d0c251836d15b3045401b4ad38ac215944fb48a7914e243a42cc1a310b128a62b0856316b92896010812093a306fc27d47cb820604821e0c0df07811e6601287ca862f00943cc40a1862e029405089d1223e049c13c801f051e092a4e8c0310066)) (q (ReplayFast.packedGroup 6 0x2196461887910ca419c444486786121b723f9d009064e00c43f9482b8b76088420747f786ee0f623f9c035091e450a3f8c1710fdb013c093472190562cba2d7c8cb167910ee83185dc851740b4278828a86eb0cdc05886cb04890a2e145843b06ea43a42d78a2f144627fc5048a31091247044a389dd0552265a2d7d1c10b5e28044a68a3913c611e486a85851bbe42ac25284ec8b5f28142f785af13fa251451589db08f243542c285872156289c373c50b0e4116be50f85af13aa24fc154834d034e21e22d7c48908f227644a190d51ea6161426c90aa86eb0b847d88375177e0dd447182e102321d5c14586e70fe22e445b28b9f23de10640fe85af0fe62e6c089852b0be61dcc1cc917e8dcf0dd45d9837511c612243738fe911811b9e47183750dce1fdc3f68feb10d91fde7f588a48fdb0aa45cb46e79fd623aa1bac2e11f620dd2365c0d505360cba1bac8e305c204643ab828b0bc21b2c3738eb313321fdc5b38aff23de11e486a8ba90b0a17cc2a585490bba08341ba46e785162eb425489248d97238c17081190eae0a2c5ec86cb1d661fb44ca8b6315f62cc48f7847921aa16142c38b950be607f42a5852b041a044c3b946cb97b2238c14589b30d96262c57a82a911791b2e17081190eae0a2c20c81fd0dce1b2c4ab8f5510cd1b9e5258f5511411b2e14582a90d960dfc1a6852b0dce47ba5ecc28b171a26ce75988e38516238c4d98bdd22b205145ec49b391c60b84145920517e626cc58b82a91e462f624cbc9971ea5238e1708fb11ac20a2c9038b7517322f9c58684792402238a1bac375234935861708d611f620a2c9038c03175e2dfc591847911ea480625590e4a34f0aa48d34d6185c23ec46b051f78be6185a8acc3070db93586170828b1ac24564902899ca2b335841459159240e23428d3d0d5068e16141958f9aa2b3358490082e1051648145808de3855247ea6b0d1592402481c6b088c708320b8408c87570d960dfc6f191f723de469a6b0d159240e231c6b088baa4030b841459201240a2ec2900c2e102321d5c903884b11ee47bc255920122b91f2601287c89e470514791917a972f0d1c1958b9723ed481e170920586124342900c37f231b07f42954b97828a45ea598cafb16622d8a465c4af11a920ae25a88c88b874634804443b85da10ec7d590e9238a0a2c6ef84a50b8620ac581880b1195265e1a384d906562d5a465c8cb23f62e5c154899491a734b4526482b9bbe12948a389968b8748042bb90e905164714415814f0b862f6c2708b5706562c0c1a481a711a5480e2638dde96632cc44658475235942566968a708b8720ac0a2902d09aa2d848ac88be89ab10647a684d50b86136484a5201976e0a2c8e28b8b22b2236a8f5c5d51f4546f620c87f2a31b007c01881269d830eac295482ba3d615dc415852905ae3b025eec33717b92cce233842495fb47144cb84a9163d265e6968a7c8b5f2ccc4cb8b6515fa2e7c23b8567055216ba874c43b144210ec50b828b140a433625491e2939b3d144e644ed89b213b25edc5950b6510ee21d91bc8ae708342a7443b88762ecc2b984a917b515ce1458bb314fe15cc7a24811896243a221dd02d087643348e245098a1220442e48233231947f626c8618a3f315dc670443b851647e48fe8b8b087634b44ab443b8832480453e82d905de079421d837f0a5614042e891eb0ade05142c284d509b21852900cf4514f947fe2bb852e97bf13645ef51fd85162d8245ec8bd23f7069c1a651f9851634b454050e79e8a2702750d0e7092510ee20c8437087613941298ea109a147a62538383093118a632f862897b32de48f48bd91e9a2fc28fbc4891e9947d600f8035076947ce026822aa3e307fc29751ef8a1e14348d251ed955a129c53551eb8bb2143c80451e1a3c22bf28d7c323064a46bc17389faa3d32f642448ba0a3c312cc57451d5950212b45305197818a465a8d7c0890046474a8d4cf331c5e13a479b517f8062123c8d75177804e078c12080d6907345dc41c91bf171d45de5c29177178527ee8ea91a48b5f16bc5cf47bd81aa0f442a84757811200b480440a18142110a145c11d23c246a48bf839f075a0ec41d3828b0bde470424d91af13f61d5a3acc0250f791d5e3ac8757234920ae804882b064d45fe08e91e122fe40b4278828b142e27ec8e0c5ef066e2a6c7cd846f09c203148e049fb943e27ec23c887d13b246b44f551e7884e479623384692155478608e828b23c2288414591e3a3ba17ea8f0d1d11441477e28485870ae147762f589c4a3b7034419f8f94a3b311ec4f551d7a18a17728eac0cd048947468e18a16a3930d6410f835aa38712dc43e4de380c601a4207428b851647246f1828b074e470c8e851d386460c940458b5aa3a32c7c8de51cf8112022c19251cd88de3d828e4c4a11bbd470e8de91bf896e12cc45851bd85e20b6454c4de385160eb41d3837f09e22efc6f18fa9090d46de05d80c5038a455a8d2cb5b006e3f760a890089f53235425c8b3c9bc73f745ec4b5b85ce0ba401b4487a37217ea145cb5b09b2121c2f7828b1bc646bc8e1811b022a0324233846b1eda46941be4de3a202121e2438fa897bb0c94191808b0baa46f2243d02d16b613648e28487236e0cac19b8bdd23922c8c5868f5315ed2f7617882d91bc52d6e27885e116b6) (ReplayFast.packedGroup 6 0x27544b9894693ab251c4cb89d32385265e4a389d323c5251e05189d3128e265a4e9c11d06e9271e2f58a8c936707bc0fd8036935705a47c34999879a153a050c5790142110c26c841709a1265e0518a2086eb0dd41458bbb132e0a2c1ba8b8709520a2c7a28a90932f0dd4145899581462f2a4c7cfed08f9256e7a2895a930f15e4492498596ba271a4beca0320ce29ea4b6caa3210229c24b5c233019d25260b6844491c3457c2d5824f019d223e5f3908116e9121e24389c3150e460c58c87750ac22a22243c5eb1fc6419c2fc8a0d0ac21dd4508437592d60dd444788e123722efc50b8a8f176614146c64375890e2f740a7833712d625242548375219a25b47a28a9492db3d144ac91930aae15845498775152d2526051888f129125ae28f888f890e2f740a78375866e0b84058837503a63dfa243c88f090e13544d04487890e285c447c88f12d612a44b689739e82079c4b8cf4512b125b6243888f219a25ae0518487129328844a3ca9920ce269a492c58f0b65223e243851f940a147c0f389928a3f43f453e44878a3e223c4928487127b12c446a49258a3e23860518bc2911f2e1428fc5e501462384840888f124a4524546888d0a3e29ba492cbb911be147c5b948e388f24392470c88f014623848a484a91d5a2a5a470cb0b11be069c5e98895a0d6269a447c0a314fa23247aa8b8e910b160c30548818ac6457a0a8d1ab01ad028e0a880a310df0a2c5dd415182a2028c5df425d84ba3efa0a8d1c102a113560f390fd151d0e960188fdc82a321bc0a783a50656051405181511342220426a81e721fa0bbc2e38a7289ab288c26a89fe91032abc5829123178121ee2608dde82a321bc0a783a5063604740a843a596ae24fc27041518146219c5c281510bde0a2c44091471149054605185df10ce26843058aaf014621bc0a7894712d2480c43d86dd02a2225449f83a50656221489191c51461221658a8555162121ee8c989dd10f628c2440c4a51f3121be051886f023a220416b82f1142d22062ef85ef22020a5a437c5df0bde028c3f982d705c2285c17781e7134121ae0468ffe90cb26ac8338aa2826b441c09a803105d24022301c0552099171620c907689e711e4279451f8956467a276c3210656448a17fc3090c05097620b82a904ba023c893837f08890a5e8a0900881474704051414182360e6c5ad40a3814621942ef860b0af20a2c0a0851f052e13b417f8b53132a23ba276c987132a21ca17fc1e721fa2acc44b8a692326449c1f991ac852f0bfc2768981052e21ba276c2a909da11ec8d344eda3f622d217fc5c510d6158c23d85a90b0a42ac17f84ec90d7171469689528b8b079c15485c50ac621ea2e2d0fd069a069c443451f828221942ef860b0af20a2c28f8b1b12e6419c52a451f8282028c145851f1a5a293a28fc96b03ce0bbc2e282d90a3e158c5234141814621942ef860b0af20a2c0a089d910d627dc4ca888490d7276443589491bc62202435c9d911c2250a0a0c11d02810bfe25a88688283028c43285df0c1615e4145886b02820bfc4478a3513ee238c515488f911e27c4440847b2401223e470893d0ac6223a470c2a910f6158c8fd8876911f253449e8db7129121ee1549123065645b47cd486b814617bc18484c70c05170e14d8f9a85ff27a443d8a11052f11ec8d6414193a6278c4ef89d7052e2792067c5050ae1028e05188650bbe182c6ef84c1094a15e414580cf0b86451c0a088e1111e21ac87e4141834e3e7c0a082f105fe2a322e1d1471605033e57c88c9171a069c1a682a91325028e2e1814f011221944a389250636028c067494781aa251a492c8670b86177c3a888650c16377c2608579112a24fc1958924927f3e6c2378b56924b27644a19123143d0e962cc83cd1afa15442888513043a3db41d2840e912b053c44a81510112177c305857909c224fc5ab8925072a0e942478d6692d315e40318067017a409c16a822a924b053c49287c2928f0cf4067c4e116ad028e17482e723ca028c1ca83a51ed9028e06785d90bb611140518b5b07920df249fc4e10b3a42aa2e1c86710ca46dc6ef84c10b860ba48ed87f1038a049c0b780c300420e942158444912b17bc2ef8894924b027c2224895912a42ac23384e0912b11a4722842a910700d4247487f867a3e6c14d80b090cb470443248799656124a438c4191f7d2196438886710f20a2c43f8b0710ca11d48d688d690ff2bbc6ef84a5130a22d2438c86710f221fc49b89251106263c23a91ad112a21c2441ca0108ea46b4441492593c625c48338a5290ff219c43c828b124a24fc4a3886508ea0e1443f91ad224e21ae0f3886a90ff11d48d6887e928f27644b48385224e079c4b6493f851621e4433892513da297c833897c924b24fc492894710cb21944cac4b5130b069c4b3c4ef09b240d45ab4925927e249420c8fbf0b0a42ac26c90ed09de069c458493f927e259c4a3896992d2419c524496793aa251e23a8385083210da49fc9d312ce419c523493794ce261483389f4924b25dc52c906713cd238e25388cb870e4572461cd2d14bd22f620c90bf2332135243cc8bd10f2219c1458ddf0982281c4ca8b9320ce29fa45ec87910ce0a2c6ef84a5114b285484a8bb511430e2424c487990ce0a2c43c8ddf098228144c98b8720ce29f243cc9371bbd)))) (q (q (q (ReplayFast.packedGroup 6 0x272a243c48701420b842e780cd0f92420426b8f4103ce256c8ae8f450712255226bd0e70712135c8ae894489af17144c2448781420b8406687b91e8a2d744e140a18f920334243883f09ae467c4b884891e8a45741bf8a790142270226bc985133d121e066874f019a1ee406687c9107e1d5c2f387e7014617d441284871e8a42042bc833d0ed2172c26b483f907e17948408847233e3d1453748478b3e17947a288a112d920fe3a785e521021f9c412cf4514da10646eb90bf150a08cc6ee8bdf064d1f9e7a28a7e8f9f37742c7877509ba16e419e91668f9303343d38ead01991ee67a289568f6b26cc17e47a79c6e17ea3bdc48916051d3e7a28a868a130e242844749866e0d6c2d8861689270e245b940cd819a124c17082d705e228823a0c5d51f3116de27a825a8a3f006c09344938a3e028c17085d5213216dc3a0849313511d061708a1c89271224249451f8a3e028c17082d7213a1d043a4915d070e25ea3a4c2f3119627aa3a0c99f142a079c87e8a5f070e2a9228fc2e10a3d1cae4de81e71479124e2498387126d1c960a791968e2b17c484c46879a5a27aa2f3c33f029e0c8a284c3871659135e12d84dd01ae027c719437b867a165c30b425d89ba186a066c0cd04ba17bc1bd89d70bde17cc2f38687092a2da45d584191e9a0514284437b8bde2ee212ec0cd04ba0dec26b899d233e264226bc25d019a0dec4eb868709ae0bb45c7919f12f91a1e5d78e6f16fd135e12e80cd06f6275c05187570d0e467c50187e70bca182c3f98583028a135a343c9d714262da42f291a30fe50dee1bd868709122e2a343c0a3213221e45c5437b86f6122445e8b6086f7028c82885832132177c3f981450eae0dec24987b909af134c26c825a86f7134c26c825b1e9a1f3a12ec0cd177209744cf8bb703ce0bb405185051bbe148426188c3114a0e145b1425d90ce285212dd0df0c2903360518757085a033412d85cb0bde223c4eb825d03762f7419b835b029e0c841478245004e1cb426e894684bb17bc2f3825d1376258c282916484bb17bc21685cb111e028c3ab81e704ba05140a784d309ae136420b837b06fe13b44e990670ef513b619e83210536186a1bdc493224e2eba12ec5ef0b9642042f980a30f920c8a12dc0a3074a1d5c3a080cd09da0dec4d389d701460e943ab81e704b6051426984d709b2105c30c8615067a161412e860909f605ae0b5844884bb053c84080290bba1404290837f13a6211c3da825d1095096e051832320120c9c7c887f3067e009c11991130c12096c26e808f0c2a11a4224437b81460e943ab85df20a21fcc014814f0516177419e85010d0e1c9405185df0eae0e943f980290bba1404828814f05160cf4343874906f61cac28a801f0e291d2624489928e2b051426984d709b2105c6a783b913a51a1e0a282ed03ce14841bf82ef12d2171c4e9841709ad13b60668bb901462abc4d4899f2326377c26188c30ac62192066c0a3074a1d5c06686870e2a13b43a0c1bb17ba0cdc54d835b029e0c8430b84dd1f1a0a3c7c78245006a074c8bb848f0856027c145860908911c562e585ef0be6420451d8951146e276c51e44ed819a1a1c2768a1313ae1252276c0a3074a1d5c2ef8aaf0fe605140a780290516177419e84ed129a250438a894f06f61cac4a585551b6a1d247e044ed8146177c3ab83a50fe600a4145833d0656177455784ed0e82287a3a4c37f082e274a276c06300d21d3c276874922b91d060a780a30bbe1d5c1bd872b2246278c4ed89e08e57028c0a78513234a1cac26e857500ae274a395c61509f6166486c468781461a1c0dd8337060a0d62343c5e521021e9c2f785f313ae1a1c42387411096276c41f4687904a053c0a285f30bde028c2f290810eae1a1c4ce89bb137a26e42aa85871b6a3f041bf841713a60cf44b583208d0f20940a280a30be617bc2f2908110fe0c84119872b1806134c26c8687019d1cae39582a9069a368c26949d789122e3a43fc5f30bde179484087c98656184486987c8904b17cc2f780a30bca4204191832b0c2213ec0ce87c9228e26723e4c3490e562c923d3c0a30bca42041d287570fe600a418b828b06561e9c3da87411b520d1a3d3c0a30bca1d5c1d287f300520a2c19e81190bba053c840837b234a2f4c3d389a686f70dc41bd89d28f4f17748a1851306420cac891872b9646276c59043178bca028c840887f13ae009c0318069048a0c8419584ed004a1f2438f9123062d13b62618412819b285421680a3074a1d5c2f2888f0fe603340148337051746c430b40cd885a179444790810516009c066872b0f4e209412284ec911f17bc2f98be5111e26b45f189db8aaa161c470428b81461d5c1d285e521020a2c0148bb913af17942ee814f0eae028c43f85e5023205a427d84ff09ba130c2ba907513a500a60a785d3091e00a41b8837913a6275619e91bb0641274e222816b013e21be27d84dd01ad0a2e2f283230fe60cac2f791251619028e051828b10dd265625b88d68517265414580a315223d5446b49958516028c4ca496192c20bba2dbc5b7141d272e7a289ca928f0b3406b44d58bae122c8d040a3928e2684051894709a9265e288916e8ae715e481c43758a2615ca051c99701460dd408e91d08147251c05189d31465251e4a389d7096e275453c886893af) (ReplayFast.packedGroup 6 0xe7c293400581be001245ec4a509fd229626584fe911f12c425688b08f33150c2ee46298f3218a2440c1710206447a43fc057024d21e62878846857309dc13c82b9049521ae0b8811310d521be127834690d7022401b48658112022c193484b9a8a39241288e3e908f15dc294476b9d3a1dac71c47d9811a1f6241fc19b064520d641a8ea51ad2094c7254835906a093c12a8d5c906b351c1288e40904b0a3c123469380861a4a3f9c1d304911f9e0c98fae8b8b2ee42e28bd08fb30db401b47418e822b042568acc8e8312a43a04799a3aa12cc3cc47b993ae2ee23ccca5b14c212a45354767822608123abc36b0dfd1d268df8fa88e8312cc55e410d821a1772392c5290a1a143c390c113006d1c7e4bf84a912f11bfe17182e5006d05ae0b58b0a8c5347b454544a78c522bcc58084a7162d18a68f084ad09522bb22f3c8350e4116de08281070bb912be16d82d91485117623a845c890f02740b84471a1b2035c04e815c88bb0e0c2538f10851726ac17e416b95f212c44514025814212943148024804f2e3c46f84af168d009605084a50146009427f802709ed00a622490b508423da2013c0a32102173c0d981b90b9615e41bd84dd10d605ac0134025814200a40124141895a0502014c4a5014600a4145845d08e225ec25c886888e311c45a184b911b511c61d285650972464c43e43a594ba419c4f5428b80520a2a18bc02b0a3d0a2e14582ff932612c4434428b85162e346a88a7c851712c446d88dd10fa15848c94029894a00a20a0c4b9119104d65c184ad167500a617085e7014613dc27f84dd037205a401340258052269c01480a30142129484e8025026a264c14585db09461ca40a040298052028417f84a5062e028c25284f709fe136439284dd03722ee44eb84d3028a009c16b82f31441009e1919009004e0c9a18bc28b0bb60774251879906fe05044248aa50ec50bfe87680a085170a2c238413590d212bc4bd40298146028425284ff0142129401485ef05fd00a60ce89a7023a04d42f282e1005217bc18b87f2826b2f4c8358b0a80530e943ab80a30ba600a43f940a18146028409a8629097a16dc0518749090e175438f45b7826a028c05085b70dfe06ec27f80a3097a12fc5e88b47134e079c893838516e51c7e05186c103762f7419b8a9b0c2e053c1ad84dd052a251a37fc0a30c5212fc5e884bf134e178c84084bd097e2d1c0f3888117a516de09a8629014602843b385b68c533e5c05145b7897e2882243c1bb066e179c27d835b064213741669010826b121c4b98134890f04d43b391e28903067427f445d8742077424584ff09ee05bc7b48444804b009438f4027804e444a20bc1b309f5096e0608293053a1da209ac7670142028c09a845d082e12042ea82e706f6091412d83248903028c20b825b0645105e2f180a32102377c240831909ee13743098427082d120605185e30902096c05182970c2213da240c49f01460cfc1d281330bc6420425185d3091610a47cc830d1b723bd4774808506ca096c02e815f061e3e1c8048de91cae072488d80ff008a18a222ec135014602842f1860b0b06117423885db0946046c1cd825b235d11c60518757064211c4120829b0c2e174c251811b073627ea238c487039d117605180a10bc6182c2c181350ece0a2c2ed8319094644dc27b86130e82105e1868eaf17a23bfc2b68ef485170cf40518757039e009c804825b82d213fa0e7c4f709fe137486c4135814602842f184bd097e1e6420b9081026a1754173837b048a073c3ba8619064a41bc26e8089084e17642ed811b09420df45ad41cf826a0cfc17380a3082e17541bd82450bb6176405085e321021d9c25f830d097a1e64305830f0236128410381cf09ba13d4213915716b60df43e783d6839f057c6ee825b0c2a084404387430ec616c40f381ce826b028405184170ece12fc18684bd0f3211c42f180a321021d5c2f390e109ba109c25e877520de0c847c683230b3e04d425f84e302be046c24e84a102d205b414585d10c1a0df48d281d322ee036416887b9090216dc22e87d908661bfa3ecc99103ce280a22ec0851a4a35346b88d6d215a01740c1853908b916de7668e1d1d0e35ec2db8ee2890302146d78e351c8e350c7278e551ca201740c1827f0866114424047b99ca635cc7628edf1cfa385c2dbc3451f7911c605084170ece11c2276c36b07a911c605184bd097e1e642f3833d08e213ec26e86132275073e71a8e471a8638e472881cf00861f62238c33d0eae028c2db816909ea43642f9860f20121924238803507a9105e05080a3097e12f43cc85e30c16160c27685d509421ee430b858517a23efc06784170466429c22247c9947a158c4fc47b98baa0cf419f831b1f221ee48ab886e8f7313d43dc85750c291ee6250816f088915d6234886a89db028c05084bf0ece0c3425e87990aea0c847c684ed09f613741908f8d0646178c3058583023612840b68445085600d41228207051e08a2276c1b909ea13b416a8769845e44b411445758146178c3058583067a12f424e84a10aea184427d81b902d23dcc16a8f87046115d605187570bce0a5c2ee816913a613ec23385748ecf0474050474f8ab230023a4c0251e8a1d9a2e2c41916e5135e3a4860a890f009c12240cd860a43aa050c0cd01420b8424382d712c2)) (q (ReplayFast.packedGroup 6 0x1d362d18d268e6b006c01586e10f0e0d2e0ce851f0e6a1d342b086f3105a0d2c3ed474d858e147c37b8831096e3d143bc4735818a02ec0e28735010e15fc6754735818a02ec0e080a3018a02ec04881c4869712dc27942c7818a02ec16381c5038235040488d4101450bd61a68746858f1b843d082c71aca13c43a6875f05460674045808906960c9439a876b05ea1c5a3b5c08d01160d343d487ad0e3a1dfc3d881e71ce50d2e3d0832b058e0a8c0ce834b0f491d7e043808b20fd1d3600d802d19e90b1e27886e1003600b41638cd1040d0b1e3d086e10a3e17d418682c685eb147c17a87470eb60d242ab832b0eea1d7217ac2f105b60bd40f3878e8e6b1d347f38784858f359427887a10dc206742dc8585058e022c0438271011a1ea43d6879d0f621c743a381e710950b1e163875b0ebe1d54438874c858f022c0438271058e1cec397898d10e21cd2163c76b058e093c1298d62858f0b1c6a147a18dc200ac00d878783760482391c4b122b91b8637084f1018a02ec37481bf023a1b846b287870a3e1e843d987ef0fa21fe4677915b0e451ece3708d650a3e204437686e509124652370c6e9018a02ec0df811d0a3e1b843d085610dee209c7f587fa8f431bcc40f8feb0fe91e2e28f87ad0ac21eca370c0c501761ba40df811d0a3e1e2c37087a91fd61e823c5c6e9018a02ec0df811d0f0e1bc406382d5033a147c04680871ac2417c3c54d618ff641ac391478b811a022c3c58d610dee1bd437686e5055208d420c8ea29ac312c483587a68f171b646cc8fe88f0f2f7c28f87870dbe3fac3c54d5d8a3e1e3c2b087949aa321940484d45824621ac0934d258046021c017801b005a21aa67bcbdf012133d616282068c4f023404386268b930b7c2e44cf199b240bc260831699df0b1466846e997be1ba228fc51f10ce206266cc3090db53346043808b22a9147e40c8dd522ae3eac06280bb0a3e0712315c3ef0c55147e01585ef1492147a666c57d22c1208e3c5823510452ede5db8cd9199a093c6684cd984a2094c6784cd7843a153a667c0c7018a02441a04c018baa45f25fcc16103552f7e045808921f12f6639f8845046a1e525dbcccf19de095467a43af8afa0eba5d9c03500660baa5d6c57b20a12ea62f98ffc973f09dc07980a8973b07dc13942dd85ba0bc25c8cc25172233025cdc0f522592d961f483f516c92e5e19b8d4101212e568ec8a1e972718242dd4b6596ca32da5c8c3e9196d2e2e07380e5192124d6806854a856f24d40514151856e05425c1c0ed05592d9e258887c96cb32c402c8b1896c7072c5b0c27f04152d767ae89d296a710fc1dd4b4381c2274c21890fa9327039c4c94b31805e0f62595c4310621233e25688ce9637013480d4b198bc2178c80d48cf8972159446748ef8ab623ba588c55511e12c162cb85b4960712c446b4aff9d0a36ec1818ee095f70c148c04af5831e06246694947866e24fc5ab89471f352bb618f80192361251e4a391ca86f30de42154acd8b6e00da559c01f20ad2a9623b8f149547013c0574a8783f215fc29446e78dce42aa4a2c46f128929fe1868228907f065441f4a7380b601740308cd8919713a40d64047808e232a4b9c0570945141e2bf8972802b095400a80090cee18fc316873d03d6141c1c0851c94e315f429746a78a6e1a9a537c08301023792536c0db00e129562ce846f0c31294e14d824a949f250430c4a4b870a1472524c4bf1f31291e5238e951e3e14e47984a47948e3a342998e96948f14dc29a8f20948720ec3a181e70ec528f6020825522c61cf251dc1ad0d1b19ac3464a3999ae04fc09c8db8946f067425084fe909710644254a35805e0eda519d143048528c60bb8139035101b601d806c945f0a047da454d8a9a0eda515c3071ebd0f161b384590789289e01d806e944717ec50ec5eb14b9284e00e8033076d24b601a803305d60dc2488c69d0c8d215e4968857034e2442508c0eb20b5228e024812688cb03d40e2437388ca0dcc1ec46a78d4e0f1400780151eb5214e45181a70346214a451c8a303422432507c3e520f528361b68b32941303947fb8070940f163c2a44a0380b240741034a0188a211fa4ffc059040d27f618481fd13f747ac17e49f78b260d024fac2ff134d27b602c87d893cb377c252896693c714e429a8eee93c303b480b40b980b602e24efc0ed055e11fc35d869087bf114c1ef49d388b20d9c1e149cb865647f24e1c0e500e1206e1d3857f103527060f2822c8ea31d44696876e8cc311840e586608353038c0d48fdb00dd019e0338063059e08ba4ddc3a722a526ce88780709357178c24e85dc8f570a0c3d549a9814a428a4cfc57f19ed1cf606f873c83e715fc0f943c180c20f02005c05d00151b9e2f886e68cc314e47ea866093270fd401f806e8097012c7d042c797f20d3215bc2c7056e035a4c2c0571f12048a4bfc51107a125f62f7861505422d5a4b9c1f919c125c6024807a92db17cc2cd861692d7083c2a549698aee24924b0c52717461dca4adc0570769255e26f84fa92a3185c14d89d5064a253e0878156929b06f44a0494b8b2a436a4a3c357128b0a5489a494186760ce406b4937837a0d6a259cebb166e12cc5ce48db9d92395c6bb8fbd1d01112e043808d0895164e15e85930b71116e2bb845a919703bc05548c38a1a) (ReplayFast.packedGroup 6 0xdfc20a4a37882a412c2094a258292134a311cf6b2045179e2f090bc85bb0a7c11741e9927a3cf419040158396017c12a804100fe19dc00a862d0c460b740f44141828222c42588b2e8b5f179c2d78b84904f128441646fd904e1bf46904a0781f20712500c05709423e2409349619bfe36c409c8cf2927b0a741084911865a3e7a466c19f1f4d1d5e3ab861891930cdc3ab8a9a90d7114c23f484b80860e3448880968a870afc1ad453d8a8614f40ed82ea908b0b341af483d82ee06aa41bc5b10c1520c62f984dd0b3218521d1c3a314e11d5e1ac8357128a185a034c0690ead20b602b87390771209e04786fd1b5609546d9482386ee0f42410c01f0062048a40fc29d2105204e0609084875f00c401a91f5075e0ee2402c1190226265a3fdc2fb223d1c5638a85f1046e3dcc7d18a49061204943fcc8a3020605c23fac0f101591fbe07a8d2e8fcb17cc30c47e1a07e18623eecac1034e2ae23edc04f02e11f4e11a91de8fa3040c0ab47c781e21f0602780a88e9f2e5450b46cf8d9e45d43a785650abe2fd23a7d17517fa145c8ba874e829b010c06e8161223a05323ddc19b0ee91ece871852a8f630af458247af92c22e8c871877323e11eb62858ec08f53067c1a447a581e608ba3d0c2c304551e762c082788f330db42154795894a17f23c9c033144912ae25584b1096e2e123c8c08d08ce44ca3c2c7851ad635241278d5e89572f0c2558b8e8f171e2c46f478f832a3eba3c5c78b127a23323c5c4a911911e2603f827d04a23eda386c2850e191c0651c87008f0f06240818d5a8d5f11540c386c885430a8489c466380c62b6232fc049211d107622a80e10862133c0a686630cbe1abc321841d0012025a3c2c7851d4e094c726478584aa0944721478181d64232367cb4f0d9e2d645af405380a61f62133c2670c151dfe01f83f50e211cc601e87308ef309fc22983e70a6e1c3c35a8fdf0cf241ca3bbc469052a1c8a3b5c45307ba40f23b0c17b227d1d7e148821084130c0c10445478a7e151c2ee453d8a7a1e62397c17b0e5d1d7622b828d0c991d6e0718755827e01ba005c00b07851d3635d847c8e8f0f7483c473fa286092a354c65b0d520f1a39dc0e701711cde23683d88e6b03e480f46e18b4e1b82086c13302160432398cfc300e11cbe22a8ff28e47018c07b80d68e3b05e414086c8850f020c143864c8e330dc48864717807a1c4607380708e1f03b42d38482841714dc105437988ce0de2386c08320411c2e812834502f228ea384c07708291c162bd82c517391c0e8b482308e033864671813d1b3d1bf637e8253049e348a37ecd1f04a236b237dc36322151bde8958bf68deb137484846f3999232dc29c8c7e8ddb01641dd46e581b64532371c0530bc2178c1b68b528dc310bc50046df8dbe14d429b8cb88dbf32042998c768db33fb423f462780a62c6228fcb9107ce100460d444b9f8e002c00983c2886f0c9c0c98320869712242684155821e055216bc0f7009a01ea163c3e907ba341a0b2c2cf046102262d384368057175c2e98a0680470b5c011875500461b7c22582c70a3e021c015801b0112189c41385670ab61f040b2882080470b1c015801b0046455c090402380461b7c22582c70a3e021c015801b01122f7c3ca85670ab61e043c881fd02cb3f2c0b883a70245008e22582d7058e008c043802f003600b40b2834b0ec221ac388434b82ca1b7c16b82c70a3e008c043802f0056006c01685670ab60d2c6a2462783fa1b7a1a5c08701120d2c0b886fc86970474381870d03fa0e9c7e54165861e1b7c225851f0056006c0af81490242048c37882f50696156c7d381650c4e1b9404986d88c4f0bd437081a10dc61ba431346e38de21cdc398850b146e46321a5c73f17b20d2c3f242f58afa0bd2370c19f02c51b7e22586df17be357428f88050ac21b8438886f70dd21e2c0cf8349065a1de2370c6df058e349236fc44b05ae147c3b085610eb5112e16391570895189e3d887a90f3a1b843bf444b858e35943138dd508961c5c5ef86df019a1ec43d4879d0f5a456c3bf46df819a1c72225c2c71aca189c6ea8bdf011a022438b86fb0896263439d872f0db21b8c38c444b88961b7c379444b811602243e987850dca112c0a4819f1ba11b7e043808901261bb436f86f50f26067c0a48d288ddb021c04586ed1046067c69a46df81260234043915b08321b7c0cf8d388df71c24380870b0e0a1c3c8ad86fa8e2f021c045857b22a11bce0468089103e1e3c37988370dc705240cf84191ba51b8611a834a8c4f00ac00d81210aee453a225c785046a1f821a5c08d010e022c04480931ab234ac20c81490f250bb625e84fe85af0bb4015801b05ae048217ac3ad08950b5e8ab82c7858e204c16b851f0ac2159c2ad88050c4e1b8c3e387c10a161e241bf83ad0e461eea16bc2c70dc2067428f802b00360d2c16b87610ac2156c3ad875d0a162a1c38b87870e8e0aa417a42d7858e1cd4045808905e20b5c16d83271ab91cd628f82c70e6a06743a6875f0ed61e743f2855b0fba142c543906b13191dae28f84190f6221142ad883d069a142c1548a870e751d7e28f87a9104e156c410850b150e41ac397474d8e6a1d3417882d90eed1d3616388130a3e0b1c37080bb033a17d4063808d0ab61d341a687af0a162a1c16a830d1d89))) (q (q (ReplayFast.packedGroup 6 0xe945974d5b81e602b23c6c419230d018e031878c9003018c4004b5380c62d4a5fbc06317ed080e0318202928f018c4a3491380c6244a3abc0630ead232603188c89ab3018c80c47b380c61eca3c8c0630f210ebe03183ae9a8f018c86e499780c6265a402c0631009150e031854280a7018c029471980c61c624f6c06313d90a8603182a082a3018c0a84d2f80c6438a527c063149d250603189409297018c4a5494580c625123d7c0630f5d1c9603187248fb3018c3ec476780c61d9a3e7c0630f9d1bfe03186fe88e3018c2384b5b80c62d6a685c06323a533ae0318d6695bf018c56f477380c61dca5dbc0631a5d2d5603191349447018c88947c380c61f0a342c0630d0927e603190ba93e3018c86c491f80c63d9215fc063057d20460318f66840b018c10240d780c6035a01bc063006d1d460318f428e43288c5a344898af624921d2c489123e1c842ef8f4f10220e944bd4721923e1224408872107121d4248fc86709112046244886713e102866d080a0891322c4244881113f2009c4054489923e179484088b11022142424b8489169125de01385fc923f25dc433868714b922d648f87a9116925de59f8b4712ee2d120e7c063039d2d3e7a7802496732d1459f8b47101f158440747418e822b1a578c1491bba1dd426c832b169e134a14cc24b14a60a6430b4ac58bca42024f8c9f11a5a298a4f3cac30ac22b124bbc0271d59253626e872c82bb018c0dd815d017e034c26f8a4e910717947a7480f9a962972403ca690ac229aa401caf10ac22bca16fc2df10191ed62c791848ea3377c2528498890f018c418860b0376121c3ed8171128244141ad472194b234b44f3470d8062220a375c06310020b344a646ab87123642339cf191e1e133c6f84509967214245aa463d85d20b8409044db80c61ed21c7c18902d206fa12fc7c702de0484092810703b9056618e8158831733ac03186eb213e191c35d863d0d56190434d86730c6a038421a845500860dfc0478dc7081a3c9c01183f308fa11fc27485a10b4e38a47948ed901f2062c14a80d70ea211a474784451e3a1c844bb83650626398c1c784db04be15543868eb88dd7427c32386bb0c8219cc31a863d01c210d422a8043011e01fc02e818519d61b243758e8f0ea3115479383f308fe169c76c821b0efe342a375c27f1db20dfc3bf8d0b04421bac79387218396413a375ce631cba351c6758e6880cf018c08c872080c71bac0318751060e27ec03186eb061607943a880630dd61b6c403806713fa203c088880294631324209486f8b3a186a40ac363071919861b186608fd700f451846fd976e20d409e86fc8edf167430a47598afe425a031c0630ea20c24375c8151ab241843ac40cb865a21bc79f40bd8afe4142031c0630dd501962528f4480c71d4436e881500c61dbc7a284b10fd5018e06580bd00c604740df40638dba205403280630e0235662528f450edd28ce2bd914e890f06dc243431f8bba0c7c5194d49969a158c5f9480192821d5a163c2c71a2e20047924d0d85322e72163cf7d058e34326a2c3851b09272616f82db139116a67fa8fd916ad15be2c3856f0b51300e2e984c1219d2a860cd8dd894532a845fd8a291805350e20384ec88970dac20380c307a1003e6c48f1b08663c12005c44b001e002a354c6a9025d1d8627487609a8311841e3458d88ae0a0c2d2858c9a6b1144218847d1fda02623c5c4ab0f1534ae1e5918a9a532adc592832d15cd349e22b85a50905349607c835305a916b67188e2b0a723812198c4790b5a16146ef90ab094a13641984d2389fe063c27b4d21893e3d8a68fc4b911b933d6250812499df11a421246e181da0fcc3704ceb8e8e42cc84f478d81161e32671c08120091d8622880eb0ec240da2b7c42f0add334619b8320959b018c0248acc9973079c7e84c77809a0eea5fcca7d111a12c454c49b9937226f42aa89b697ef185c4a286188107020c13e864c8c43188480989d2929b0d5c4a6835e840715fc10181f30ee52fd63a488df168e12d45e14bd98186034c0df4b1388d2004251acd55091a0482273c489029244a424a84e71f4d272e39e8fd30ca119be00d8a3489df069c2778f9e8c3f187c33781ea89df272c2774ad3831a1f82497c08704e1242e85282708407149c87182030a5d1a363678efc855b03a4156868d035d23a619690548f932b4c3e448ab83960054104485990b22c4c497819f11d1216e47588ab0346216a421cbf3108624ea257c4af05e12146428890b034e24725cec5d50b9e176c39f4131821604c25cac5d90baa176c8a181d914a6152a1f5c44507d6110a5c2d1cf1f2903760ba80dc84130a24104445f88be0f1a163c3e7058d2786072807282ff115c4f040258a2e0092050c517014105060688140800b05fc002462188b2188238bc4010e2d29b62c08e088fdf018c3f7474788a61d1a3bbc08d0eed289e06d8a2692a300ec53647c782de1f1a365c33d12a1012e031804a857315ec15c464b80ba192a145c2e10515050619c86ca804f05040134b599ed61122381c703045d2d4e02a8fa081bb03745fc46fb85364322327c3e10df5061e0c3864e9227046c08a89969153377440f877490b321640d081a71225216642c88a8969f171c18a4b198af6425a582cf4f01452b6616681b706bd28ee0d389e49473) (ReplayFast.packedGroup 6 0x22ec0cf83490656440c8bd431595d6096c6ef8b4500da2cfc48d8315158e2d240a48946862b15843f185f90b7e17044e38abf16820524512831509b20cac3f244878ac23aaa12dcaeb074a096c59f8487097e129429e872d1166067c1a4832b1f3616145a580cf046602c45308d2d13dd14f61d28487097e01b429e4487894a121c59f84a515fd096e12d86dd0c391cb60d189668a7b129448e885112cd121e3d38b5e85bb01b448d425b874a096c25f8aeb0fba0c24561425b890e0c3444182dd04b614f4514880710062d142b08da513110b7603684a505b9121e25283a5090e12fc1848aeb0bde2b0c44d84ef15811b060cd8621a3660d02243c62100da12943df825b090e201c4018f451301189615a82c301ad18861d284bf0c3b1294390448795de298c19688b485bb121c57988bb12420b743d44487943a17da16ecac715e60cb453541c9a116186a03ec0e7216101b6036807d074a072421e85e305ba13fc58242dd874a01b403e8b2d05ba10f619b81b7036205a46698f85064a1754185c0630c2d0726036807d066e473c185807d074a178c5a683a50bc6182c2c1807d00da072416ec2c10f3d072603681bb099901f60368fab00f906a626786208317062c0d48431085e35ba0d4cee5086a35ca0c5cd751de610cc773415d84fa39c203ec06d074a178c0ae8f4f022a062c0d481c90ba6127424f8bf500fa174c0db82dd06f2111216ec6190c2a02441a889410b321a320e4c1a9074a01b40ae81150316178c3058f4f02be072416e85f3099a2fd486386cf1c5e10f479980eb0c3a1844306835906b620948e48219090d18768d48b3c85bb0e940d481c902e204543c782dc890f1b3c7978e9b1e72365c736900b1d850b763f38618839306a41d2806d02ba04540c5811b0bc63d3c216860b02be42847b982dd0be6024481484cd17ea431c36784ed1b9e37dc68c8f271b2e0e6c21e8a73010203fc06d803b006e3cbc04b81c90c491186667894085bb0e942f1806d02ba046c08e8f4f208e06a408a818b0686057c2668bf5218e0e6c16e8f6101aa3db423781db0c2e0d4469288da85bb187430c83391a4a20d44bd41a9874a01b40ae81150316046c2f1860b1e9e021c317809f088208dc16e85d30bae122c24e875117ea11840d4861706b6467414a837514a906a6036834302be3f644a0861308d6121c3678e2f1e2e34646e7813902ee00fc0d4446197ea185452790290b321b3c71791a91a32373c09c88b285bb178c3058441218d062e0dd818b02e21f9c7d782dd09be1f9216ec7e71f5e034406984df10dd09b63f38faf09be18620c5c6c1013e1cb426e84df01ae250415d8fe482bb0e94596815d00da0e942f1860b0686057c08d818b0ba617cc81484cd17ea431c3678f331b9e2acc56f8f2f04da365c2188b2884db1f1c11b826f1c5e34643f58e6c83170e9408d81151ac209340ae806d05ba175c245849d093e2fd413684610ea2062c03ec1710fce01f430c418b836e062c3a5c619239a185a0c5c3511282062c23586130d1a121e10689ce831718548ce8599031511863e68b1f0e95062e3678f171e66365c0c58f3684db0e9424e811b00da178c305834302be021c3e3823704de09b4134875106b63aa47ec820d0d9e34647368dcf0fd638ba16ec3a51ac20574266891082bb0e94596806d1f2e0e94036815d0be61b3c25287c882bb178c30586c1023612740ae86c1037605b404e826f04da121c1ad894115c21374230406d95d62d1416e83a500da279c08e8ddf094a27ac2f18b051a5a24b444342dd85ba279a5a7c5ef14912d365a78b3e965b178c44249e7968a279c59f8b2d0ac22d1a596ceab1a5a29aa57fcead168d279e1d2811d13d501b60368aea90c73f4427781e710c501b64f38d6100da1f74561cfe710ed24b653088e314b124462f184a302360ede49683b690ef27bc4df891110ed1f7644d8ac10fba27924f3c06d05bb17bc52483a480db01b48db82dc8a7b2b0c29e8b5093032d7c6a488bb11c62cb23e4c5fd168d1efe2fe8af316be22ec59688e3169918767a88fbb0c3914f65778a631b4a2602230c1db042224f414f861c85bb358403683a5061a118416e85d709162fd4266868d02361d4410691a088c317cc5fa84cd0d190b761d285e3022a046c0368d6105ba00dc0ed8b53061a105e116829104510b762f1892d218d0b5e11682d704510a4607b807a84b7279c563406d874a178c59f8d6104b6137408a811b0f7e105c03686cf0f9217cc48986170522153c87788228523178c10687510a7904ce5d9882280db0e946b087bf082e096c26f81151f5e04cc08d84dd02be0c347708dbb1bd6017457580ff00da03044b6807b20de33ec77782dd1e02118457f8f3d05223ac476580e50ffd2bfe57f8e8513c6299216ec29505b901b6271815f13e2035c70d83451d961c8c0798cfb00da35e220bc41704b6137c40f83410182358a20bcd610619096e6b0825b0fca1b3c1868ee115d62afc1968a5c84b7105c6b0825a9acf08dc136822a84b70c3412d83409ac70a4c3b44d61823a0e924a3c8e914d524de069859c86170c2c4a3425d89be097449b894a84bb0b4c12e42b7866e473c1ad91ab0362252c15b425d857e252c12e4d5f866e46d454d4d5d83762292597c33722f60c143c391ca8f9f377426f87ce874b)) (q (ReplayFast.packedGroup 6 0xef409a82cf1122129c0da83290ae6008c428825d066e2f741ad8af50fea12b419a80791abe055c2ea80310a4d09762538135065206d42a18573114a09744e48806914b157c41a85fa912316542dc4807900e155c4d88b7717ae456c5f64835896e20d4447c55711ad201e49589af17d2379c5ea43298046201c2bb8bdb111e16ec6ac84df21ee17a20a9c2e9067e054c194488f894e157c2fa878b0bf52146011829d230201e48c2833b1295201e25385e9110e155c43b41b580460b3c2dc85970b2a06d22f4c4a70abe17ea12ecadb0aae2b720dac25d100e06d427d425d8c2609722afc5e90abd14a62bb8023137614a4417c1151a5d1f3644884b115011f261d388b48ae715e41d088510ae51f0e17481032011150e066830515f6063414e807903810a761678231045e45a414e8356895b07042a143a987520e5c37f44a78046129c25682c8894f129c05187b50d811ef62fa878a8e8b0bf408c86fe8e4b0f2c20744a7894e04d43da87250d8237743ba819b0b1e44242f982e106f61f0c2dc82190f911c966ee877503361b041708f6f0fa23e1a360cddd0eea066c4fb468780f208aa231c34906561b020c3c463030d0cd60608335105d149e12280d71d3e03ea253c969094e149c34388ff0b1e3e943ba4687894e149c011858f0eea0b2419586870e8a2772343cf9d13b1149e2538135024a149c4e24629a3a217ea293c5eb0bf6149c8e844a79a5a129a2c9c7751bba066c015853d879a1382253c4a71521149e1678023097a0bb469185930b7206f429e44a794f22562164c7751bba066c3e789f6826b04d42ad84a705922d1209ac135094e2d02164c023026a149c16486290aee2e8c0fe88470a1a1a1c2f4878f0bea22c2343ca65116e3d14258878f166918a6164806c8b23046439245678bf6157e2f58a928a4f149c25389ea8a4f34b452e84a78abe159c09a82c917990eb61d68526859313c425342b785920ada09ac1350a0e1f3229ec59101ad04d609a853d023a1a1a29ec629026a01b4343853d143a142c2f185fb094a17cc27b84df0f7a0b842ee87d1093e3e1c7e547bd826a18a434387bd00d914f631488a50bea04d4036918f0a7a299c4a98a69120a29644548a608d0f223c31486869153024c861841914bd22964b487cc911f18a452e47cd80da18a631485671a3e1f323dec50b004607f445d83b1073e1bfc3c7820d03c63d443de82468f9b159c31487a68e830e7c38dc2e30f1d18ae315871b208a33f238fc237046118a64b484a6896717cc2c787751bba137c3f5829d0f9e0d02256c0230be61bd42c7877506760afc2dc44a7894e12e43e644a79e8a159454841359152141c454850b0bea12b438f8a5b166e25e4447918d03fa0dfc670857d09662ba409a84a70c52369455e44a7894e3d1209ac979164e24648158f45083204d2259c4ad0e3e296c2f585f5096635743a044b3911e22a4285918d03fa12ca447c4ad0e3e27a46968a5a8e8320e42fd471f928e12b42b38b8c8c5347d4170900902d22292256c4ad115207f44548fcb06fe223c75044b399c215f47c48fcb00ae048a253c5f50c5212cc253871f014636943a044ad911e12b44b389ea895b25ec4a38567095a27324bdc4ad12cf22a4467cf4103ca233c7e5494792d222a2467c37f1d4122a603685670aca2f2403688cf0aca17cc01189250b1e37742bc87eb230a22a43e789471e8a2a0a4a3c5651e8a29d48f48aa6925b265c2a5492189ba06fc03c8a36923b34c411547378e6e41c430a491b8b6e048a488c50b1f5a0dac8d048e785a20ef246dc3a7097a22d245dc1fd0a1d22d601188b51176128a46cc1e51169149e2be8a71022a149a45dc48b091a07fc0f88036916b14ac2eb84a28a1f008c295850d0a1e1e3a294c01d076214a4293c8c30bc2008c29385d70ba22d4a458c0270bf5215e39b85b28a5f215c0cf81a311cd14a6011852f0a520ec4697489b9f2616da443cb03170d21de5c484b111b1218e2ab8a2d136232e456e485186e6354a41ac4b711b120be0e0835a904b21fc4518414901f1d442ee4807804638ec06b470987521c22288c5110f1f047c3c74803813e035a3f5c5510a9611ac4bf47e3822e265a3eec05923e51f36458856511ad1f262c883cd0aa11efe2528f4082b7040c0ad47a1978212dc46e478f822e00da396c0790f411b0688183228c0306f442245c18206048a243c2e1060a04aa1d2c0a502e101b603685ef0c02121c2e0806d0bde0e9452480a315d62cf46ef84a50e5a21444f245c1890e0e940368b3f0b822bac6ef84a50bde29244338b3d10c621da30ecddd0d821dd22e0c5ef14921f7455c43158af620ba12dc4e10fc101b65a3825b062a01b419b8775090e2cfc3c787e30b8218723c7c25b165e0c5230ec7e314c917064f990671305121e243806c8a7b17ac5fa85fa890f2c641d2425b91622cfc12d806d168e2bac0cf834906561f8c3ba8b40862b096c59f806d0fc62afc5a08af11675096e52e825b074a01b459f85e31b4227ac833897a84b7358448d406d862a1a1c243831504b601b4482888714c226fc0d08163028a3f9c51f90ef1f09121e1d28b4f16710c5612d915916710b7652a861684b72bac12d8ddf168a0c5429e82dd167e27ac24388bb033e0d24178816306563afa29ecb4500da0c5459f891b101e) (ReplayFast.packedGroup 6 0x1d12164c90f10aa069c49541d980ae41f20dbc305023e121c16082c903b206da194c20f056a089a16bc20d03c5092e13c8277056a092a164c12b03ee089c11b807b0dae03045ce42499542185a102c371026b015c1dd40698a4e01a42838135065107fe2f98566836f07dc38f86d6826b019409a85f90bd61dc209ac06900ca04d40958795073104d603481f7036e045c2f985e505ee047c4cb89ab026a08340f1854b040a182c27b826309be1a1c03141b780d2141c1bf806503b901a60ff850b231a17942f98249060a3ec437488c90b6e015c37f8069073e06dc091424983fe07f4285918d0bca01942fa824921a23dbc17182e5172a015c16482d7041e147401384cb1df914768fc8065073e164c01b80bb05a90b261d3851c849317cc0ff81fd19c215f4285918d0bca0b2412482e10b7b17741b8849f12b5092616485f303fe07f4285918d00ca17d41248911041a08644bb8593822e0e7c1d88037010e1e1439442c983fe142c8c683a70a4d07fe0ff87b5059115ce0f88d548a23163c2dc42c983fe14441648bdf0f9d0b2628881ff0eea333c16445118a221ef40a9451183fe01942fe85f30bca1d242c986c117be0b845d485110bb9159e4cb880e83ff07fc194c06d00ca17f403284b91a96223217fc4a509fe1e2a0dbc5f30eae152419d83390c26166406b81b7065109267c68249048e144c17f41ff83fe149a294c5f30bca02c48bd87e515da185a293c0650a3b17d41f58bf90bf912a619f883f0fc9123656986188917335c20743eb80ca352a0ffc11d03fd0ef6252815287330ea41718134872317cc1ba85e51efe17740fd87e286eb0c142ed848d0916136a0ffc5e5040a07fc442420580ca17f42fc85eb237212dc44641ff897a0e8420684151f02065c22241f1872e1e3a0eec5f90b7a17ac28e8a9082a701942fe41358f1e0f2c2064089841a1eb2032c13502a6156c044806503ba236c1ba81ff026a02240ee81f100ca236c10241ff83ba04d4032808911b607fa0f8c06503ba04d40a980890ab6236c0f88375950a224c258856683e304d4032808903ba236c0f881ff8bea2fe20eec1530ab601940ee81ff150a3acc55441ff80ca07740ff808909520812194c5f30c2a1d5c1af8599059a1182102c5fb23ba233c53e41ff80ca0774254813502a6156c044802303fe2aa444981fd08720e8c7bf8a7711c629420ffc1dd00ca022425481f18a1646341bf8ea114f907760a9855b040a159c0448135074e3f2c0ee83911036028c28582050bc2008c0ff81f10ea2045417591d6840b02242b9813483bb0e64044c1530ac22a44032c5eb0bf6054c03283bd026a081403281530ab61584044839106522f12044c153026a0814032855b0ac204745e281dd06ea2f1c25e84f709be13fc0ce81bf011201e451c40898ac22db45da8b07083202241a6437582a61584032855b178a008c2a14329804612f448985f306ea25ac0e741dd897a07741d08709065210547c0807907d50cf619e896c840b01947a2862902a50196102806502690e662f48134840b08142944065874e019445a42ff8be61e9a102c135040a0e441cc81530bd6236c2fd84a50a0e17d417f8f9702d6143e240906a873304d446d850e86eb12f4011859b039d08161ba8135040a07f401184390226046428780230f660e642f0848f19d5143e0a9855b10ee3d121bac135040a17847a283750a1607fc09185f30b6d0dd60a9855b10ed081601183a71aaa143c08b848b0409054e0a98a970e06054c1ba811d0a4d1bae4188dd90b36351a21cc5d905c60b943b9918c86eb0dd41c88153026a17a471b86eb02a610e42fd46eb82a60dd409a83910bd212bc7a245e9874e22ea1bac153124e054c54b813502a61c0c1ba85e907221bac25e8b09033e0d24195832d15aa0b8419187a18f0e13fa375c15311b917a60a984a700460e441ba8543860a14b21bac1530f420dd2296c5f310621baa21cca890962225a1c8c1350872150c1c888db23ba14b45024543872217a42a18391872215840928439026a236c6968a90872334b41c847ad847e078a3d3c59b0a951c0e0a984af06e907fe0ff87ac8c53158444344af971a12c446e44398872477431444398f4e12bc2ad81350f7e1f2438183a7133e10e23dfc7c9026a1e9c1d3850b0a5607943df88b48f932c7c2578561132a432a3d3cafd0f7a478a254c7cd095229f2381c3a71d6a15f47c5844d06e6103c5368196895f054c50f84af163d150e0a98a1e8873150c4848aa914ee257c5588439153d17a62b08a188ae712943e44439883210e21c8c153152d005e00b869d0721150e7a282d9094a2364177452d96ce17ea294c5f50f163d12293cd2d143d0ef62b083bc895f054c3d044a7979a155c5e443bd932a2eea1bac1530f4d0ca601185d306ea1d420a9c31502a50af687a832084bb3cf413941b5858a15ec3828f3d03ee24720a9c153026a0ca412e811d0369097601184bd039e165c15e85b8836b04d419481530a52129c05185e9106a09720a9c329094e04d401181b5095a0ef42bb83a70f5e239c5ed87b11eae14b406b81530abe149c2fd84af23a1149e2538135065206d425683bd0aee157c1d38f570bf6474425b8d2d111912b639984bd05da137c49043bd894e22945dd855717790cd6186870284bb218c5dd41b5859e))))) (q (q (q (ReplayFast.packedGroup 6 0x22121cac07904421d244a08356850b2b641ac8357057608841424091872a02421d4cbb1228e2f9a1bac51d03b107c603481f106ea35521afc395081a0dcc1e4880308890b061608bf285cb14b45bf42c197422de45f586ab17dd02460488444850b06c406b83c9082507665f19147175501de18280690bca0bf437485d50bb20b8c0ec8acd00ee0b3c57d8229127a163c69540778bca0c1417e85d50bb20b8c37481d9159a01a403c84390bb63dbc03b8757067220041af83c90e9205bc8a784db0b060e54210837c80ef179418282fd0baa176417186e903b22b3403480791f460b942ed8f6f04360aec1608243079601dc08e875710023f64264878b1dfa01941e4844f07b61f9c1d4837d072a45142e282848a5b2ebc5ff86ab17f50a167498ebd1be6363c78e8dcb1e560a140be80e10d4d0ea61b9836d081901de18282fd05c60aec2f285d50bb21ba40ec8acd00d201dc03c85db20fa0ea43ab833b10020f241be85750a590f2e1e587ae83b30c141188069060a0bf437482bb03b204743a2839d0baa3e8c1e58a3083b30c1417e85d51f460c1403485af0992076420a45af860a0aec1ce82fd05c61ba4034878f07521c92296c4670c29136e39f8270896b370c1ee8dc888f7410c36643f9870a0e1c4c5439d85fa08b417182108733133c688439187320e4420183f707fa34021cdcbe1228e2e9a1ccc39107320fe41f88d168733341c1ff8f1483eb00cc1dc4069860a07d403481191ee6211403d41f5a2b207d45158069073611ec18284b5073a33341cc44b58736015c034811d0d4a0ee223dc39b00d2047401380570f121c821cdc069023a009c39083918f4e0e441f983f51a310e4668983fb1e6507d6034811d099506de213881d212101a6182806882cb22e44578479116501a62d780690e360b3407a835e819b11ec4758477118101a62d781b700d20bf467b82e3229e1e3c066839b0e8205942c140cd8b5e01a417e914f023e17640db8231059e14ac302806c80d301a40db80cd19ee0b3c0fa822e860f1e5467941f595f607bc296893c819b06dc2d780cd19ee07d40db8cf70b5e033425084db04d7160c8a740cd8b5e06dc06684a319ee0dd2066c1b700d216bc08f84bf03fa07bc135862b229e033438f426b8b5e1ba417c8390819b3dac1638b38812309ac7d94069836e16bc03482fd1ede0b8c048878f019a01a417e85af0bb6128c18384cc819b12841b587410f5901a62d78069096a13340fe81ef019a2bec0c681c101761e3c2fa86a586d61eb22fac5af00d2033457d818d038202ec1ba90c7096b17d4034c0690f7a45645fa81fd0d9e12d468c806d09da1a92302c7b50e3d01a62d787bd0c0a07bc03487c30dd21e3c1b586cd168d1f0e2d787bd0dd20dd425141f583ea0e7c3c741b7836e16ba3dfc7c704e11ef68ac84cc8f6b3dac16344b580da12d43bd47499eee0d7a23dc47508f6231225ac74909691ebe10d8c008e773a0409e8db081731cec05c80db1ae914ce29985350a6e3bc2299ce7b0a663a1a22ecf3b17022ec422e8bf28f2b39ec1f48e7e8b5f16bc3ca8f7301991e563ca85af060a05923d3cf171e2210046814307860e27ea3cac5af0f2a088c5cd90ea8f2b0c143ca85af059e07f411785b90f4e1eb6366806c8f4f151489847958b5e132c18385f58db60a722d7c5af0bea009c2658065060a3bf23bdcf170ef634623c4c3b506d61b323c0c0330042048a3bdc3f51e6510ee2f282f708751dce06080d1038102a605480c10e7d18ae117893d06ad0b1e31582c68e3f160c48184448e37047c03d44b5978612d446f44db86ea128c1cd81170e36136a00ac1cb002a2d82346d06f226242aa2d7c5af094a28ac01345afa2b22d1c18285af22b21a3437485428d1b132c34681fd20fa008402b804907aa1c7c77445af860a361c5a387731b0e131c2d78ef908f62f0a3b9cd8717a51dc611a899c8edb11142c14767852a1672394cef11d0e14dc780471f99f20f8c77645bfa0de0df2100cfc9040207622afc4ff1a46435a165cddd0b1e1faa15cc2cb01520ae2269c62f09fd12e614f861684ef022c0438276896f175452986290c2d106e3bd8af8847f030c51b41dd85ce08fc0a9c327086e1f420a3c14707d62a520a3c3eb111a0fac0a985f517f21c7c0a983eb00ca051c52684b9120e29740cf8a8d0bf23e9c75583490abe29044e2832b103614a20a3c71f02a60fac0328a4d096e241c547819f15221db425281dd0bf20d242df855f065613dc8fb834d0eea2a3426c858505022a5c26984d10836059c470814721511c7e0a983eb0bea2fe408e83eb00ca3aac4e2471d834225ba385c19f0d9519267b486488de3046c41742cb8af603041658b9d04e514360fe88470a1a15dc5d18f57158a1c2c4ad45918de215fc2c8470b97be1f0c3d742038de2044c101470983fa1c0e21c82fc8d9724540d389308d0f1bc42bf88c303e61e3a164c2c911ca229c5874461866e1182293c0ed1a4d0ebe01683ae890f0f6c29343bb81d6121a0c9c0eb077505660c9815886df0dbc690466385263492314c3191a1917f602d89b281bf037c3c445fb809a198a2f5c0d10d950f0602083c0875f007c1d740e981d21c722c9c17b0f01159e074870a883b060420e452788022d9228ec877179d121e2298a0e877705ec46543998ece) (q (ReplayFast.packedGroup 6 0x2f2a15ac2b516e5072605681b503ee0c240a380330c0207241768147061207cc03685bf118e23cc3e288f08b7f07cc03680ad036a0c24367803303ee051c30081c903e21e9c1c282b589fe12842df41c990262f643e3859d0392137c5aa80d704e203d43eb41f3828e02b40da830905ee07dc01985e50afe07cc54386871eae174402b909304220ad42e0872d06461f041958279054617d225cc06d099a2fd479d8f328853132c21442b585321a94108822b056a0b741a080d309be1dba108c211127a12e2214c6cf00da0ecc01383391e2d02b637c82f7015a091641082d4815b00cc17d82f70df22f7c0a98f3d0e02051c1848245015a0b5401a84290e3e0bb437e8b0b0756269c4948b730126171469c471f806a10a40368ab30e3e21d446388f311e2217404985591a891c7e5858b7317960e14494819f0b8a3882380c15317b21e1c19186850fde08aa37ec7ad11591be6184814700660a161428b0b0bae07c4494819f1bc117a60f889290756378209ec3851252067c0498d1d199634dc09e84a11a79123627a848c848b13c412245bd8df22c92122c2450612051c46f814706120bdc019882116160b543ca8bd2848b179444281470612047c08b82f705f600cc2f285bd17be34bc3d9849f094217743cb82450f421eb22dec1470612047c08b902905ee0bec05680330bca1d7c01188bb0bd234bc25085bd17a61c7c585870109ee183427f84dd10262d547b986fc8ebf2f4c3af870104891d7e0ad875f0c021ecc250878909fd1e863d08bd28f5b21d4463885d1b2623b23d0c3ab11291e5e27b87a12181065e0ad84370f2e065c3d385550f2a2c823d3c939163a2f844668ae28f2f1d7c3ca83c902c91e56196878f833e24a23c4c19d06591dc65e98767979615545e74197962223ca056c0511ab6065c05680af0456030400f82108ebf25d448b8af7161a2aec0a480931a65031e0638ccf05b91d5e5e582ff07790b965e582e517a517265f28ae513ae172237bc08b047a073a172c2e5072a033c2c386f6872b36441ca46fd9546175c40981c9048e13d437e4749833a1e1c87883488dd32c9458e86e916411c6e38d81568e8b2e9c5bd8be117f646247a9473f91da21741e48f9c877b2f442828db50dee15bc5b48d9b07791c961a082dc8e43063430c471f913e21d444c88ad1b4a23d238dc19509f515d62738b1682cf059c1d585748e330d0418587e0848b09144ba47018e020596891816506911c4e89187018e020cb221bc93b15ce23dc21b8b248e030eac1e446f9963a2c8457b86ab16010cb61a4906b12ca0cb44b146018e261be43cb87b7119a20a2122c91715ee09146f045d792ea259443a88fd119a26b221bc8cd17cd0f2644f832d113105963008874819b03340b2437186e242ba0d3c1a7086d0df625083c906f9129e2b084a6886f067c47d43ab834e067c49943a3828e2b5a19dc5b90e4e104c27b8d2308d635620f0c15303c20b5680482030fa1091645682d5122d080e0688245086d02a60fe83a30bca15fc101899f150e07cc1d585d70ba2092c054833a8dd32c8c4ed89748ab7156c25346a7882a1a96112890a8113144c044462b975e26745678a8b1b4a2c02302c843069118060cf88fc8bef0b544298932895f12bc5e945f5868e2c2a2dfcaa517a516be2658390853b0a7442e4575834623b22a1c2c906922c72296cbdf0f1d117622e83391e21125e89885b288432acc1ac43cb88160d6215dc11f05750f2683789d107ad0ef62fb8b72846b2b8c11a89b687370e6c56543a986ee3db43fb439d9dfa386c09d8dba80d30d6420b806912e10e6e57b8a7b132236945bf43959b6a2ffa1c3cbaf0ee22b3a03ec03d00f90cee5cf827286730ce419d8ba68707449c5e8435fa312125a1acc2310ebe08b219dc383070e2dea19cc385070e2da2182c743046a1e5a0a3c033028d0b560d0819f162d0b362aa88f685771d442b9429d91da068c456418b831607c60f88922850b051c46f426b89f620742df41f195962dd44668af68123176c3a084a280d30304108406781a202fc16a4033860a1ba40338601006643cc4a689408067019c18286e90a8618041e5806909ba13dc252803303fa07bc0f8886701220e6c1d4826b03b315540ec426b83ca04468af811117fd024603383050dd2150c30083cb00d213741de84f680ef462424a403380660c1437480670a8617947bf85d50bb20b8c3ab8acd06720e72019c6e900ce00d4019802103e2048a034c94106ae0aec1ac40678dd201a4433830500ee07bc0fb81fd079217cc81480910f1e019c3c584c9072a0a7431582bb059a0d6477e8f7700ca1c045e989a711e223cc4ed88f481230c141e485f300ee1ba403488670122047456c84c907960a14135833906760d7a1e5c2cf230222444a04091860a0f242f9807703ee07bc0fe86e900d217941ca829d0c16160c31582bb059a0d64210809086b3250406b876706b2063c30d43c9860a01dc0f781fb03fa1ba403488670bca1d5c1e480370f1e019c37f84c9072a246c0838f9308260f342a38941059a08ba1e4c3050dd201dc0f7806910ce179401983cb023a2b6426488010792103417c871884d701dc0fb81fd04d50f2e03b81fb0066048c18280690dd201dc1ca806900660c1437481fb03fa07dc0f785e505f207fc722829d0122) (ReplayFast.packedGroup 6 0xcc0a3806901421e047b1860110420a6435282051062132c207853b0a8e376411584df0c4902c62f280250066051c05088310be6045c08f8601132e07fc4d58035041a0b5c27b823b09be035c39691a080d300942f985e50a163f2c1b785dc804b219c03485e5210201a44418119016206940a38069004a2f2a058c0b10bca031a058c0b102320b8412240b18066051c0d281c90dd202c4195814582ca1812058c1c9023202c4119917b028a00cc0a3819f02c608d447e41c982320b840e481ef05a9072608c82e117be00cc0f0815305aa3cf41208701039213fc27d861113550726170917b0fa2034c41f886e836b1e2c0e441a5a05a01a20cfc8430a5e477c42c411980d217947a7814700d22b145e98119134d065e3d388f082932b5c4948b8f029215d45dc4149971e2ee4273814911d22ab209ec35f0c5504665e78ad70fa62f42063cf4f00d102b601980a081530a8c15a40a197a62c2c0da81650f1e0f22048cbd3134e1c4c585406983e6051c056806905c204ac7b781fd0122179414580a30c162f2c2c188bd014101a64338091015a031c09582e303ee04740d28147006601a405481dd096e076409e84a517a613dc26c84df09ba067c31287bf0ead01a604880ad018e046409581f700d1062e4be859c82b702ec03d40c783e6031c0fe81e5028e00cc0488bcb023a065a063c0c7028e024408e878b03d20244056818b05fa10e40ad418b806646da0adc091015a046403482fc818f1794048860b028e031c0f781fd03f6160c08e811305f21fcc0f2815b0392129427b84dd146e08842dc860d040a0ea4206415b8766009c10084cb1d6e056c0c540c7815a02442f282fd0232044c2ea82e3042209b411380c7045220dc8978616818f02b404882fd0baa179408c82e30422182c2c18417018e10e2113c60b044e05c20d2c1a50255089e0239105044d08d60b1906b1275024604880ad1ede07bc170812b05a9080619c850883e702b436e419787060e6c1c4862a831708d45fd413d8ffa21043f4883b0d562132088c3b300da20e4262845c812304f40488867028e1e2c0f4878b015a051c01981fd040207cc58585d723fe17a41bf849911a1024609e80ad0dba047c8148033038602b40a380911796062c0fb812b05c60ae446f8bd303e22c2c3b383ab073a0e5408884a50a3213cc5f7856f17e1062e58585d70bd2237a048c033028e18040568709099a024446f812b161617a42eb413d815a1b740a3813d015a00cc410828503ee0b9483e413d84d600cc256806d028e02b416088df0f4e07c41c2813d03ca056a09ec033028e065c51980ad0582175c3008b0b1546047c13584ad00da237c16f85db0baa176437f813d0dea3dcc213837d09fd04f60f887a7205212b409e8bd9084e10840c54197815a0b040a38033032e07dc09585db05c6047c300857300d1065e13580ad028e00cc1608aa3032d09ae056803303fa09ac176857723fe21e44c285bb0796157a176c26b03e700cc0a389fd03fa02b45e9860103e61c0c013426b93fa02b40a38033022e047c3008d2f0e1243442ed85d50e82024437f848d04d5096e05f80c304b501a6171806885cb01241ac42df815a0bf2160c4bf1ebd0ad639f83ab069906d61a4832d1a5102b61848147015a0bec08e81b5056a0b043c581e88583164405142b5836a02b408e82f705f60c240a385e5056a16446d081d9094a1bdc193816905fd0ad615a85e5015a06d45ef811d0612051c1608bcb01421294013833b0b2e073a160c147061202b408e82b5036a0bdc01985bd0582072215ac0ad036a047428682f70612051c01982b502d60b063a482fe856b2f4c0f9c07717322ebc5b491bd175506d60a38309036a02b417d859117960c24056811d028e0bec0da8591062a07645fc851d0bda2f4c2aa85030eae0b942e4816f0466161c36b82a30b5507665e98bcb03b20ef20f4cbcb16e622845c741dd8f16237c5e985bd0582238c5b941b5861202b408e81b50f16051c0e441b5815a047417d8309028e06d40e484a5004e27d417f81b30c5e06e427b84dd146e08943938f511296008c3c241c980ee2e3a0dac147061202b408e8033036a077417f81c883bb295c5908abb08360b7c59141c980ee2a2c1c38f3f159d06d60ce8033028e0c24585832d17a506962bd87050f622e720cfcbd30a3a15543a2415b8a42449c2818bfe815b0bdc05681b503ee0c240a38033033e237c0e481a502b507260a380330bca15fc54386871eae174402b90930152069658583ab08c624a20add029086e056c5e5876709720f6c1ca81110a3207243528a6f034a231c479856f11e9069602281c303e22c2c0d2892907020eac0b18da71c1a33b407f81cd0bf907261198f3d0e5a1f040e48899115a3cfc44f41c983862c2c49483ab0f520d346d38d3f115638120cfc2f7015a06d40fb8309028e00cc2f281f3033e20843c08429026a3d8c28a85dd03922f7c0a981e90e020774131860a83bb08ac02485c10646184427d41c9886e2f2c1ba855505ca0ef411984a50d4d067e0f982f7015a06d40fb8309028e00cc2f2811f022e182c0e48bdf03ba054c0f4852d0ea20aec131870104561b3c036871b00f60c8c06184fb09fe184c21383d706fa14040cf88c7149623c20cfc6cf056a0bb457b892316fa067c2d642ed870a))) (q (q (ReplayFast.packedGroup 6 0xa147ef845e849337fc03f8e7f050a02fc2c98631049109be03f80611cfe115414280d90506149c35886c919c6061413742d78b4e3a12037c0f301de08ba001ce83000601bc160cf811cf90ab631a895082b305846ed40a980d60a1405f824480df39fc22a8285017e01bc35a86b30c6a1ab431f80a91cea03cc07c80f704923532054c2851cfe0a0413e8e771ce202a46a681591cf225442258cf282b30c4c34984cf02be05646ed40a9850a03bc0788cf313c23f644b0406f850a39fc06c847d0862353407982ad1ce9000e73f8e8308aa0a140548d4d01de03cc0788e75055a33cc02d8dff1cfe115414280d90d62000c6718961220e376a001c05b0d6a1ac431a8593000601ba15dc285055a39fa054ce7f1d06115414280d900fe02a46d8805d030a1b24358847d057310b421884231cf902a673f8e8308aa0a1406c80c3018202ec0548dff01ea1cd46798e75007601c431d86bb055b1c3c742429999e600ec73f8455050a2caa054c07f1cfe3a0c22a828501820a642c9805b000233cc07b8e75055a39f405482b5849a09541288e35219239c2156c05b19e601e47b54299850a39fc06c80c30c621ac423e8435086239e473e90b91ed63a042038cf300761d52142ce7f01860f6c1428e8107e20f9473c90591cf50a2e02e8db0850b39fc06182851d0a0fcc85c8e78850b39fc73d83e71d0909be6ed91071b6109b62018e8484d7057c0b087d11bb5097e372873d049a094471a825b8df639c2125cff512c109266798245944e09067eb8960847b17bc85590830c2d06860d0885a8477288c185423588f60e42113c4a110fd081613f825500fe01842298fb708ee0f020ffc1ff040a12d46e6420587c20f9c6df41ff9b9237141f98dbc83fb009451041fb8b16107a0fbc5a108fd07d609e8ab683e707cc6968a5c83e700944f5415b8036056a0d0c6cb03421c2c58a41f18146091a0f7c857081d07a6012830c83cb028c3f941e383a60094103413382660f420f0c4351eba1daa0eec3dd10d507660768fb720020934216804683af0c6c88841c9807e01bc4c980e31c0506d638681d6834b06340c78b56833f0ddc39b401d803a07d20cbc20302ae40220c5c2931f35061e182884882d7062c855416786e613b422141658fb211220b1c055040d0536045892e80e73fec03941499fe225420a3c46b08da186a0a2c1010fe104f60328eab004a47742fc412b92e61534251411f980617fa08ec02514fd04661378d66822f00948234113851a061a088c0eb0e5d031e027825e816305d40a640ad872e17ea054c0e11a69028614083450559024e049899c81230b1c207806c81131c340ed407781f6252a034c5f31bb2185c2a4819b0a7900ce8a18298804b219c2f28069004a17cc1708bdf006620142ee8113023a051c1b8848f06ee391403b812b0a0e26a404484c901221224088409199ae1042044c5f313aa073c24584ca80ef01a405185e500d20b8401285f31c8a00d45ef87cf0c1602240fe8076811301a417080250bca182c5ef87cf1f9601de80489490b0500ce0a38033036a01a417081530066208401285e50be61e047b185dd05aa08f409581f70a1640a45ef8531028e1f3c41888830952081431287d101ae036403b872d00f214fc20740778856132c013806d104608045e98f071cba37046f78f0d1da611640be80810dde2f2c7448563043a1dea019c0250be601a41708bdf0bca045c08f81ff041a00cc2c7892c8067051c2f2802500d22f7c170811f022e07fc01a81ef0112054c5d4849d093e3f2c03b8033041a08cc2f9892d0b0a024419581450a86033c5914091804a01a4170811f17be179408b81ff03de022429440778f9e20c4305842b0b06134c2224069804a33640a38077036a01dc01280330c3a0474019814701422c2c034812b05c607dc0a3807701221604125808f02ce24a2048c14700ee02a4034812b0bb607dc01285f300ee00cc2f28091041e136c12d87c0812307dc1144077828e00cc5858077028e220c5e883a3153236944d34077804a051c03b8507012204745e58b8f09260d7a048c02500ee02440a38069025600cc2ed81f7106217cc2f2907d0c02013c024832909b60a8c31284df0fca0cac2fa4091828e01a403b812b00660094058850705c6065c21b8601057601b42b18091070a36d45e8409183e2231a03bc033004a02c40a385e500ee182c2c181fd1f9604741bf813c80ef051c019802501620282034c033028e01dc034811d015901de0198147012201a456285e50c1604742c0862b00ee12944fa816b0a1e2f4a048c14700d2024408e8033015b1e2c5c791b7004a17cc402843a81230bdc0198147004a01a42f28091023a044c0568819100902b62f985dd091e00bc1bb80ad1bb247dc40f8552815b20c42cd847113e2255a048c2f700d200cc01280b10bca182c2c1811d03fa3f2c28585f30b6e0dc2034c2f7004a00cc36080ad028e00cc03481f7012101a60568147006601a45e580250be61794050860104b62f440a48505023e045c0ff8997041a078c119823b0e3215c42c28248815b051c0128033016202b40fb80a0816337743ba84df13ed02b60a380b1110602b2058c033028e009403480a10bca17cc058882105321a943c082051062031c20a84250402009c2e28f0c818f179401285f30162) (ReplayFast.packedGroup 6 0x19ac036806f0252014c6ff8003017e05844a78dda8153014c0948dff000602fc0778d4d015205846ed8155009218f2054c04b1cf239fc0778d4d086a03dc73a82850d26191c35d817f1d0e184c07b8e7500a604a46ff8e7706ba0d1448640538252014c05480e981de05c2054c15f009639e400181291bfe02ec14280d919e605240e486370cd601b613781aa80a7057c0258e791cfe014c67981490cf601ba029c15f009639e400181291bfe02ec2ec85d5050a39fc06c80bf18e203dc0778e751a9a010c21a86930496190c32286470cd61a3c35d817f1d0e184c73b8345050206b41588473021a0a2c7ba404b809601b4740404b80a633cc0778d4d025237fc05f826b0152014c67980ef1a9a000c0948dff017639fc508866d0d7603a4025836b06da39ec73e8431077503a673f80a9025237fc00180bb1422199c31f84eb00a633cc0778d4d01ee39d406c8809012e0754218836d1cf902ee0bc81771cee04c46d8404b81de353400185d50bb602ec63880411c6a041402540a9825237fc00185d90baa02fc638813b021a36c2029c1291bfe39fc05f806b0292042c6d8817700a63a0427580f10c6e19ac3cd826b0f4a3532029c1291bfe042c6d8817700d6052402d80031cfe03643ef8e7b08a607ec0798e75015218d40418e7103be03a404280811cfa376c087805281d3000c03581291bfe1f7c73d81fb01e639d402d810b1b6205dc73f845301b205240548635010639c407486291ced03a603581291bfe1f7c73d81fb01e639d473f84530292016c074863101e1042e001810b0331052609480030bb2175405f8c71021a2582094c0030bb2175405f8c7101ea33cc0a48e790252043439d84f50942079636e84c88253052473c80bb018603045aa8e75017e27e46a680f519e639fc14c812883ab000c06080bb049a09541288e351ce2075402c8b5b048504a61428a270c6618fc01d80030baa176c06c80c1017631c4372873d012e09341288e3502be39c40ea8059022e090c5ad839f05c204a20a4c0bb018603045aa8e75017e27e46a680f519e6000c2ea85db050a39fc06c8c71086a0524372824d04aa38d4082805516a6045c1b085172295052605f80c1018627e46a680f519e602ec5aa8e75000617642ea8c71021a1cec27a8149049a09541288e351ce207947c141499cfe10d40a4424b800617642ea85db018231c41268251063e39c2078ccf301530a147e2406d800600940828226800701bc12280bb0186000c06080f11bfe2d5473a80a919e60a1403682b50dc909262288e7c848b000c73f842d048901b60548cf300da1cec05f8fd682b331c430540f1815233cc01d806d1d02000c1428e7f0eb618cc31f80f11cf20a6412440f1815233cc0368e8100760a143ad86330c7e39fc05f826b0d2502a605f80ef01ea35346ff826b01de353473f80a91cf210d40368e8101ea37fc27580f71cea0a1406c86930c8e1aec16b8484815302a42258e7a815303bc6a6806d1d02000c73f80a91cf20a6473f845301ea37fc0368e81050a0eec35a86b31fbe18fc82980ef1a9a03d41248dfe815303d46ff80ef1a9a39fc21a83bb0d6a3f7c1ef406d9cfe03640548e7b01e235340ac80f701ea39d46ff806d1cf210d40218e850b4e0774359863f049101b60ac80f11a9a39fc026840b00da10b42188e7d06da12841da406d82b203dc73a80f11a9a39fc0548e7b08a60a1406c806d1c6a1cf432386bb05ae11fa036c159081603dc73a82851cfe01b42928e850b4e16ec5a2415981e2353473f80a91cf6114c00180c3018202ec67981fb1bfe2d5473a8159085a000c0788d4d1cfe09162188e7d086a283473c41fb9a9a33cc73f8453050a03640ce81fb04961ad41228e7904de11f414cc42d0862283473e426f89c63de2124c0d9017e09ac04b4245944e18c40f0c69f0e8d03c6001828501de03c46798dff04963f1473f8003015203c46ff80f31cea18c431c86c70d1e078474283331cee184c74385330b1907860798e7505ae39fa054c0a900df01bc6a640a998e2030c0018e850fbe39e41428e7f01b210d40f08e7501f203dc67980a903ee3a1c122860d0fed07de22b81f6848b39e473f8435011e3a140018c710a760de422286dd00ca2dca054c6b50c6a02a20f0c0031cfe023c63880c31d0a0a1415185a703c2102407d84f51ec107868378823168a15042dc4159850a39fc06c8e8512a2169c88b4003800639fc74184e91bfe03d407c822e82930a140a480b680073a0c0018e7b00de35340ac8dff01ea078414c8e7c83c303d4679803b1cfe115414283111cfe030c21684350489056603f80611cfe115414280d902f60564088864d03f633cc07b82d71ce905660f08e7f08aa0a141248cf301ee39d4140827d1cee39c415d86b50d663f7c31f815913a639f20acce7f01b20304137873d1c6a074c8648a53049a0c740ac809a84df10b421a8cef06da39e2124ce7f08aa0a1406c80c303f61ad423e842d086210d473e8245802239e20fdc06b033a0a1405f824483c3018473f8455050a0364743826f1cea03e46ff81e11cfa0d9c218847d0ec21ad435982df0d5a07ea0f0ce8704de39d407b8cf301f237fc03082851cfe02fc12481e10cb21ad4122c6350489078673f8455050a0364061858903c239e416f86b508fa0b8e216801085bf)) (q (ReplayFast.packedGroup 6 0x3a14046837303ee146c7438e350ea615045a9407f816a10b403f40b59cfe128473c80ad0922000c000897119e600fc4c986330ce220541c68e7b06ca02c67b58e7c815b00041ee83f51cf6197c67940ab894239e473f8003000222fc46a843508f2353446e804f163202aa03fc4a11cf239fc2488003000201fc73d865f1ed633cc73e83f5007e264c2178365015901fe2508e791cfe0f7403f40ad9f9e18ca03fc003000222bc26680cd086a35340278bad0155019e0328bce80bb223c46f4003800639fa025c4691cf900160328568800700140018dff0f8e18bc2c08158800b001473c80b1015a034c05a8cf30e7642e46a680031bfe02b40c48ddb031e3a0c73d80b5060e02c46d880b91cfa001473c8cf30e76128407f818d1cee012c06280a101a60174070807f18e23a1405b80bb02be06c43ff883700ce360473840bb8f0210aa05ac0031bfe02b40c78e830312376c069804b000a39e46a68001009a088403d80251c6a0f6c2038e7b016a04941d080111cfa02e621881a8816b0104069815f16861e6473e40ad816236c402580051cf235340018dff000202b4740873b19e63dcc74283db080e02e473b829306a606fc05a8a06817339ec01180a100ba038403f818301723a0c4a28e870a661d747ef8d40817339ec070807f09ca02dc3bb8e7d08622d7205bce870a66168408940ad800a39e402580b11b6201746a680e1000637fc0008c7100ae02b473b80b7037e281c1c7815f09ea376c3058e8301fe115420e87ff1cfa39c41b6828f04c6342c12340b798e200040018dff000a39e402580ad094202dc879806e816f012c0018dff016236c46388001000a39e404d8cf3015a39dc0c1805d1a9a03840e0815f02d2182c6ed80ff016e3a0c22a87ff1ce20a3c13181f0816f038403f80010fbe39ec22987ff1ce20a3c03187911d0e39f41468675224102b61a9912f004a0e3c113860b006204140568326816b073c0118e84815b098c8e3404b9cea001473c8d4d000231c4012804b045e013474287690452169c2038e7b00c2114c0588db1015a0484092803102060e9c6ed816302fa037c1338e70815b000c6ff80051cf2071c74084071cf6114c0308e850b4e008c0128d4d02be05a46ed817d01be39c40e980ad0e7202d463b842d0da602a205ac523150e02d405b8607095d02de7a38f5f17a502c600181371bfd02a607086d9012d012e00083db0ed1001600283f31d0900166a6843500860014054804b0162023473e8365071a0094248831681630a8c679805b086a010c07080031bfe02843bf83110c6618ec31a84e30c7e1aec34980b708fe057c126859f201e198c0b98e77050e270412b404b800a33cc6a6869d009502a60028cf31cea353415684350c821ad405b873d02fe09341288e3504b63a1a002c049000201ec6a68435008603847428005044238d428d80a91d0e16840fb86b51fbe1a6c362864f072615ac73d84b108123a02054c0031bfe3a14011800100f600140508d4d044238d428d802500d610d40218c71128a3a0c054869b22d60e4c1b184911cf610243a98824815310d407086b508fa13940a140a188ae115474389451d05001674280251a9a10d41bf80e1000637fc0008e750452169c0028ddb0312028423f86b30c7e1a4c0af81c1146a282a050c45308a20b0473d40058b4e008c21a80e1000637fc00080a10dc205fc242847f1cfa3a1c271844f08aa0a847418e770f221dcc14d815f000a39c2050c4350086038435a86b30d3618fc349809902be09341288e71024a078c24885170725000e000800319e640a46d8813b1d02197c04d80491cf639e473f836307ba114c01280eb1d0a02a46ed80ff017235340b0843500a61a4c05080b101b213a4323834b1cea1aec37040b9a05236c40018cf30092000409d8e81013639e473f865f1cf60d8c1ee802501d602a46ed80ff0102114c0bb805d002e036405c80bb200d03668148db1000633cc000813b1d02026c73c8e7f0cbe39ec1b18e85044238d48b581e10d2d005e7428001085a02ac12680bb044244f400b8e351ce20e241c581cd0c3d02ee7428e750452169c0ec826502b9005e110913d1c6a39c4022851b039a005a05cc0811d0a39d411485a703b211fc140827d0d6639dc738865d03a6099482482aa8153040c090812702be05b42488d4d014310d4425409b8816013420b82210ed101be012812480db0094093404b8c762542001c06b033a40a44b04001817e01b40008d4d01de09040008d4d01de33cc02d80f31cea012c741806d1bfe05ec73f84e908aa000c14280d9017e020c738806f049a3f1405086310c6e18ec73b866b0d76075c0d786591bb60a9c671408380b605ec22a80830c6a3f12037c0011a9a03bc679805b01e639d40258e8300da37fc0bd8e7f09d2115400185d90baa176c06c80c118e2077c121831f0632376c73b8081068a28ba000c04b1d0601b46ff8e7f09d2115414280d900fe091423e86b30d621adc31f866b00de064c04b8001008200ec2c98e3519e6088473a82a5013501be0368dff017e09aa036c04b1d061e1c6ed8181000602fc06080c313f2353403f80f519e600ec07c8e751cfe012c7418455050a02e4140827d1cee18a47384053886a263c349404b80060a1406c81291bfe02ec0258e79015233cc0a481c90c6e) (ReplayFast.packedGroup 6 0x17ac05c412b815a06ec57a85d50fa23e12056c43d03122bd47d581c10282357c19b8775027a00942e9845b030602b409541419eee0cdc0a0874a83133eac09e88df033a12ac03780a3056e2f0c5b984f317a5060e266808d0991060629c800082fb0654408417b804a286c178802514360b645494179843a02aa006c00d0d5d0446006811082e70034364416189ba08ea0acc6db043205620aec7bb1bb905662f782ca82ab1bd46b2867d019a35620a4caf50f3d020604085b88283175466881410be60cdc2ce861b107e0cba0a1c14304a60954641414398c20944631413186b64102097c7f1024904a63fd82fb0c05048e1fd81f28227044c76685a71df5044e2d085a31d8d039607281f2821b11040b88103044d003609e8817004a0034828410b881e07ca083c13d179d04164918af703462de2074c269064901ee7b980e900f503fe0f481c31c3603c609e80f081fb00dc8db812081e317dc14e40b9831e02e2077c13d134d039636684ed072103863c983d081bf1a145fb40dd8062045408282d481b303643b840db8aaa2f2a06cc4a70ab62f12066c4df0e42255a062c295031503060d28464817702ec4278861034621b205dc1a70e3a23e205bc13d0e8502c613e81cd1fdd02ae28580aa815b01e411f40ab8be22444295405180a2356c11540a1984a32dc1f18cb080a70384029409b804a0cd2046c02509822a646968a20810b0fbc0f9408189ba137c15f407f86aa07a2039c90105ea1bc2030c2370ff1013e027810302da048202ec0350042081a02bc0e5047200f4341404b9f72254200cc00113c61ca200bc0c1052a24d2008c3f503e5002e20081f280070214228842f1eb1000603f8011000236c409b84fe8003000c0088001020e128c00b4003800239e40088e8100060fdc74240038032376c0088e81001601fc27180032076196c35f84bb092201ba00cc7870032004427e807e80330004008800b003245cc009c4a3024a048c02a8f6e800339fc0008017092239ec0088e8107ca114c03f84e3000607cc25d8607074e1af4742869f00ba0f1a000c0570002031473f804b1a9a004c15c800300223a041ff8a270c761aec31b866b0c6618fc06d800b00fe138c23e845508ae11447418e871cfa0964046825f1bb639d406e80a11bfd012e0088e81000639fc0308cf301ce0ffc039804a80c3015c00080f08027015c005807f09c6000c00080fd0202040c6d88ddb02fa004c6a687c11cfe0184097865b0d76012c03d8cf28097002c73f80010f820044740807f09c6039c1ff804a80c3000c1ed840719e6039c0664013820236c40818ddb0006004c1ed840719e641745134013820236c40818ddb02fa03f40088e8100fe138c001812f0caa195c334863701ba37fc7b98cf304da289a008c081013601840088e7900ae12841b5901b12b615f45ac40119cfe0184040800100fe002c0088cf300261144058409b80fe000400587c1156a020404d84bd0942188a04dc00100161f0455a888302490206000807f0016004467984e31cf6018473f830708a6039c0098e7909420204216847d01761ad2040c0131cf2039c005807f09c6000c00090b712b635341b68a271cfa18ec218874c80c301fc25e8017801601ba009c00b00fe138c00180b713263fec36a401192e212f4037400b80fe138c001800102be002c6a6804f02de05b46ff8ddb010205d40088e791cfe03ac0d586690c6a264c67980131d02197c05680df1cf636c4030836308a603fc00b401380fe002c6a6816f117900460058d4d02de37fc0b68ddb02ea057c03f84e3000639fc07581ab0cd218d4008801319e60c1c7e240139cfe004473d8453001635340b78dff00fe138c001815f01d6000404d8e8109fa0f9400980aa8023002c6a6804f00020044062c0f119e500460058d4d02de37fc0b68ddb02ea01fc271800302be39fc07581ab0cd218d40088fc4809710b421f824908f9004673f84011d09002e00580d91cf2057c03f8cf309c639fc742803b01b6000c20080c5144e10b4218863b1cfa1aec0088b13089e3a1c2d084828017036473c815f00fe000c000809b1d0203bc73f810b1bfe05a47b98ddb07b6101c7428e7b0046114c09b8db102fa03fc0058f710d5209ec5a18533009627c2085c07f01b239e4000809b0901004e0bb883d00261992078c40700f5036606c80ef81c239fa06fc971097a01b206cc0d9205236c206cc15f01b2190c3498e7e81b3057c03f84e30006195c335903b107a376c0b48dfe818b289c06d9086817311bc06b407f81723a0403f80c480271a7c32983c3002604ba066c42d087e39f4228906c80db0404024806c818b3d7c3c540bb99e6000c81940b980fe079200bc0eb000620f4029866d1a9a1aec00b847c816f000421684350f82353203fce8500fe000c7af80b580ca237a055cff51b6101fe73f84910006000463884a1093a39e403f84c1015610b405a8cf30cbe39ec74280b901761dac29980b7018a20dc11440c58002124473f849d094239e403f80ab085a02d4679865f1d0a39ec05d876b0006130405c80b70af220aa05dc3630d423f7c33886b522d638d41108e7501da169c0ee40b7816e23bc47840b98afa0eb44cf8d9c816f155c16640b5815a000c63880e7007e264c319863b0ce21aec40a838d072639ec1b083651cfa)))) (q (q (q (ReplayFast.packedGroup 6 0x13400485a30b4e330c2a28cb307de07cc2078003171601f401e909b216218cc65d863f08d21b8c61c82e30e790026026853100d60f6c0438283011608540028003171614c436186950d3e18ec038909b001201f463786d10a8a319a045c087050614c4026806b07b632840458ca70d861a542a2869f0c76327438880090da1021e298804d00d608342f2800317161784043823101161b1434582af049a058a045c3db0a620012043c3db00062e2c2ef80050d8a1a2c07b82b280fb31a410a8ca080d717842f181f3016a0fbc2008cb3195a406c2a283b30c4e0164661842d187201ac634404d8bc2178c60f85a7009a07cc05a83e71832306c1d98627203615142168c0500b2309c606806b8506272a026cc1f0b4e14c4035813d18420f6c60f85a7000617842ef86090bca15a45fe86c30d3e305410a8c0d009a1cac202827918361b8c1e28c1c80d7177c2f184ae80a7083c06b404d981a146c60c404b8006050c6188c2b049e30ba023c0030455009e36f86f2802f14dc5e740038006177c2f18027008e07cc0358017009611b482c808f1831011e0258003002e46740108290802f014c0358027000617842e685cb0bbe153c36782c5009a306c6598221008e005a026c00300d6009c0f983e7009a307a029c02700a501ae013807c8097009c02580538436086460a404b80d6000c2f085df0c12021c112804b092e1b3c652404b80d6012c00181f30bc2177c02986cf0dbe0b145e785651369014e0298087810e009c0328c24810f01ac01380030bbe18245e7808702ce0502035c5cd0b96152c0359190810f009c00185e10bbe178c043406b8c12000c01385e10bbe178c10d8213184e3094606806500d62d64043c3b304023062035c065004e000c7b58c1d0bc2177c31382611832304428d856d17f5009e03580030c123dac013808b16b1009e2f085e300060ecc013406b800607cc2ef85e3010e32dc1f6806a810f178c00181f30bbe100c1f784cb1969012e00181f30bc217342e585e30bca0934025805d0442466c10991a107aa021a047c3f709963082013c00303e6177c2f18027099632bc1fd8cc4810f02840438ce51835021e1f083ef1831012e047804b009b0894650404b811e012c026800303e6021c60f80db99660fbc660408f80960134126800303e6011c28f8087800607cc2ef85e30c4e16ba023c0030c12011c0438f6b0117189c2214087844a3274112800303e60f9c652404d800607cc2f085e30c1230e40438c3507662d642248c3706da0fa41dc804d1809021e00181f307e630ea025c08f000607cc2f085e30c12012c043801716b20ecc04580b50306306205ac3fb07e6307a045c5e10bc6000c304808f0096021c00b8b59076607cc2ef822519360fdc1f984cb197d005e0f985e10bc6182465983f3080232ac00b8c1a810f012c047800303e617842ef85e30c12330465b8b59076632c41f8806b89963312025c00303e60efc025806b07de2e42025c04b00fb3094029c2251949012e047800303e617842f1860907c20f9c6568c1f002f0ecc00e83af009a0592001c0170006008c65240178006022c30485cf10ca008c04383db0bbe0864112821f18fe30946438c3b04ee061c1f5804a8007178c2f2812500fa005c112807f07b6177c2f186090bca057c0718c0b0006441c603813b1842040c0b684c9044e301422684e31832103c60f80530846114460e4003802e089410c80e3181e017c03e8c0b043e303403f80b507b617842e685cb0bbe178c2f28c0902e21ce406d817501e6301c09d8c210992138c07c8c1f09f61364097854f0a96101448f8c19182e146c181828915062a74001834a825f41c460d853702f503e60758c1e81c701f400b821f04320f6c0718c5118a6036c61f80f901ce316a07cc1cb0bbe426c3188fcd041231641a781e881c701f400b807f027e04e4071815f043e0f6c2ef85e30bca036c6258c410992426c27186330c6e18fc33580f9020605b41138c29188e1a4c62440f981c6057c2ef8c3d02ea06b407bc34303d1036e2f185e5220e051205ac5e30bca31740cc8c4d220e02d203fc5df01b5005e03e85df002e01fc06d85e30bca062c0c880b5820204ba03fcca50b9a172c10d800100fe327429b854f02f501fe2ef85e308120bfc65140178bbe329403e8017016a01fc07b821b000203e45e781a7031903e60328ca4816b177c05a401780fa177c00b807f01b704f446f4017802e17342e5821b13321c8a03fcfd7031501f62e685cb01f201fc65281a3031a036c29883cd193a153c8c88213043611a46328c15194201f464f40db81f201fc2ef81a3194a01940c6844f07b62f3c0d380010426086c6328c1503520b3c0e28ca109c61c5c0738ffb01b506a62f085df01b1069e29b8535193a11b4653418d831a035a0d1c5cb01a6037a03fc5df00fd036e2ef8bcf0bc2036c241418b831631120ccc139044a30920c9c5e30bca049200bc5cd0b96035400b418d8b960a4c14a86168317305409c8c568313330461281f31722410c1fa8cb0830710046564141981e306c29c8c26825717bc09e8025144217bc09e8a990bde04f43dc85f302822f3a05cc12b01724312095c12b1a5a17bc54c414185b220345e8412b8bde07f205cc5ef0f1502260448210815b0cdc8e780ad037606f40958a9b0c2e) (ReplayFast.packedGroup 6 0xf413c81250ff201e43c589f50366012c03184f6807b129401d85df0bc61794063800d09f21e2a01dc03b000a178c2f28061032500ee7b98004807300140e38005000617842e685cb0bbe182420485bb09160362006c0070006184c09840078bbe178c00384c91946177c2f1878a800f00142f085e31942001c0f98ca507e60f9c64d8b1b1939001e65280031912328400384e3000a17842ef85a7001a10242058c9d19361de4000821718ca146c0328bfc801b000c6448ca10b4e008c00380050bbe182427f8d2309ee03d4031891f06ae326415e80651a51002629b8066800b0014003c00317250016004805f000e000c0218b8b00ae013400285e30bca011c0068c7918b6447c0808c49025a0c0409c82f110f900362f085e30bca169c2d28c5d18fe3324092911f02520c5c440810104ca02746268c870f4604e40418ca9123e331a004c009001a17842ef80d919810026006805f0086015c298800900062e2c2f085e30bca0494094815f02de093403f8c38801b013400385a50b4e017c00180431716015c002822b0bc6179463f8cc9001a18c44a8807d1875003613f805b0072331c22a800d19c605cc6548c4f030a04246264039831e184c23780030bc2177c2f186090bca0494094816f062e09d414d815103d1001e0018005045e001c2ef85e5143e000c0218b8b00ae0134002803904fe41041a182b303ea1a2c31a909b21f900e60018b8b18f24104629800306860d6c01c80710c7218ec34786bb0f561964640861318f900e62f085e30bca00e401f803b007a31d46168c5f024e04940278129074a1d92003c00300862e2c02b804d000a017c035834306a2001c639828105661a2c31a8951010d001e13f82b30d1618d433c895100e2001c2f185e5024a04dc0b78c29041230ca043c5e30bca01f4616407f807644544a8406b8bbe07a402fc003000a08ba021c07f00d630640268005181e09fc02f8c1f00ae178c2f28739024a010c611808b184e115c043842d085e2ccc60e408b80fe178c2ef808b095e3082045c057183e0014607805f009a09fc0358c1900fe178c2f281250086308c0af8c15000617842ef822b099204a427184f5049a302c2b38613182d021e60a807f009a0014607827f183e03b402b847f0d721a3c15983432081010e0af84550222302c0b78c05086a010c054407f809a01fc60f406b983e0134035807f8b4e3092035c04d008e01640358c0500fe0014607827f183e03b402b85e10bc60abc34886bb010e07b4045842d08621d944f68c1c8117000c304806b00ae307c02680ed008e301402c807f000a303c13f82af0d1218fc34886bb010e09d44ef809902fe11447bd8c27183a14c48bc40878bbe17942f085e31406266c4de842d1d66121203fc5e1049a09440f18c1080d730940358c1f0dc630742288047009a0014607827f01da015c2f085e30b4e277c157842d0d161bb47ef836b183614dc1e2406b808e17842f2824d0c06178c2f2911e80af0014001822b07b617842f1805700d6306460f919b06d6306c1f38c2480d7015c60f83f31849015e02b806b195a02d4660407d82de0492035c05707b6036c2f085e3000a000c3ee901a80af121c023c005008d01360018c9118262e2c03f804d0c6618fc00185e10bc6179439c812502be015c618803b0d26025c645842d0269015e2f185e5024a000c3f6816f0202315409c8c42809b000c2f085e30bca1dfc645804d213625446318c31191204a439c8125014a04d2026c0030efe322c2f085e30c120f6c1f483b3191a189c5ac4009800a000c60f8c79192231a45c5873116c5001600280030012324403e804d049e3cf4642404d800600140048cc100ae0854304825d010d0026002804d00123cf40d48003192a31b41278c8680130134001800917160014304806b06863cf41398087192a31b4643803d04fa2e0c345863500e21dfc1ed8b9109da32c2035c0051e7a01340018009171600143048273010e32546368c8700d60f6c5c8818921fe33243408cbc80d7000c0028609009a09cc043800918da2e2c84d86310cfe01aa043c5e10bbe01944dc406b8006172c64a8c6d190e022c0588cc9061e0a7c49b872480af01340018230809b074400285cb042100260048215182900260028c2500ca177c2f080031826307c2d38bfd0bca1824606825d0e5500160028c250006015c00480050a62182466080871992151465b8b9100d6329410a804c810f17342e58585011e152202bc009000a021c02b854519823324047c08f18da0854652408f8b4a0a0c2f085e301160f6c1fa8cb10766189c21689cb1875022e01e85df0bca169450f82830bc228240f3813d17f9015e00180871716083400480050a6217842f28cc1196e46445c8806b08a616144ff8cd518da00f44e186310c661a7c31683c5197a1b8c7c68c870f0a015c7df81ea810f0014612406b9722042a026c27918da1b8c01e89c3197a40548014009800a000c64a4005800a000c00482151911001602680030012304c64884010a62318c38b86390d320012026c0030012304c648840103e6039c29885df0bc618242d08c970a8a3234207841308a61294026821519aa318c38b803d0c6218cc858869f0c7e18b464786d10dc60da461882791f1a012c0f58099012a158424a8092809b000c64480098a62)) (q (ReplayFast.packedGroup 6 0x56401380950116457a023c047001e0184003800f004e1064040808f0256026430a84d909a102660078007004e10642788ba501290206003800f09e20254040858510e2009a040c00f09e2025400380250b6615ec01380810e6613647a985c700da0bcc0774081801e0204278809503e602642f987c5020d026600784f1012a07cc1c2842d036e001c0138419013202743378ee4813b003c278809503e60e1430b842d036e1bd400380270832026477b8ee51566416477584b3127a06040834099801e07a2040c5b30af6020437a861708c20b4c2dc40818b6615ec27885d51aa202640f980810e65026600785f3020e1f1404a409788ea07ca02cc34700b1024e049834900b1025609e8bca812704f4082408d827a0232047c13d0f71022e09e8a42811304f43b14087827a1df2041c13d0f6d01c609e8a9880df04f45e1406d827a2882030c13d16e5016609e8af680a704f4522404d85d600ea025c913007500f602580bb00b100a603188a2803b032c7e8400f809a003c0298ddf098607cc25f8025003a0b1a007c04d09ba137c6ef84c302b6003c0628722801f003c6ef84c30079007639c9068801f377c26186dd044608dc029802903e612fc00e804b00c201b41fc800f1dba39ac6ca806f147a08740e58e9880df00a421991e71e59003e0148ddf003a130c0f98053131a0f848f3800e80db01846ef84c303e6014c11b86dd0446012c00e80251e2a01b40378943134a268c2ae8fcb1a5a257a037c4f1134501b62b18559134a16e42c7817a80c3377c25f801d098607cc02982370dba088c025804d09ea0164014806100da01bc4c683e71afe10c48f38f0280df1b74111823703e6361472f8f0901d61b7410e85a91d1607fc0bb820480c30fcc1fc83dd1b16399476d8435147a072c10e8e908097018402583f307ba362c73282551db5012e036804b07ce361412a8e5e80c3018403783e11da2396c12a8d8280df3b7473582551b2901866c48ed704aa398202cc0591c4e38b41f08e2280b3016471283e71c3d01661f983dd1c55014e6ef84c300520094500402980e200a46ef84bf0986013427a84dd03e600940298061058e41bc19e806a80a7377c02684f5004a043400c40299bbe12fc2618447009a13d426e84df004a035c038809f00a604340144053813e111439c8f68809b014c6ef90ab098607cc25f8025009a0b1c39c919c809b013402986dd09e2377c26182231f9605ac061897080a701346ef84c3004a40b4500404d9bbe25f42f78619097e130c36e804d0dea37743468155076602440ad8d4700a501366ef84c3004a209c6ef90ab0bde186426181f3097e0074012807109f606e418b804d0dd608dc34682c680a73f8427d404d854247943b690508097396412a8d7e803b00746ef402f99b6133c67f401d805e007411186dc803b130c00e803d8d1a20c425f80250e720f4200ec02f007a00bc2f784bf00b6130c0f9804b058e0ecc02c801d0b020592025c1f9005f012c1618ddf009600bc06484dd009900be26181f3097e014c00d802f02b60f4403783b5058d01be2c0916080a703142f780d701be255a026c97d215617bc30c80190b02179c02680d70542255a026d0ab08da013411286dc809b130c25f83b300f9012e2f7804d04e2012c0378d4f09ee42ac0f984bf00a611b43ce80bd076601fe4b882c680a7053402685ef04e2012c037861900a62edc4ab406f89be0582025c0251bbe12fc84e804b01ea0184037406d9daa0f9c767404b9bbe12fc84e80c3009a09c4036804b00fe1e741d9404b8bde01ac025831904563d2c7cd407fa13a01f616381f280a7035c51185c2809b05342f78ddf098612fc11b81f3009a01b41d98071019a0b1c04e868d003220c4029811880e3377c25f806e80db17bc2838003045501ae2f7802500a9019e247803a80cb009446989d88007000c04440638006226a02fc003076d016e00181b480af000c0cf4055800604ca019c0030065013e00184d6809b000c7a7404b8006208a023c0032101011600185b68087000c14b403f8006076a01ec0031ff100ee00185dc8073000c5824027827a2f42010c01f0042145200cc0030c15005e0018055022d003623b81f2800f009450a8d2d1519001610d8018800700ec0018017094a177c2f185e5024a0c5c2068005079a003417f89f10f1500160018017094a00ec2f1840d0bca1ce42ef878b20e213da001c0050076001c2039191000618242da80170bbe178c257851d004e08740898ca4802f001c00186090b6a001c00285e10b9a172c2ef801700723314651821d0a96036201cc005007a088c01c403d800e001420491910bc2177c06c8ca480730014204840b07b6001c01e8039199100f60038005081246440d44039800a32dc6588c6d043a198463f40178bbe178c2658007000a17842e685cb0bbe3314367854b043a328a006c0070b9a172c4b54007800a001c111803b027a001c00280030bc2177c304803d043a00346498c6b198a005c20385bb197e32bc2d3851b17f9005e63d8cc50b9a172c2ef8cb50a9e005a006c0070bca00142f188a3020600ec036821d00061024205800d196232546368cc118fe31346278cb7008a03b413f81cb06c6114c325400d8bc6177c2648007007600e400684fa807b129401d80050006177c2f186090bca) (ReplayFast.packedGroup 6 0x1fe02b8025005e002404c801102b601e411b808b008214c4000800f009600cc0158e011c0e37e47078d3700631a8c13e81cd002500462ec8bb32341002602b8031001e00440cd800880d30014034406f809a13fa01fc785011d00161cb8041000a0f64838807f00d90016002806e806f00dc01f4035806a00fa04cc21d007d022e112803e80f3088c01f4077842a00fa037ce3d00d301047b980e480c7103c03e404180b20104027802500ea0492020c06f00f2010402c806f00d213d4031807d1ed605a4003406380b201bc03a806300d20094416406f833a01dc037802c80ef00948e28a1680c7141c007808b009e028c0078059002101862cc846b00c500f600791b500c1002e7b590b9000f002c003403180ee034c0014011802200f2015c011005500260048030812b28ec018400f801e00c2035c06b0061024e00880fc800b00440028030811f004405d4003800600c2045c1a5006102263468030810f004442c408580220b22041c3310061020608f803080ff355c01840798e2a00c203bc0110fc101d6524803080e31b9c018406f93ca00c2036c011029501a684c803080cf24fc0184065802246da031d0ab006101865ab803080bf377c018405da06200c202dcf99006101662f8803080af17bc018405380222be2028c0110681013e00881c2809b12fc0184041a05e00c2009c04104aa19dc33c862d0d1607ac0098650808f34b4405888a806f00c41118178806b00c410c821f015500be43d8030805b00440324023804600c2008cfab0061002e008802d001600bc091803519b900be78584cf1bd9002e0058017005d00b6016800b002e3412016cd1502463c4a008c02d0ce6004401b403f8dba00c201ec7e10c4246d201dc5d90baa152c2368c00806f37d479a84cf1e5900d668784cf1a2900c601280711a5a01b2016cd1b0732337a00fc01f1c4e38b40428ce8803f00b400f802719d900b6673800b1c5500265ab893f001203442704023873e0ec41d385f11222008c10680370a160112015c2c900260682014c3dd03e5009e1f381f280430f940f9401f87d207ca00dc3fd03e5005e1f981f28027158c0f9400980020b72002c00f0181000e0b5800180060c540008009008e02e40468001001217bc02384cc8003005c00080e50012011c00080050b6617bc0518579004e005c08385d5082628dc0a3832b066e001c0a9878d0125001600b859500b900060008013001217bc00b8107003616e411280048037011c00480b90bde1754051860f0b620c8419180dd1f1a00ec0ab40018b6616ec004860f0026011c2f785d50146005c1908f8d059e08940004013808e002400b8d430099002602380a3002e009400485db0bb20ba401f801b0b76007c1688029044a08847d188470042017c015802d1a86004a016c0a3000100ae000840920dd00a6014801b17b616cc00b805c8053005c00485db007e0b9c014822d004a13c40b140298036007c0f48025008e028c67a8009003616ec2ec8d0905a22f6c00b809100522cc402f40298122005c83784c100a5006e00482e70166005c2ed803f008e028c2bb8579005601640148f99038600b4028801b0b621854270802508d633d4048401b803601dc2dc402d808e028c0128dd500523e8c39380470146002417380b300b2252c03a863c8053002417380b300b200ac2bb80170bb600fc1bd80470146009401080290b72252c02b8017013500a60138579008e005c083802b05a216c46ac805f0c2e119c235832b000e00a4523402b8af202b4027401f8b760cdc5ee8a9b05a6473c0be40098012005c02380a309e24024101802a801300242bb8ba2801300d4016801f008e028c00b80090b7616e42bc8595015e00c402d807901ea07cc55983d30f3e015c7d182230079015e02b810680b703ec05681c280af025403c80f503e61e7c02d403180be20fc4a54009808e028c00b82d1059e015c0308031043608947d1800181e203fc0e1800100123852018c031004a024455982270825018600f80470146029c01280350c921f5202fc6150c320cfc4a5405d946e08d40f9405b8ab203fa02cc33f01a22e140ca8782809b174c25180b88077052406890c9023900ae0ab8f49021e00ea014c4190125008604a80b70112419c043401b803600b4012822b09e2081a001c315005200ac2f78f99004a005c2788021009a000c02380590456131c062823d0b62014a026c05b00ba180c175851500cd00a6012802b0bde008400b84f10051008601585ef0bfe13c4012804d104e00ac00b85ef0bfe011c0108b571ef21a3403f81f2809b377c0154021805617bc2ff84f1002e0094030849b00c6017c5598a1300420132031caaf00550186015805920ca17bc2ff89710056005c2f785ff0d1a13c404840599f5600aa01dcf930075014e2f784f1002e009403182270e7207ba01fc03f042100ae012806d062a03bc278809503ce0bbc16d82d900a5005e288802b002e33c41518775065600ac5cb8347010500ae1678017130e25a4244858f0eea37740ae804700d217642898d5908d6422488c840f0826028c0cb808d0ec9005e030815d1ab2261c6ee8925103a15ec3ba896903e60a8c19585f3008e0094235802b059e0564003802700b2025420c806f08ea01b4077801703ce399a030c58f0b66008c012857b0aee))) (q (q (ReplayFast.packedGroup 4 0x446fd8e111c4e34ec701827f0396004c1054011800a006c00b80271c3e1284714400d800a38b47158021005238bc2508e2480070054004800d094602344b880bf01861384001400d805e022400684a100c5003601780e4800b0104002800d009a023403683d7094201f2006c00900d2128a002c0091ee6023400284a28013174c24e805a8003000402b8025005600440408055001e013c004803700e23eb48c78507006a3d4403b8fcb003e008c383803e800300b400880010eb201cc040800f00ae007456880310066257455582a9001a448c19591710c2d00ce4d08da5177d00c60078b6a803b00b400880010eb201cc00e8b71006222246f1895480632b244c68da516dd0076016801100021d6402f84a50062020402b8097006600742778896803b439444e801d10e500ce0198095113a00744344033812a217c15480828063009400880810002003c43e874f005a017c2528025001e439450b402b81aa034c02880668023004400ac4a100bd0046004802f00220244030806a8023002401280410a6200bc0078057011608dc03c815b0132004426a804b006600ac1388785011e34fc7028e13002a37f2015c0570012009404c802f09aa00cc0ad8011009601e411b808b008214c4000800f00fe00ac00b8e031a7638446fd80311c15) (ReplayFast.packedGroup 3 0x143c983d101a61f42000c00300ba00040618971000d000600080090006016400582e9008a010c02e8025000a016c193801904c608cc28584a101c2018c04c85510b0a004c008800c80270014001805900ea021406780868017001401281210092001e001805d004a001402c805b0f2612840318f6b20d2001a002c1150006016402d80250002004c002803b01320b9c03a811b0942024c1e78062800b000c02c8001000a053c009831b00790016001805d0002016403a8039212e016c00287db02e201ec25080630016138405f833f01d220ca009c00300b201d403280090095000e002806f0005004603c8237000a)) (q (ReplayFast.packedGroup 1 0x1e002802d004a003c04a8a16800b017c2528001004a011c43e400380ae13ba000c0050006016402d8025094200043e5804900c60004001805d004a) (ReplayFast.packedGroup 0 0x17c2528005000e000c000880b00a5000e00780032389))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26329 : (runProg 6 (evenMask 217) (s26329,get4 s26329 0) p26329).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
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
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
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
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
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
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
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
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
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
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h64 h74 h76 h84 h91 h94 h104 h107 h109 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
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
  have good : Claims4 f s26329 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4594 u43 43) u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z908,(R Z5369 u117 117),Z908,Z908⟩,⟨Z1837,Z5866,Z1837,Z1837⟩,⟨(R (R Z3119 u116 116) u128 128),Z7415,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4793 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5466 u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2054,Z6446,Z2054,Z2054⟩,⟨Z3519,(R Z7593 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4946,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1355,Z5615,Z1355,Z1355⟩,⟨Z2507,(R Z6858 u104 104),Z2507,Z2507⟩,⟨Z4068,(R (R Z7768 u28 28) u116 116),Z4068,Z4068⟩⟩,⟨⟨(R u7 Z720 7),Z5252,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1718,Z5750,Z1718,Z1718⟩,⟨(R u126 Z2818 126),Z7010,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4376⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4632 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1008 84),(R (R Z5388 u43 43) u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1898,Z6014,Z1898,Z1898⟩,⟨Z3318,Z7462,Z3318,Z3318⟩⟩,⟨⟨Z289,(R Z4828 u76 76),Z289,Z289⟩,⟨(R u71 Z1175 71),(R (R (R Z5484 u91 91) u109 109) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u74 Z2177 74),(R (R Z6550 u28 28) u104 104),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3644,Z7636,Z3644,Z3644⟩⟩,⟨⟨(R (R u74 Z487 74) u76 76),Z5000,(R (R u74 Z487 74) u76 76),(R (R u74 Z487 74) u76 76)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5645,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6905,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4211,Z7822,Z4211,Z4211⟩⟩,⟨⟨Z771,(R (R Z5278 u43 43) u107 107),Z771,Z771⟩,⟨Z1749,Z5772,Z1749,Z1749⟩,⟨Z2884,Z7193,Z2884,Z2884⟩,Z4432⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4704,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1060,(R (R (R Z5422 u43 43) u91 91) u107 107),Z1060,Z1060⟩,⟨Z1969,Z6178,Z1969,Z1969⟩,⟨Z3375,Z7508,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z321 71),(R Z4852 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1219 84),Z5525,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2282,(R (R Z6682 u104 104) u116 116),Z2282,Z2282⟩,⟨Z3756,(R Z7676 u116 116),Z3756,Z3756⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z5198,(R (R (R Z569 u10 10) u28 28) u140 140),(R (R (R Z569 u10 10) u28 28) u140 140)⟩,⟨(R Z1600 u91 91),(R (R Z5675 u43 43) u107 107),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2656,Z6947,Z2656,Z2656⟩,Z4246⟩,⟨⟨(R Z806 u76 76),(R Z5316 u91 91),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1771,(R (R Z5799 u43 43) u107 107),Z1771,Z1771⟩,⟨(R u57 Z2941 57),Z7268,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4484 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4771 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,(R Z5447 u91 91),Z1105,Z1105⟩,⟨(R u7 Z1996 7),Z6354,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3447,(R Z7547 u104 104),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4877 u76 76) u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1268 121),Z5574,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2449 u107 107) u109 109),Z6780,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨(R Z4000 u76 76),(R (R Z7739 u28 28) u116 116),(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩,⟨⟨Z654,(R (R Z5218 u91 91) u117 117),Z654,Z654⟩,⟨Z1659,(R (R Z5708 u43 43) u107 107),Z1659,Z1659⟩,⟨Z2677,Z6981,Z2677,Z2677⟩,Z4304⟩,⟨⟨(R u65 Z856 65),Z5347,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1821,(R Z5826 u109 109),Z1821,Z1821⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7334,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4540 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4603 u43 43) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z938 u20 20),Z5375,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1853,Z5966,Z1853,Z1853⟩,⟨(R u126 Z3204 126),Z7428,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4802 u76 76) u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5470 u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),(R Z6494 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3546,Z7608,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z424 65),(R Z4961 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1435 84),(R (R Z5622 u43 43) u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2518 57),(R Z6864 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R Z4092 u109 109),(R Z7801 u116 116),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩,⟨⟨(R u71 Z733 71),Z5256,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1729,(R (R Z5756 u43 43) u107 107),Z1729,Z1729⟩,⟨Z2832,(R Z7017 u104 104),Z2832,Z2832⟩,(R (R Z4388 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4644 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5393 u109 109) u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6034,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z3323,Z7470,Z3323,Z3323⟩⟩,⟨⟨Z295,(R (R Z4834 u76 76) u117 117),Z295,Z295⟩,⟨Z1197,(R Z5489 u91 91),Z1197,Z1197⟩,⟨Z2254,(R Z6594 u116 116),Z2254,Z2254⟩,⟨Z3651,Z7642,Z3651,Z3651⟩⟩,⟨⟨(R u74 Z491 74),(R (R Z5027 u43 43) u107 107),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R Z1499 u125 125),(R (R Z5654 u43 43) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2608 u116 116),Z6917,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨(R (R Z4220 u43 43) u107 107),Z7829,(R (R Z4220 u43 43) u107 107),(R (R Z4220 u43 43) u107 107)⟩⟩,⟨⟨Z779,(R (R Z5288 u109 109) u117 117),Z779,Z779⟩,⟨Z1753,(R Z5779 u117 117),Z1753,Z1753⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7201,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,(R Z4440 u109 109)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4716 u117 117),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1074 u117 117),(R Z5432 u91 91),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6214 u104 104),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3382,Z7516,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4859 u43 43) u76 76) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1223,(R (R Z5533 u43 43) u107 107),Z1223,Z1223⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z6710 u116 116),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3800,(R Z7693 u28 28),Z3800,Z3800⟩⟩,⟨⟨Z609,Z5202,Z609,Z609⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5685 u109 109),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2660 u116 116),(R Z6957 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4266⟩,⟨⟨Z811,(R Z5320 u91 91),Z811,Z811⟩,⟨Z1792,(R (R Z5804 u43 43) u107 107),Z1792,Z1792⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7276 u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,Z4502⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4775 u43 43) u76 76) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1112,(R Z5451 u91 91),Z1112,Z1112⟩,⟨(R u71 Z2019 71),(R Z6382 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3471,(R Z7557 u104 104),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4885 u76 76) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1280 121),Z5588,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2463,(R Z6788 u104 104),Z2463,Z2463⟩,⟨(R Z4012 u76 76),(R Z7744 u28 28),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩,⟨⟨(R u74 Z679 74),Z5236,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u1 Z1674 1),Z5715,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2691 u20 20),Z6988,(R Z2691 u20 20),(R Z2691 u20 20)⟩,(R Z4330 u91 91)⟩,⟨⟨(R Z885 u20 20),Z5353,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1825,(R Z5839 u117 117),Z1825,Z1825⟩,⟨(R u57 Z3020 57),(R Z7358 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4611 u43 43) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z969 u91 91),Z5379,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1868 u116 116),Z5982,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u127 Z3256 127),(R Z7439 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z261,(R (R Z4806 u76 76) u91 91),Z261,Z261⟩,⟨(R u71 Z1161 71),(R (R (R Z5475 u43 43) u91 91) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,(R Z6514 u104 104),Z2136,Z2136⟩,⟨Z3551,(R Z7616 u116 116),Z3551,Z3551⟩⟩,⟨⟨(R u65 Z431 65),Z4986,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1461,Z5633,Z1461,Z1461⟩,⟨(R u121 Z2547 121),(R Z6872 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4112,(R Z7808 u104 104),Z4112,Z4112⟩⟩,⟨⟨(R u71 Z742 71),Z5266,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1736,(R Z5761 u109 109),Z1736,Z1736⟩,⟨Z2857,(R Z7025 u116 116),Z2857,Z2857⟩,Z4404⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4664,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5400,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1928,Z6058,Z1928,Z1928⟩,⟨Z3351,(R Z7488 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4840 u43 43) u76 76) u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1206,(R (R Z5499 u91 91) u117 117),Z1206,Z1206⟩,⟨Z2258,(R Z6622 u116 116),Z2258,Z2258⟩,⟨Z3689,(R (R Z7650 u28 28) u116 116),Z3689,Z3689⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5039,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1565,(R Z5664 u109 109),Z1565,Z1565⟩,⟨Z2613,Z6926,Z2613,Z2613⟩,⟨Z4228,(R Z7842 u116 116),Z4228,Z4228⟩⟩,⟨⟨Z787,Z5293,Z787,Z787⟩,⟨Z1758,Z5786,Z1758,Z1758⟩,⟨Z2908,(R Z7217 u28 28),Z2908,Z2908⟩,(R Z4456 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4739 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,(R Z5438 u91 91),Z1079,Z1079⟩,⟨(R u7 Z1981 7),Z6294,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3390,(R Z7523 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z330 71),(R Z4866 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1227 84),(R (R Z5552 u43 43) u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6720,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3854,(R Z7707 u104 104),Z3854,Z3854⟩⟩,⟨⟨Z631,Z5206,Z631,Z631⟩,⟨Z1638,(R Z5694 u117 117),Z1638,Z1638⟩,⟨(R Z2664 u116 116),Z6971,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R Z4278 u43 43) u107 107)⟩,⟨⟨(R u65 Z840 65),(R Z5336 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1813 u107 107),(R (R (R Z5812 u43 43) u107 107) u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2955 121),Z7295,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4516⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4780 u76 76) u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1123 u94 94),(R (R Z5456 u91 91) u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2024 u104 104),(R Z6410 u28 28),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3489,(R Z7568 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z362 71),(R Z4892 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),Z5595,(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z6795,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨(R Z4024 u76 76),(R Z7753 u28 28),(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5243 u117 117),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1695 65),(R (R Z5722 u43 43) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6994 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R (R (R Z4336 u43 43) u91 91) u107 107)⟩,⟨⟨(R u84 Z894 84),Z5357,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1829,(R Z5848 u117 117),Z1829,Z1829⟩,⟨(R u121 Z3046 121),(R Z7375 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4562⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4616 u43 43) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1001 84),(R (R Z5384 u43 43) u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1879,Z5998,Z1879,Z1879⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7449 u28 28),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z270,(R (R Z4811 u76 76) u91 91),Z270,Z270⟩,⟨(R u71 Z1169 71),(R (R (R Z5479 u43 43) u91 91) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R Z6534 u28 28),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3633,(R (R Z7625 u104 104) u116 116),Z3633,Z3633⟩⟩,⟨⟨(R u74 Z483 74),Z4992,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1484,(R Z5639 u117 117),Z1484,Z1484⟩,⟨Z2570,(R Z6879 u116 116),Z2570,Z2570⟩,⟨Z4200,(R Z7815 u116 116),Z4200,Z4200⟩⟩,⟨⟨(R u71 Z749 71),(R Z5273 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1741,(R Z5766 u109 109),Z1741,Z1741⟩,⟨(R u127 Z2868 127),Z7176,(R u127 Z2868 127),(R u127 Z2868 127)⟩,Z4422⟩⟩,⟨⟨⟨Z35,Z4683,Z35,Z35⟩,⟨Z1046,(R Z5412 u117 117),Z1046,Z1046⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6082 u104 104),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z3357,(R Z7502 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z317 7),(R Z4846 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1212,Z5509,Z1212,Z1212⟩,⟨Z2262,Z6650,Z2262,Z2262⟩,⟨Z3694,Z7669,Z3694,Z3694⟩⟩,⟨⟨Z551,Z5045,Z551,Z551⟩,⟨(R u127 Z1588 127),Z5670,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2632,Z6940,Z2632,Z2632⟩,⟨(R Z4239 u117 117),(R Z7851 u116 116),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩,⟨⟨Z799,Z5305,Z799,Z799⟩,⟨Z1762,(R (R (R Z5794 u43 43) u107 107) u109 109),Z1762,Z1762⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z7253 u28 28),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,Z4470⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4747 u76 76) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5443 u91 91),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1990 7),Z6314,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3428,Z7539,Z3428,Z3428⟩⟩,⟨⟨Z334,(R (R (R Z4871 u43 43) u76 76) u107 107),Z334,Z334⟩,⟨(R u57 Z1239 57),(R (R Z5562 u109 109) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2401,Z6757,Z2401,Z2401⟩,⟨(R Z3984 u76 76),Z7714,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩,⟨⟨(R Z649 u109 109),(R (R (R Z5213 u43 43) u91 91) u107 107),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5700,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2669,Z6976,Z2669,Z2669⟩,Z4288⟩,⟨⟨(R u65 Z849 65),(R (R Z5343 u43 43) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1817 u107 107),(R Z5821 u109 109),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2962 121),Z7320,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4531⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4788 u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1128 u94 94),(R (R Z5460 u91 91) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2044,(R Z6430 u104 104),Z2044,Z2044⟩,⟨Z3501,(R Z7589 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z368 71),Z4924,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u74 Z1322 74),(R (R Z5608 u43 43) u107 107),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6844 u28 28),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨(R Z4044 u76 76),(R (R Z7759 u28 28) u104 104),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩,⟨⟨(R u7 Z713 7),Z5248,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),Z5736,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2812 126),(R (R Z6999 u28 28) u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4360 u91 91)⟩,⟨⟨(R u84 Z903 84),Z5361,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1833,(R Z5857 u117 117),Z1833,Z1833⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7403,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,(R Z4576 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4598 u43 43) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z909,Z5371,Z909,Z909⟩,⟨Z1838,(R Z5869 u117 117),Z1838,Z1838⟩,⟨(R Z3120 u128 128),(R Z7418 u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4795 u76 76) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5467 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2055,Z6450,Z2055,Z2055⟩,⟨Z3521,(R Z7594 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4948 u117 117),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1358,(R (R (R Z5617 u43 43) u107 107) u109 109),Z1358,Z1358⟩,⟨(R u57 Z2509 57),Z6859,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4076,Z7797,Z4076,Z4076⟩⟩,⟨⟨(R u7 Z722 7),Z5253,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1723,(R (R (R Z5753 u43 43) u107 107) u109 109),Z1723,Z1723⟩,⟨(R Z2821 u117 117),(R Z7011 u104 104),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4379⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4636 u109 109) u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1010 84),(R Z5390 u109 109),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1919 u109 109),Z6018,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z3319,(R Z7463 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z291,(R (R (R Z4829 u43 43) u76 76) u107 107),Z291,Z291⟩,⟨Z1182,(R (R Z5485 u91 91) u109 109),Z1182,Z1182⟩,⟨(R Z2183 u110 110),(R Z6554 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3645,Z7637,Z3645,Z3645⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z5010,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5648 u117 117),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2596,Z6906,Z2596,Z2596⟩,⟨Z4216,(R Z7823 u104 104),Z4216,Z4216⟩⟩,⟨⟨Z774,(R (R Z5279 u43 43) u107 107),Z774,Z774⟩,⟨Z1750,(R Z5775 u117 117),Z1750,Z1750⟩,⟨Z2885,Z7195,Z2885,Z2885⟩,(R (R Z4434 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4711 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1070,(R Z5424 u91 91),Z1070,Z1070⟩,⟨(R (R Z1971 u104 104) u110 110),Z6190,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3376,(R Z7510 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z322 71),(R Z4853 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1220 84),Z5526,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2285,(R Z6686 u104 104),Z2285,Z2285⟩,⟨Z3793,(R Z7683 u116 116),Z3793,Z3793⟩⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u140 140),(R (R Z5199 u43 43) u107 107),(R (R (R Z572 u10 10) u28 28) u140 140),(R (R (R Z572 u10 10) u28 28) u140 140)⟩,⟨Z1606,(R (R (R Z5676 u43 43) u107 107) u117 117),Z1606,Z1606⟩,⟨Z2657,(R Z6949 u28 28),Z2657,Z2657⟩,Z4248⟩,⟨⟨(R Z807 u76 76),(R Z5317 u91 91),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1787 u43 43),(R (R Z5800 u43 43) u107 107),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2945 57),(R Z7270 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4490⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4772 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1106,(R Z5448 u91 91),Z1106,Z1106⟩,⟨(R u7 Z1997 7),Z6358,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3449,Z7548,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4881 u76 76) u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1270 121),Z5575,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2454,(R Z6783 u28 28),Z2454,Z2454⟩,⟨(R Z4004 u76 76),(R Z7740 u28 28),(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩,⟨⟨(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R Z5220 u91 91),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1663 1),(R Z5709 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2678,(R Z6982 u28 28),Z2678,Z2678⟩,Z4308⟩,⟨⟨Z859,(R Z5348 u117 117),Z859,Z859⟩,⟨Z1822,(R Z5830 u109 109),Z1822,Z1822⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7337,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4607 u43 43) u107 107) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z940 u20 20),Z5376,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1859,Z5970,Z1859,Z1859⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z7429 u104 104),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4803 u76 76) u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5471 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z6502,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3547,(R Z7610 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z427 65),Z4979,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1438 84),(R (R Z5623 u43 43) u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2535 121),Z6865,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4100,(R Z7803 u104 104),Z4100,Z4100⟩⟩,⟨⟨(R u71 Z736 71),Z5258,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1730,(R (R (R Z5757 u43 43) u107 107) u117 117),Z1730,Z1730⟩,⟨Z2838,(R Z7020 u116 116),Z2838,Z2838⟩,(R Z4392 u109 109)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4651,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5394 u109 109),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6046,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z3326,(R Z7472 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z296,(R Z4835 u76 76),Z296,Z296⟩,⟨Z1202,(R Z5491 u91 91),Z1202,Z1202⟩,⟨Z2255,Z6602,Z2255,Z2255⟩,⟨Z3661,(R Z7646 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R (R u74 Z492 74) u76 76),Z5036,(R (R u74 Z492 74) u76 76),(R (R u74 Z492 74) u76 76)⟩,⟨Z1553,(R Z5659 u117 117),Z1553,Z1553⟩,⟨(R Z2610 u116 116),Z6920,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨(R Z4222 u109 109),(R Z7833 u104 104),(R Z4222 u109 109),(R Z4222 u109 109)⟩⟩,⟨⟨Z780,(R Z5289 u109 109),Z780,Z780⟩,⟨Z1754,Z5781,Z1754,Z1754⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7203,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,Z4447⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4722,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1075 u117 117),(R Z5433 u91 91),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1975 u110 110),Z6218,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3384,Z7518,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4860 u76 76) u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1224,Z5540,Z1224,Z1224⟩,⟨(R (R Z2292 u76 76) u107 107),Z6716,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3818,(R (R Z7695 u28 28) u116 116),Z3818,Z3818⟩⟩,⟨⟨Z620,Z5203,Z620,Z620⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z5689 u117 117),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨(R Z2661 u116 116),Z6959,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4268⟩,⟨⟨(R u1 Z814 1),(R (R Z5323 u91 91) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1794,(R (R Z5805 u43 43) u107 107),Z1794,Z1794⟩,⟨(R u121 Z2949 121),Z7279,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4506⟩⟩,⟨⟨⟨Z141,(R (R Z4776 u76 76) u109 109),Z141,Z141⟩,⟨Z1114,(R Z5452 u91 91),Z1114,Z1114⟩,⟨(R u71 Z2021 71),Z6386,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3472,(R (R Z7559 u104 104) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z343 7),(R Z4886 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1282 u91 91),(R (R Z5589 u43 43) u107 107),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2472,Z6790,Z2472,Z2472⟩,⟨(R (R (R Z4014 u43 43) u76 76) u107 107),(R Z7748 u28 28),(R (R (R Z4014 u43 43) u76 76) u107 107),(R (R (R Z4014 u43 43) u76 76) u107 107)⟩⟩,⟨⟨Z680,(R (R Z5238 u43 43) u107 107),Z680,Z680⟩,⟨(R u65 Z1689 65),(R (R Z5718 u43 43) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2692 u20 20),(R Z6990 u116 116),(R Z2692 u20 20),(R Z2692 u20 20)⟩,(R Z4332 u91 91)⟩,⟨⟨(R Z887 u20 20),(R (R Z5354 u43 43) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1826,Z5841,Z1826,Z1826⟩,⟨(R u57 Z3022 57),(R (R Z7360 u28 28) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4554 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4612 u43 43) u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z997 84),Z5380,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5986,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u127 Z3257 127),(R Z7442 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z267,(R (R Z4808 u76 76) u91 91),Z267,Z267⟩,⟨(R u71 Z1163 71),(R (R (R Z5476 u43 43) u91 91) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6518,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3610,Z7619,Z3610,Z3610⟩⟩,⟨⟨(R u74 Z472 74),(R Z4987 u117 117),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5634 u117 117),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2548 121),(R Z6874 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4116,(R Z7809 u104 104),Z4116,Z4116⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5268 u43 43) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1738,(R Z5762 u109 109),Z1738,Z1738⟩,⟨Z2858,Z7026,Z2858,Z2858⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4668,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,Z5401,Z1023,Z1023⟩,⟨Z1931,Z6066,Z1931,Z1931⟩,⟨Z3352,Z7489,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z308 7),(R Z4842 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1207 u20 20),(R (R Z5503 u91 91) u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2259,(R Z6634 u104 104),Z2259,Z2259⟩,⟨Z3690,Z7654,Z3690,Z3690⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5040,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1579 u63 63),Z5665,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2619,(R Z6930 u116 116),Z2619,Z2619⟩,⟨Z4231,(R (R Z7844 u104 104) u116 116),Z4231,Z4231⟩⟩,⟨⟨Z788,Z5296,Z788,Z788⟩,⟨Z1759,(R (R (R Z5789 u43 43) u107 107) u109 109),Z1759,Z1759⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z7227,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,Z4460⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4742 u43 43) u76 76) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,(R (R Z5439 u91 91) u117 117),Z1082,Z1082⟩,⟨(R u7 Z1984 7),Z6298,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3422,(R Z7525 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R (R Z4868 u43 43) u76 76) u107 107) u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1228,(R (R (R Z5555 u43 43) u107 107) u117 117),Z1228,Z1228⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6725,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3866,Z7708,Z3866,Z3866⟩⟩,⟨⟨Z637,(R Z5210 u91 91),Z637,Z637⟩,⟨Z1640,Z5695,Z1640,Z1640⟩,⟨Z2665,(R Z6972 u28 28),Z2665,Z2665⟩,(R (R Z4279 u43 43) u107 107)⟩,⟨⟨(R u65 Z843 65),Z5340,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,(R (R Z5814 u43 43) u107 107),Z1814,Z1814⟩,⟨(R u121 Z2956 121),Z7301,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4524 u109 109)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4781 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1124 u94 94),(R Z5457 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2038,Z6414,Z2038,Z2038⟩,⟨Z3491,Z7572,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z363 71),(R Z4896 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z5596,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z6808 u28 28),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨(R Z4028 u76 76),(R (R Z7754 u28 28) u104 104),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩,⟨⟨Z705,Z5244,Z705,Z705⟩,⟨(R u65 Z1698 65),(R (R Z5723 u43 43) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6995 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R (R Z4340 u91 91) u109 109)⟩,⟨⟨Z897,Z5358,Z897,Z897⟩,⟨Z1830,Z5850,Z1830,Z1830⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7384,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4624 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1002 84),(R (R Z5385 u43 43) u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1885,Z6002,Z1885,Z1885⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z7451 u28 28) u116 116),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z271,(R Z4814 u76 76),Z271,Z271⟩,⟨(R u71 Z1171 71),(R (R Z5481 u91 91) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2164,(R Z6538 u28 28),Z2164,Z2164⟩,⟨Z3635,(R Z7628 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u74 Z484 74),(R (R Z4993 u43 43) u107 107),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1485,Z5640,Z1485,Z1485⟩,⟨Z2576,(R Z6881 u116 116),Z2576,Z2576⟩,⟨Z4203,(R Z7818 u104 104),Z4203,Z4203⟩⟩,⟨⟨(R u71 Z751 71),Z5274,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1743,Z5769,Z1743,Z1743⟩,⟨(R u127 Z2869 127),(R Z7178 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩,Z4427⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4688,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1050,(R Z5413 u117 117),Z1050,Z1050⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6094 u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z3359,Z7503,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z318 71),(R Z4847 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1213 84),Z5519,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2264 u43 43),(R Z6654 u104 104),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3696,(R Z7673 u104 104),Z3696,Z3696⟩⟩,⟨⟨Z553,Z5054,Z553,Z553⟩,⟨(R u127 Z1589 127),(R (R (R Z5672 u43 43) u107 107) u109 109),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2651,(R Z6941 u104 104),Z2651,Z2651⟩,(R Z4240 u117 117)⟩,⟨⟨Z800,(R Z5308 u117 117),Z800,Z800⟩,⟨Z1763,(R (R Z5796 u43 43) u107 107),Z1763,Z1763⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R Z7255 u28 28) u116 116),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,Z4476⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4748 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5444 u91 91),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1992 7),(R Z6330 u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3430,(R Z7541 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R (R Z4872 u43 43) u76 76) u107 107) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),Z5566,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2405,Z6771,Z2405,Z2405⟩,⟨(R Z3988 u76 76),(R Z7716 u116 116),(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z5214 u91 91) u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5702 u117 117),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2671,(R Z6977 u104 104),Z2671,Z2671⟩,Z4292⟩,⟨⟨(R u65 Z851 65),(R Z5344 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,(R Z5823 u109 109),Z1818,Z1818⟩,⟨(R u121 Z2963 121),(R Z7322 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4532⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4789 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1129,(R Z5462 u91 91),Z1129,Z1129⟩,⟨Z2047,Z6434,Z2047,Z2047⟩,⟨Z3503,(R Z7590 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z386 u104 104),Z4930,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u74 Z1328 74),(R Z5609 u109 109),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R Z6846 u28 28) u116 116),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z4056,(R (R Z7762 u28 28) u104 104),Z4056,Z4056⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5249 u43 43) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),Z5741,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2813 126),(R Z7000 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4362 u91 91)⟩,⟨⟨(R u84 Z904 84),(R (R Z5364 u43 43) u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1834,(R Z5858 u117 117),Z1834,Z1834⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7406 u104 104),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,Z4580⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4600 u43 43) u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z910,(R (R Z5373 u43 43) u107 107),Z910,Z910⟩,⟨Z1846,Z5954,Z1846,Z1846⟩,⟨(R Z3121 u116 116),(R Z7421 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4796 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5468 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2056,(R Z6474 u104 104),Z2056,Z2056⟩,⟨Z3524,(R (R Z7595 u28 28) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4954 u91 91),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u84 Z1431 84),(R (R Z5618 u43 43) u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2512 57),Z6860,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z4080,(R Z7798 u104 104),Z4080,Z4080⟩⟩,⟨⟨(R u7 Z723 7),(R Z5254 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1724,(R (R Z5754 u43 43) u107 107),Z1724,Z1724⟩,⟨Z2825,(R Z7014 u116 116),Z2825,Z2825⟩,Z4380⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4638 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1013 84),(R Z5391 u109 109),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1920 u117 117),(R Z6022 u116 116),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3321,(R Z7466 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z293,(R Z4831 u76 76),Z293,Z293⟩,⟨Z1184,(R (R Z5486 u91 91) u109 109),Z1184,Z1184⟩,⟨Z2242,(R (R Z6562 u28 28) u116 116),Z2242,Z2242⟩,⟨Z3647,Z7639,Z3647,Z3647⟩⟩,⟨⟨(R (R u74 Z489 74) u76 76),(R (R (R Z5025 u43 43) u107 107) u117 117),(R (R u74 Z489 74) u76 76),(R (R u74 Z489 74) u76 76)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5650,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2605,(R Z6907 u28 28),Z2605,Z2605⟩,⟨(R (R Z4218 u43 43) u107 107),(R (R Z7825 u104 104) u116 116),(R (R Z4218 u43 43) u107 107),(R (R Z4218 u43 43) u107 107)⟩⟩,⟨⟨Z775,(R (R Z5282 u43 43) u107 107),Z775,Z775⟩,⟨Z1751,Z5776,Z1751,Z1751⟩,⟨Z2888,Z7199,Z2888,Z2888⟩,(R (R Z4436 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4712 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1072 u117 117),(R Z5429 u91 91),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6194 u28 28),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3378,Z7511,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z324 71),(R Z4856 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1221 84),Z5529,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2289 u107 107),(R Z6694 u116 116),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3795,(R Z7691 u28 28),Z3795,Z3795⟩⟩,⟨⟨Z599,(R Z5200 u109 109),Z599,Z599⟩,⟨Z1614,(R (R Z5677 u43 43) u107 107),Z1614,Z1614⟩,⟨Z2658,Z6953,Z2658,Z2658⟩,(R Z4256 u91 91)⟩,⟨⟨(R Z809 u76 76),(R (R (R Z5318 u43 43) u91 91) u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1788,(R (R Z5802 u43 43) u107 107),Z1788,Z1788⟩,⟨(R u57 Z2946 57),(R Z7273 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4491⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4773 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R Z5449 u91 91),Z1108,Z1108⟩,⟨(R u71 Z2016 71),(R Z6362 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3469,(R Z7550 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z340 7),(R Z4883 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1271 121),(R Z5582 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2459,Z6784,Z2459,Z2459⟩,⟨(R Z4008 u76 76),(R Z7742 u28 28),(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩,⟨⟨(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),Z5233,(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1666 1),Z5710,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2680,Z6983,Z2680,Z2680⟩,(R Z4316 u91 91)⟩,⟨⟨Z864,Z5349,Z864,Z864⟩,⟨Z1823,(R (R Z5833 u109 109) u117 117),Z1823,Z1823⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7341 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4544⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4608 u43 43) u107 107) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z947 84),Z5377,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5974,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u127 Z3254 127),(R Z7432 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R (R Z4804 u43 43) u76 76) u91 91) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R (R (R (R Z5473 u43 43) u91 91) u107 107) u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),Z6506,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3548,Z7612,Z3548,Z3548⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4982 u43 43) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z5630 u109 109),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R u121 Z2541 121),(R Z6867 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4104,Z7804,Z4104,Z4104⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5259 u43 43) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1734,(R (R Z5758 u43 43) u107 107),Z1734,Z1734⟩,⟨(R Z2850 u63 63),(R Z7022 u104 104),(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4399⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4652,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5398,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1924,Z6050,Z1924,Z1924⟩,⟨Z3327,(R (R Z7481 u104 104) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z297,(R Z4836 u76 76),Z297,Z297⟩,⟨(R Z1203 u20 20),(R Z5492 u91 91),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2256,(R Z6610 u104 104),Z2256,Z2256⟩,⟨Z3663,(R (R Z7647 u28 28) u104 104),Z3663,Z3663⟩⟩,⟨⟨Z514,Z5037,Z514,Z514⟩,⟨Z1554,Z5661,Z1554,Z1554⟩,⟨Z2611,Z6921,Z2611,Z2611⟩,⟨(R Z4223 u109 109),(R (R Z7835 u104 104) u116 116),(R Z4223 u109 109),(R Z4223 u109 109)⟩⟩,⟨⟨Z782,(R Z5290 u109 109),Z782,Z782⟩,⟨Z1755,(R Z5783 u117 117),Z1755,Z1755⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7204,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,Z4448⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4724,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,(R (R (R Z5434 u43 43) u91 91) u107 107),Z1076,Z1076⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6226 u116 116),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3385,(R Z7520 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z328 71),(R Z4861 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1225 84),Z5544,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6717,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3823,(R Z7696 u28 28),Z3823,Z3823⟩⟩,⟨⟨Z621,(R Z5204 u117 117),Z621,Z621⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5691,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2662 u116 116),(R Z6961 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4272⟩,⟨⟨(R u1 Z817 1),(R Z5324 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1797,(R (R Z5808 u43 43) u107 107),Z1797,Z1797⟩,⟨(R u121 Z2951 121),(R (R Z7285 u104 104) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4508⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4777 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1118,(R Z5454 u91 91),Z1118,Z1118⟩,⟨(R u71 Z2022 71),(R Z6394 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3475,(R Z7562 u116 116),Z3475,Z3475⟩⟩,⟨⟨(R u7 Z344 7),(R Z4887 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1288,Z5591,Z1288,Z1288⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z6791 u116 116),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨(R (R Z4020 u76 76) u109 109),(R Z7750 u28 28),(R (R Z4020 u76 76) u109 109),(R (R Z4020 u76 76) u109 109)⟩⟩,⟨⟨(R u74 Z683 74),(R Z5239 u109 109),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u65 Z1692 65),(R (R Z5719 u43 43) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2735,(R Z6992 u28 28),Z2735,Z2735⟩,(R (R (R Z4333 u43 43) u91 91) u107 107)⟩,⟨⟨(R u84 Z891 84),(R Z5355 u109 109),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1827,(R Z5843 u117 117),Z1827,Z1827⟩,⟨(R u57 Z3033 57),(R Z7372 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4558 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4614 u43 43) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z998 84),(R (R (R Z5382 u43 43) u107 107) u109 109),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5990 u28 28),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7446 u28 28),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z268,(R (R (R Z4809 u76 76) u91 91) u117 117),Z268,Z268⟩,⟨(R u71 Z1165 71),(R (R (R (R Z5477 u43 43) u91 91) u107 107) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R Z6526 u116 116),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3613,(R Z7621 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u74 Z473 74),Z4988,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5635,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R Z2556 u117 117),(R Z6875 u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z4190,(R (R Z7810 u104 104) u116 116),Z4190,Z4190⟩⟩,⟨⟨(R u71 Z746 71),(R Z5269 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1739,(R Z5763 u109 109),Z1739,Z1739⟩,⟨(R u127 Z2859 127),(R (R Z7029 u104 104) u116 116),(R u127 Z2859 127),(R u127 Z2859 127)⟩,Z4412⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4679 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,Z5405,Z1032,Z1032⟩,⟨Z1937,Z6070,Z1937,Z1937⟩,⟨Z3353,(R Z7491 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z309 7),(R Z4843 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1209 84),(R (R Z5504 u91 91) u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2260,Z6638,Z2260,Z2260⟩,⟨Z3691,Z7661,Z3691,Z3691⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z5042,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1581,Z5667,Z1581,Z1581⟩,⟨Z2620,Z6934,Z2620,Z2620⟩,⟨Z4232,(R (R Z7846 u104 104) u116 116),Z4232,Z4232⟩⟩,⟨⟨Z794,Z5298,Z794,Z794⟩,⟨Z1760,(R (R (R Z5790 u43 43) u107 107) u109 109),Z1760,Z1760⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7228 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,Z4462⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4745 u76 76),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1088,(R Z5440 u91 91),Z1088,Z1088⟩,⟨(R u7 Z1986 7),Z6306,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3425,(R (R Z7526 u28 28) u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4869 u43 43) u76 76) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1232,(R (R Z5556 u43 43) u107 107),Z1232,Z1232⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6749,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3868,(R Z7710 u116 116),Z3868,Z3868⟩⟩,⟨⟨Z646,(R Z5211 u91 91),Z646,Z646⟩,⟨Z1649,Z5696,Z1649,Z1649⟩,⟨Z2667,Z6973,Z2667,Z2667⟩,(R Z4284 u109 109)⟩,⟨⟨(R u65 Z845 65),Z5341,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1815 u107 107),(R Z5817 u109 109),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2957 121),Z7308,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4528⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4782 u76 76),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1126 u94 94),(R Z5458 u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2041,Z6418,Z2041,Z2041⟩,⟨Z3498,(R Z7578 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4899 u76 76) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),Z5598,(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2487,Z6818,Z2487,Z2487⟩,⟨(R (R Z4036 u76 76) u117 117),(R Z7755 u28 28),(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩,⟨⟨(R u7 Z707 7),Z5245,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),(R Z5730 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z6996 u28 28) u104 104),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4344 u91 91)⟩,⟨⟨Z899,(R Z5359 u117 117),Z899,Z899⟩,⟨Z1831,Z5854,Z1831,Z1831⟩,⟨Z3071,(R (R Z7390 u104 104) u116 116),Z3071,Z3071⟩,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4627 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1004 84),(R (R (R Z5386 u43 43) u107 107) u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1893,Z6006,Z1893,Z1893⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7452 u28 28),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z287,(R (R (R Z4817 u43 43) u76 76) u107 107),Z287,Z287⟩,⟨(R u71 Z1172 71),(R (R Z5482 u91 91) u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u74 Z2166 74),(R Z6542 u28 28),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3641,(R Z7633 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u74 Z485 74),Z4995,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1487,Z5641,Z1487,Z1487⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6902,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4204,Z7819,Z4204,Z4204⟩⟩,⟨⟨Z758,Z5275,Z758,Z758⟩,⟨Z1744,(R Z5770 u117 117),Z1744,Z1744⟩,⟨(R Z2874 u117 117),Z7189,(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4428⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4696 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1051,Z5415,Z1051,Z1051⟩,⟨Z1956,Z6170,Z1956,Z1956⟩,⟨Z3372,Z7505,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z319 71),(R Z4849 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1215 84),Z5522,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2279,(R Z6666 u116 116),Z2279,Z2279⟩,⟨Z3725,Z7674,Z3725,Z3725⟩⟩,⟨⟨Z555,Z5196,Z555,Z555⟩,⟨(R u127 Z1594 127),(R (R Z5673 u43 43) u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2652,Z6942,Z2652,Z2652⟩,Z4243⟩,⟨⟨Z804,Z5310,Z804,Z804⟩,⟨Z1764,(R (R Z5797 u43 43) u107 107),Z1764,Z1764⟩,⟨(R u57 Z2939 57),Z7265,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4478 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4749 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z5445 u43 43) u91 91) u107 107),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1993 7),(R Z6342 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3443,Z7542,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4873 u43 43) u76 76) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1245 57),Z5567,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u127 Z2435 127),(R Z6774 u104 104),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨(R (R Z3992 u76 76) u91 91),(R (R Z7725 u104 104) u116 116),(R (R Z3992 u76 76) u91 91),(R (R Z3992 u76 76) u91 91)⟩⟩,⟨⟨(R Z651 u109 109),(R Z5215 u91 91),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1657 u128 128),(R Z5703 u117 117),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2672,Z6978,Z2672,Z2672⟩,Z4296⟩,⟨⟨(R u65 Z853 65),Z5345,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1819,(R (R Z5824 u109 109) u117 117),Z1819,Z1819⟩,⟨(R (R u121 Z2964 121) u125 125),Z7332,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4536⟩⟩,⟨⟨⟨Z194,(R (R (R Z4790 u43 43) u76 76) u107 107),Z194,Z194⟩,⟨(R u7 Z1132 7),(R (R (R Z5464 u43 43) u91 91) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,Z6438,Z2052,Z2052⟩,⟨Z3505,(R Z7591 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z387,Z4935,Z387,Z387⟩,⟨(R Z1336 u94 94),Z5610,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6856,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z4060,(R (R Z7764 u28 28) u116 116),Z4060,Z4060⟩⟩,⟨⟨(R u7 Z716 7),(R Z5250 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1706,Z5745,Z1706,Z1706⟩,⟨(R u126 Z2815 126),Z7003,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4364 u91 91)⟩,⟨⟨(R u84 Z905 84),(R Z5365 u109 109),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1835,Z5860,Z1835,Z1835⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7409 u116 116),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,Z4584⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4602 u43 43) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z915,(R Z5374 u109 109),Z915,Z915⟩,⟨Z1848,Z5962,Z1848,Z1848⟩,⟨(R (R Z3123 u116 116) u128 128),Z7426,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4801 u76 76) u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5469 u91 91) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,(R Z6486 u116 116),Z2083,Z2083⟩,⟨Z3545,(R Z7596 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R (R Z4957 u43 43) u91 91) u107 107),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1433,(R (R Z5619 u43 43) u107 107),Z1433,Z1433⟩,⟨(R u57 Z2515 57),(R Z6861 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨(R (R Z4088 u43 43) u107 107),Z7799,(R (R Z4088 u43 43) u107 107),(R (R Z4088 u43 43) u107 107)⟩⟩,⟨⟨(R u7 Z725 7),Z5255,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,(R (R Z5755 u43 43) u107 107),Z1726,Z1726⟩,⟨Z2826,Z7016,Z2826,Z2826⟩,Z4384⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4640 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1017 84),(R Z5392 u109 109),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6026,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z3322,(R Z7469 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z294,(R Z4832 u76 76),Z294,Z294⟩,⟨Z1191,(R Z5488 u91 91),Z1191,Z1191⟩,⟨Z2253,(R Z6566 u28 28),Z2253,Z2253⟩,⟨Z3649,(R Z7641 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R (R u74 Z490 74) u76 76),(R (R Z5026 u43 43) u107 107),(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5653,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2607 u116 116),Z6911,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨(R (R Z4219 u43 43) u107 107),(R Z7828 u116 116),(R (R Z4219 u43 43) u107 107),(R (R Z4219 u43 43) u107 107)⟩⟩,⟨⟨Z777,(R (R Z5283 u43 43) u107 107),Z777,Z777⟩,⟨Z1752,Z5777,Z1752,Z1752⟩,⟨Z2897,(R Z7200 u116 116),Z2897,Z2897⟩,(R Z4438 u109 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4714 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1073 u117 117),(R Z5431 u91 91),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1973 u104 104),Z6202,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3380,(R Z7512 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z325 71),(R Z4857 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1222,Z5530,Z1222,Z1222⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6702 u116 116),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3799,(R (R Z7692 u28 28) u104 104),Z3799,Z3799⟩⟩,⟨⟨Z603,Z5201,Z603,Z603⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z5678 u43 43) u107 107),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2659,Z6955,Z2659,Z2659⟩,Z4264⟩,⟨⟨(R Z810 u76 76),(R (R Z5319 u91 91) u109 109),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1790 u43 43),(R (R (R Z5803 u43 43) u107 107) u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z2947 57),Z7274,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4496⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4774 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1109,(R (R Z5450 u91 91) u117 117),Z1109,Z1109⟩,⟨(R u71 Z2018 71),Z6374,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3470,(R Z7552 u104 104),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z341 7),(R Z4884 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),Z5584,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2461,Z6786,Z2461,Z2461⟩,⟨(R Z4010 u76 76),(R (R Z7743 u28 28) u104 104),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩,⟨⟨(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),Z5235,(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1672 1),(R Z5713 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2683,Z6986,Z2683,Z2683⟩,(R Z4322 u91 91)⟩,⟨⟨Z882,Z5352,Z882,Z882⟩,⟨Z1824,(R Z5835 u109 109),Z1824,Z1824⟩,⟨Z3018,(R Z7343 u28 28),Z3018,Z3018⟩,Z4546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4610 u43 43) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z950 84),(R Z5378 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5978,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u127 Z3255 127),Z7436,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z247,(R (R (R Z4805 u76 76) u91 91) u109 109),Z247,Z247⟩,⟨(R u71 Z1158 71),(R (R (R Z5474 u43 43) u91 91) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6510,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3550,Z7614,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z430 65),Z4985,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,Z5632,Z1447,Z1447⟩,⟨(R u121 Z2542 121),(R Z6869 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R Z4108 u117 117),(R Z7806 u116 116),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩,⟨⟨(R u71 Z740 71),(R Z5264 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1735,(R (R Z5759 u43 43) u107 107),Z1735,Z1735⟩,⟨(R u127 Z2856 127),Z7023,(R u127 Z2856 127),(R u127 Z2856 127)⟩,Z4400⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4660 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5399 u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1925,Z6054,Z1925,Z1925⟩,⟨Z3328,(R Z7484 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z298,(R Z4838 u76 76),Z298,Z298⟩,⟨(R Z1205 u20 20),(R Z5497 u91 91),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2257,Z6614,Z2257,Z2257⟩,⟨Z3670,(R Z7648 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R Z515 u43 43),(R Z5038 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1564,(R (R Z5663 u43 43) u107 107),Z1564,Z1564⟩,⟨(R Z2612 u116 116),(R Z6922 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨(R Z4224 u109 109),(R Z7838 u116 116),(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩,⟨⟨Z783,Z5292,Z783,Z783⟩,⟨Z1757,(R Z5784 u117 117),Z1757,Z1757⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7205 u28 28),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,Z4452⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4734 u76 76),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1077,(R Z5437 u91 91),Z1077,Z1077⟩,⟨Z1977,(R Z6286 u116 116),Z1977,Z1977⟩,⟨Z3388,(R Z7522 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z329 71),(R Z4862 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1226 84),Z5549,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2310,Z6719,Z2310,Z2310⟩,⟨Z3824,Z7705,Z3824,Z3824⟩⟩,⟨⟨Z628,Z5205,Z628,Z628⟩,⟨Z1637,Z5693,Z1637,Z1637⟩,⟨(R Z2663 u116 116),Z6965,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4274⟩,⟨⟨(R u1 Z823 1),Z5334,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1803,(R (R Z5809 u43 43) u107 107),Z1803,Z1803⟩,⟨(R u121 Z2953 121),(R Z7288 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4514⟩⟩,⟨⟨⟨Z163,(R Z4778 u76 76),Z163,Z163⟩,⟨Z1121,(R (R (R Z5455 u43 43) u91 91) u107 107),Z1121,Z1121⟩,⟨(R u71 Z2023 71),Z6398,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3488,Z7567,Z3488,Z3488⟩⟩,⟨⟨(R u71 Z361 71),(R Z4891 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5592,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6794,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨(R Z4022 u76 76),(R (R Z7752 u28 28) u116 116),(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩,⟨⟨(R u74 Z689 74),Z5240,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u65 Z1694 65),(R (R (R Z5721 u43 43) u107 107) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6993 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R (R (R Z4334 u43 43) u91 91) u107 107)⟩,⟨⟨(R u84 Z892 84),Z5356,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1828,Z5845,Z1828,Z1828⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7373,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,(R Z4560 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4615 u43 43) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z999 84),(R (R Z5383 u43 43) u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1871,Z5994,Z1871,Z1871⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7447 u28 28),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z269,(R (R Z4810 u76 76) u91 91),Z269,Z269⟩,⟨(R u71 Z1167 71),(R (R (R Z5478 u43 43) u91 91) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),Z6530,(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3632,Z7622,Z3632,Z3632⟩⟩,⟨⟨(R u74 Z476 74),Z4989,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5636,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2560,(R (R Z6876 u104 104) u116 116),Z2560,Z2560⟩,⟨Z4192,(R Z7813 u116 116),Z4192,Z4192⟩⟩,⟨⟨(R u71 Z748 71),Z5270,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1740,(R Z5765 u109 109),Z1740,Z1740⟩,⟨(R u127 Z2860 127),(R Z7032 u116 116),(R u127 Z2860 127),(R u127 Z2860 127)⟩,Z4416⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4680 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1044,Z5410,Z1044,Z1044⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6074,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z3355,Z7501,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z310 7),(R Z4844 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1210,(R Z5506 u91 91),Z1210,Z1210⟩,⟨Z2261,(R Z6646 u116 116),Z2261,Z2261⟩,⟨Z3692,Z7663,Z3692,Z3692⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5044,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u127 Z1583 127),(R Z5668 u117 117),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2623,Z6938,Z2623,Z2623⟩,⟨Z4236,(R Z7849 u116 116),Z4236,Z4236⟩⟩,⟨⟨Z798,Z5301,Z798,Z798⟩,⟨Z1761,(R (R (R (R Z5792 u43 43) u107 107) u109 109) u117 117),Z1761,Z1761⟩,⟨(R (R Z2928 u104 104) u128 128),Z7232,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,Z4464⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4746 u76 76),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5441 u91 91),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1987 7),(R Z6310 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3427,(R Z7527 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4870 u43 43) u76 76) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1235,(R (R Z5557 u43 43) u107 107),Z1235,Z1235⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6754 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨(R Z3976 u76 76),(R Z7713 u104 104),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨(R Z647 u109 109),(R Z5212 u91 91),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5699,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2668,Z6975,Z2668,Z2668⟩,Z4286⟩,⟨⟨(R u65 Z847 65),Z5342,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1816 u107 107),(R Z5818 u109 109),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2961 121),(R Z7310 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4530⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4787 u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1127 u94 94),(R Z5459 u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2042,Z6422,Z2042,Z2042⟩,⟨Z3500,(R Z7588 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z366 71),(R Z4901 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u74 Z1317 74),Z5606,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6823,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨(R Z4040 u76 76),(R Z7758 u28 28),(R Z4040 u76 76),(R Z4040 u76 76)⟩⟩,⟨⟨(R u7 Z710 7),Z5247,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),Z5733,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2809 126),(R Z6997 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4356 u91 91) u117 117)⟩,⟨⟨(R u84 Z901 84),Z5360,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1832,Z5855,Z1832,Z1832⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7393 u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,(R Z4574 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4628 u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1007 84),(R (R Z5387 u43 43) u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1894,(R Z6010 u104 104),Z1894,Z1894⟩,⟨Z3317,Z7461,Z3317,Z3317⟩⟩,⟨⟨Z288,(R Z4824 u76 76),Z288,Z288⟩,⟨(R u71 Z1174 71),(R (R Z5483 u91 91) u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u74 Z2171 74),(R Z6546 u28 28),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3642,Z7634,Z3642,Z3642⟩⟩,⟨⟨(R u74 Z486 74),Z4996,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1490,(R Z5643 u117 117),Z1490,Z1490⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6903,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4206,(R Z7821 u116 116),Z4206,Z4206⟩⟩,⟨⟨Z770,(R (R (R Z5277 u43 43) u107 107) u109 109),Z770,Z770⟩,⟨Z1746,Z5771,Z1746,Z1746⟩,⟨Z2878,(R Z7192 u28 28),Z2878,Z2878⟩,Z4430⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4702,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1054,(R Z5419 u91 91),Z1054,Z1054⟩,⟨Z1957,Z6174,Z1957,Z1957⟩,⟨Z3373,Z7506,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4850 u43 43) u76 76) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1217,(R (R Z5523 u43 43) u107 107),Z1217,Z1217⟩,⟨Z2280,(R Z6674 u104 104),Z2280,Z2280⟩,⟨Z3732,Z7675,Z3732,Z3732⟩⟩,⟨⟨Z564,Z5197,Z564,Z564⟩,⟨(R u127 Z1595 127),(R (R Z5674 u43 43) u107 107),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2655,(R Z6944 u116 116),Z2655,Z2655⟩,Z4244⟩,⟨⟨(R Z805 u76 76),(R Z5315 u91 91),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1765,(R (R (R Z5798 u43 43) u107 107) u117 117),Z1765,Z1765⟩,⟨(R u57 Z2940 57),(R Z7267 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4480 u43 43) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4769 u76 76) u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R (R Z5446 u91 91) u109 109),Z1103,Z1103⟩,⟨(R u7 Z1995 7),Z6350,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3446,(R Z7544 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4874 u43 43) u76 76) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),Z5572,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u127 Z2437 127),(R Z6777 u116 116),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨(R Z3996 u76 76),(R Z7735 u28 28),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩,⟨⟨Z652,(R Z5217 u91 91),Z652,Z652⟩,⟨(R (R Z1658 u94 94) u128 128),Z5705,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2674,(R Z6980 u116 116),Z2674,Z2674⟩,(R Z4300 u117 117)⟩,⟨⟨(R u65 Z854 65),Z5346,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1820,(R Z5825 u109 109),Z1820,Z1820⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7333 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4791 u76 76) u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5465 u91 91) u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2053,(R Z6442 u116 116),Z2053,Z2053⟩,⟨Z3517,(R (R Z7592 u28 28) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z398 1),Z4939,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1353,(R Z5613 u117 117),Z1353,Z1353⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6857,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨(R Z4064 u91 91),(R Z7765 u28 28),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩,⟨⟨(R u7 Z719 7),Z5251,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,(R Z5748 u117 117),Z1712,Z1712⟩,⟨(R u126 Z2816 126),Z7009,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4372⟩,⟨⟨(R u84 Z906 84),Z5366,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1836,(R Z5864 u117 117),Z1836,Z1836⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7413 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R (R (R Z4592 u43 43) u107 107) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26329 ok26329)
