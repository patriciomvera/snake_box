import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s36917 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162443) (lf 8191291228506517274698) (lf 90117)) (node (lf 123708011454621) (lf 119857237147676) (lf 123708011454621) (lf 123708011454621)) (node (lf 97926090784102505085681668) (lf 134704671539270) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 55531981545509) (lf 8560081965106489327636) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1155211) (lf 3391859) (lf 1155211) (lf 1155211)) (node (lf 90068884532267570048622602) (lf 14630469716) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 113813212455107) (lf 747685501624123400) (lf 113813212455107) (lf 113813212455107)) (node (lf 136355080093896) (lf 972885281718435862) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1812127763) (lf 12482723851) (lf 1812127763) (lf 1812127763)) (node (lf 4362477613) (lf 8486529204579442917448) (lf 4362477613) (lf 4362477613)) (node (lf 5436448841) (lf 936857579513495560) (lf 5436448841) (lf 5436448841)) (node (lf 141303956054201) (lf 8560172043696106668064) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 18143888187405) (lf 1026940568519524363) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244511) (lf 909811794976522266) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101305051) (lf 828759097855049740) (lf 15101305051) (lf 15101305051)) (node (lf 3211543) (lf 972891879862042662) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 105564659515436) (lf 12013838499) (lf 12013838499)) (node (lf 47834058006599) (lf 747674506507681800) (lf 47834058006599) (lf 47834058006599)) (node (lf 9003074085041038983332) (lf 8191246162823429537812) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 6346382602072256233604) (lf 3441021) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1351106279510458380) (lf 125359358771296) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1495239061920055308) (lf 1044925280483049480) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7449927727) (lf 6272613645666841002010) (lf 7449927727) (lf 7449927727))) (node (node (lf 46731190542357) (lf 14630871130) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466515) (lf 81372115009544) (lf 1466515) (lf 1466515)) (node (lf 941365585509941392) (lf 5903624713299868942348) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007229) (lf 972870989006585892) (lf 2007229) (lf 2007229))) (node (node (lf 103914654638221) (lf 864776894657298456) (lf 103914654638221) (lf 103914654638221)) (node (lf 1581121) (lf 1103496268921569316) (lf 1581121) (lf 1581121)) (node (lf 123710025195727) (lf 6272568606372032331796) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178785) (lf 1044936280431722544) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483101701) (lf 3244383) (lf 2483101701) (lf 2483101701)) (node (lf 1026915284114751620) (lf 109963645616186) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 792714901499052040) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608413863) (lf 7231844335302459260950) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1433739) (lf 112159246352408) (lf 1433739) (lf 1433739)) (node (lf 6936768500368374268044) (lf 102261695610938) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886822541) (lf 882798990016725000) (lf 130305886822541) (lf 130305886822541)) (node (lf 958515) (lf 8560054946807259938842) (lf 958515) (lf 958515))) (node (node (lf 10671546515) (lf 1026922978950807610) (lf 10671546515) (lf 10671546515)) (node (lf 104465954029718) (lf 134705744510984) (lf 104465954029718) (lf 104465954029718)) (node (lf 1531287650685190164) (lf 6124994649384040972300) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 17249018081) (lf 972886382169604132) (lf 17249018081) (lf 17249018081))) (node (node (lf 4228112411) (lf 13422362648) (lf 4228112411) (lf 4228112411)) (node (lf 106115288670369) (lf 1103503965637296166) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025212065) (lf 6125039689778361270292) (lf 123710025212065) (lf 123710025212065)) (node (lf 3309867) (lf 909834889216999492) (lf 3309867) (lf 3309867)))) (node (node (node (lf 188423) (lf 3408231) (lf 188423) (lf 188423)) (node (lf 7046832167) (lf 112163608428616) (lf 7046832167) (lf 7046832167)) (node (lf 128107668906183) (lf 792716001010696200) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047274569) (lf 6494019608349008805910) (lf 7047274569) (lf 7047274569))) (node (node (lf 5435957257) (lf 1008892087498440732) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 9150503904843137646664) (lf 7449600047) (lf 7449600047)) (node (lf 7449731143) (lf 108863999754248) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 7305658338692754096160) (lf 1728691) (lf 1728691))) (node (node (lf 102815008792731) (lf 1035937874786959432) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911211163) (lf 1103472078591655956) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909840411) (lf 6272613637970259607564) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 909828290939273254) (lf 3178765) (lf 3178765))) (node (node (lf 53330676293663) (lf 109956934729752) (lf 53330676293663) (lf 53330676293663)) (node (lf 14161584323) (lf 1044931878828441648) (lf 14161584323) (lf 14161584323)) (node (lf 9445746397716005191840) (lf 972867689397911572) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3473729) (lf 1044957171689521246) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 155655) (lf 3293515) (lf 155655) (lf 155655)) (node (lf 1008911880453079196) (lf 10469851164) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 125907840311491) (lf 1103509466014089296) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134604255219358924836) (lf 1044936278552674324) (lf 13134604255219358924836) (lf 13134604255219358924836))) (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 6862972516324592599178) (lf 868436) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8043708269824413548682) (lf 891800691847462920) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13355992209000575549514) (lf 8191246163922941165590) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 10134659219) (lf 12886040640) (lf 10134659219) (lf 10134659219)) (node (lf 4362477585) (lf 9150620998433449492552) (lf 4362477585) (lf 4362477585)) (node (lf 5436416017) (lf 1071965570347876360) (lf 5436416017) (lf 5436416017)) (node (lf 1153058410180837560) (lf 972891879459389472) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1279039888305586188) (lf 1035951068658057312) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12953575611) (lf 792721503199559712) (lf 12953575611) (lf 12953575611)) (node (lf 15101304989) (lf 882806691430170636) (lf 15101304989) (lf 15101304989)) (node (lf 3326231) (lf 7453277332776530870314) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335431) (lf 3539285) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 119858310889516) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 882782497342062600) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273252903) (lf 8560199058696801173524) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 7527046286980775231620) (lf 3383707) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130304007577771) (lf 15301689444) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912724082829) (lf 101166210138120) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407076245678) (lf 7305631313796454940698) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 85771907383428) (lf 15436144742) (lf 85771907383428) (lf 85771907383428)) (node (lf 12416606375) (lf 134701180551176) (lf 12416606375) (lf 12416606375)) (node (lf 1728595) (lf 6493920523659648335884) (lf 1728595) (lf 1728595)) (node (lf 1153055660864929980) (lf 7305703376888051138596) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 6936696433977169445004) (lf 981870486713761816) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1441187619047604256) (lf 1103475378334548006) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101321375) (lf 7674521155976508391444) (lf 15101321375) (lf 15101321375)) (node (lf 3326241) (lf 972885283463266352) (lf 3326241) (lf 3326241)))) (node (node (node (lf 4630618117) (lf 3408225) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 123157785346106) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 891794094777597960) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143297191) (lf 8560009908611962896406) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695879) (lf 119856096296984) (lf 1695879) (lf 1695879)) (node (lf 8707709974640019669132) (lf 900825484362317888) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 1044928579017981960) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974899) (lf 936849887898239002) (lf 974899) (lf 974899))) (node (node (lf 18143619768329) (lf 105562176651328) (lf 18143619768329) (lf 18143619768329)) (node (lf 1531963) (lf 1103463281961631756) (lf 1531963) (lf 1531963)) (node (lf 52232641372183) (lf 7305586270103599759372) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195139) (lf 8781695104366632828964) (lf 3195139) (lf 3195139))) (node (node (lf 6375858207) (lf 14630469656) (lf 6375858207) (lf 6375858207)) (node (lf 7121298999747529801888) (lf 134702523875376) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 141302345490641) (lf 7231844334202947633172) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457325) (lf 936857586492899398) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1368199) (lf 3391851) (lf 1368199) (lf 1368199)) (node (lf 7046733833) (lf 123158724870216) (lf 7046733833) (lf 7046733833)) (node (lf 128107668971721) (lf 909809593067159560) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047258185) (lf 7231916392896497319958) (lf 7047258185) (lf 7047258185))) (node (node (lf 10805715085) (lf 11543863340) (lf 10805715085) (lf 10805715085)) (node (lf 16040468655) (lf 1026930672914825288) (lf 16040468655) (lf 16040468655)) (node (lf 14966989007) (lf 122058139484168) (lf 14966989007) (lf 14966989007)) (node (lf 958549) (lf 7305676353091263610912) (lf 958549) (lf 958549))) (node (node (lf 120409073885339) (lf 1035940073810214988) (lf 120409073885339) (lf 120409073885339)) (node (lf 855787295844155546) (lf 134704671129620) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12765696388194831515674) (lf 7305631306099873546252) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293453) (lf 1044936279760633894) (lf 3293453) (lf 3293453))) (node (node (lf 53330676293661) (lf 1026940568519524376) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235342531) (lf 134704134553680) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 828753600833699860) (lf 1859683) (lf 1859683)) (node (lf 3178821) (lf 7674737355146901635140) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548875) (lf 3457357) (lf 548875) (lf 548875)) (node (lf 1335331) (lf 864776897476165660) (lf 1335331) (lf 1335331)) (node (lf 125907840311429) (lf 134706148081774) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307766132933) (lf 7453367392674450538516) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 81000834017446539126980612) (lf 3473785) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 837765199679471754) (lf 15435874390) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 981897982089117834) (lf 1044923081459761160) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906676941) (lf 8560199059796312801302) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403111059) (lf 13690830859) (lf 10403111059) (lf 10403111059)) (node (lf 105564995961004) (lf 9150611993433217990732) (lf 105564995961004) (lf 105564995961004)) (node (lf 123709085573325) (lf 118761215098888) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007675) (lf 6494001601647080685604) (lf 1007675) (lf 1007675))) (node (node (lf 121506840682651) (lf 125351439925259) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953575583) (lf 1044923082332766240) (lf 12953575583) (lf 12953575583)) (node (lf 53332690034775) (lf 7305793435686459179020) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244315) (lf 7674737340853250474026) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597579) (lf 3490135) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 837764095804915756) (lf 1351717) (lf 1351717)) (node (lf 927851487757353094) (lf 118756651139080) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 65427854647335) (lf 1071975468502990868) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 385055) (lf 9060401163) (lf 385055) (lf 385055)) (node (lf 130303739125901) (lf 16643981418) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793849485) (lf 909818389160312840) (lf 121509793849485) (lf 121509793849485)) (node (lf 7047094321) (lf 6272640667264605274138) (lf 7047094321) (lf 7047094321))) (node (node (lf 10470203524) (lf 1106026) (lf 10470203524) (lf 10470203524)) (node (lf 12416508055) (lf 16443179016) (lf 12416508055) (lf 12416508055)) (node (lf 5839151171) (lf 7305577262904345001996) (lf 5839151171) (lf 5839151171)) (node (lf 17181819102) (lf 8560081973902582349860) (lf 17181819102) (lf 17181819102))) (node (node (lf 8117414155484147122316) (lf 11543085080) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691389105) (lf 101166210834470) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 6272586620770541846548) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 8560181059691454447664) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3539297) (lf 11074117765) (lf 11074117765)) (node (lf 11745419427) (lf 112163071557696) (lf 11745419427) (lf 11745419427)) (node (lf 12101532530700077023300) (lf 999880487445102600) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1071984270166769830) (lf 972867689532129302) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 7600842271574581133446) (lf 136348502523928) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719399) (lf 8486511185782886891584) (lf 3288719399) (lf 3288719399)) (node (lf 5436465227) (lf 909823886718533640) (lf 5436465227) (lf 5436465227)) (node (lf 811059) (lf 6125057710773940551712) (lf 811059) (lf 811059))) (node (node (lf 1269787) (lf 1116998270033264704) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909018) (lf 1103478675124649996) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 136904298930377) (lf 6272586616372495335436) (lf 136904298930377) (lf 136904298930377)) (node (lf 3350935) (lf 828759099599880230) (lf 3350935) (lf 3350935))) (node (node (lf 14966595743) (lf 868376) (lf 14966595743) (lf 14966595743)) (node (lf 9445602264933327044768) (lf 1103490772168654896) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 123709890961569) (lf 972865490374623252) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162431) (lf 1071965575314260038) (lf 3162431) (lf 3162431)))) (node (node (node (lf 4899086345) (lf 3285391) (lf 4899086345) (lf 4899086345)) (node (lf 1400875) (lf 136352864600136) (lf 1400875) (lf 1400875)) (node (lf 1044953874766045382) (lf 1044917583901540360) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 991337) (lf 891813891356016662) (lf 991337) (lf 991337))) (node (node (lf 14027071633) (lf 94567060373548) (lf 14027071633) (lf 14027071633)) (node (lf 12819226791) (lf 1008916274136924232) (lf 12819226791) (lf 12819226791)) (node (lf 16040714443) (lf 118760006991880) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 972874287273082912) (lf 8121147479) (lf 8121147479))) (node (node (lf 8043492070650799079562) (lf 5772050443) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12685107373) (lf 1103473178237517846) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066907) (lf 7305649320498383061004) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 972885282792177702) (lf 3244303) (lf 3244303))) (node (node (lf 87046200935750735069642768) (lf 94568469331996) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 42336097181763) (lf 134706147819630) (lf 42336097181763) (lf 42336097181763)) (node (lf 7181459523) (lf 8191102047635353419796) (lf 7181459523) (lf 7181459523)) (node (lf 3162439) (lf 8191291225207982391364) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3422871587) (lf 8412634117704157593628) (lf 3422871587) (lf 3422871587)) (node (lf 1026930679425286276) (lf 675616911396012040) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074085041039229124) (lf 8560172037099036901396) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 95118293049477) (lf 3219847) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741897609229) (lf 125358956118106) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 101166075904008) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 1044953870872936470) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 1106006) (lf 14161240211) (lf 14161240211)) (node (lf 105564995944592) (lf 1117018059967381604) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085556881) (lf 1044957166320730120) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105565) (lf 8560036937906308562980) (lf 2105565) (lf 2105565))) (node (node (lf 121506572230797) (lf 1117019160754192486) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325103) (lf 1103478676735262756) (lf 12819325103) (lf 12819325103)) (node (lf 105784551419033653416149022) (lf 8560181039900245147660) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375389) (lf 882806693846089776) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 7527172396562072010796) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035941177349128326) (lf 720657306387382280) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608643271) (lf 7674539171474529533974) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1302673) (lf 1138712) (lf 1302673) (lf 1302673)) (node (lf 103915728511117) (lf 8043681238323460374586) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724033677) (lf 1044926379994693640) (lf 114912724033677) (lf 114912724033677)) (node (lf 1657385142991847472) (lf 828755800259641370) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10256524826167014998022) (lf 16644104312) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12819161239) (lf 134704133701640) (lf 12819161239) (lf 12819161239)) (node (lf 119860928987282) (lf 8191020978444014092300) (lf 119860928987282) (lf 119860928987282)) (node (lf 15973728446) (lf 936849888569327652) (lf 15973728446) (lf 15973728446))) (node (node (lf 2214846487) (lf 94563771711512) (lf 2214846487) (lf 2214846487)) (node (lf 141300197744801) (lf 1103492970520854566) (lf 141300197744801) (lf 141300197744801)) (node (lf 1585320401457250336) (lf 7674539170375017906196) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162411) (lf 8560289146082511536176) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221798021) (lf 3457381) (lf 13221798021) (lf 13221798021)) (node (lf 3288653861) (lf 123158187999296) (lf 3288653861) (lf 3288653861)) (node (lf 119310502125765) (lf 720658405899026440) (lf 119310502125765) (lf 119310502125765)) (node (lf 66527500755045) (lf 7674593214670058078230) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288473613) (lf 10469212171) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 8043699260418551283784) (lf 4228243499) (lf 4228243499)) (node (lf 5302214727) (lf 1044931877552914440) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 8560027928508030550048) (lf 2007251) (lf 2007251))) (node (node (lf 85231410240267290920763402) (lf 1026930672914726919) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105016045559963) (lf 1103464382010146836) (lf 105016045559963) (lf 105016045559963)) (node (lf 16644776136) (lf 7453178237092054122508) (lf 16644776136) (lf 16644776136)) (node (lf 3211529) (lf 8560081975002093977638) (lf 3211529) (lf 3211529))) (node (node (lf 12819095703) (lf 900825483422728216) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 134704671359024) (lf 5033730115) (lf 5033730115)) (node (lf 141302345441441) (lf 6493992585651732906004) (lf 141302345441441) (lf 141302345441441)) (node (lf 3309887) (lf 999913478834339920) (lf 3309887) (lf 3309887)))) (node (node (node (lf 106507) (lf 3457393) (lf 106507) (lf 106507)) (node (lf 58827831894059) (lf 125358016593996) (lf 58827831894059) (lf 58827831894059)) (node (lf 99739700883462732043010058) (lf 101165404733448) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835915977) (lf 1044936278686892054) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1543675923) (lf 1026915282369413164) (lf 1543675923) (lf 1543675923)) (node (lf 3288719405) (lf 8412697192288196706376) (lf 3288719405) (lf 3288719405)) (node (lf 1712209) (lf 118760409694216) (lf 1712209) (lf 1712209)) (node (lf 1693419988264583272) (lf 1044936279357980704) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1286173) (lf 119855827861590) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 1103490770423824406) (lf 12684992669) (lf 12684992669)) (node (lf 999920078253867162) (lf 7453232280287582666764) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178773) (lf 972886382303821862) (lf 3178773) (lf 3178773))) (node (node (lf 123705863954589) (lf 105563585773596) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042054213) (lf 134704671522884) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007363) (lf 828759098391920660) (lf 15504007363) (lf 15504007363)) (node (lf 3293511) (lf 8781560015069509140550) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 999917878491463760) (lf 155653)) (node (lf 123708011454609) (lf 123155772080156) (lf 123708011454609) (lf 123708011454609)) (node (lf 97926681079912863791333380) (lf 1103509465343000646) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13134604255219359170628) (lf 882806691967041556) (lf 13134604255219359170628) (lf 13134604255219359170628))) (node (node (lf 1269899) (lf 3473779) (lf 1269899) (lf 1269899)) (node (lf 90068884532267569981440010) (lf 15033172052) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120410416455883) (lf 792721498568917000) (lf 120410416455883) (lf 120410416455883)) (node (lf 136355080077512) (lf 8560172038198548529174) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 3422740499) (lf 12483387450) (lf 3422740499) (lf 3422740499)) (node (lf 401453) (lf 1026930673317609544) (lf 401453) (lf 401453)) (node (lf 6510223437) (lf 118760543928328) (lf 6510223437) (lf 6510223437)) (node (lf 136904835801273) (lf 7674737335355692335136) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1279039888305635348) (lf 1026940571136852058) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 11732417495893935505438) (lf 909811795379175450) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832853197) (lf 7231916387398939181068) (lf 14832853197) (lf 14832853197)) (node (lf 3227927) (lf 999917875672891430) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597573) (lf 3424597) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 109962706092076) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 765688905285599240) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 8560181044298291658772) (lf 1892455) (lf 1892455))) (node (node (lf 7526974222789667537028) (lf 3473789) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1351106279510409228) (lf 126458870415456) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114912724082885) (lf 1071946878649925640) (lf 114912724082885) (lf 114912724082885)) (node (lf 61030076833839) (lf 6493974574551758274586) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10182728842672787832836) (lf 15033491552) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12550824099) (lf 82471224000520) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229322190992) (lf 6051198665889813790732) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1941725) (lf 828759099465662500) (lf 1941725) (lf 1941725))) (node (node (lf 121506840682637) (lf 918820090991050776) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356162593) (lf 134704671260708) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321435) (lf 6493929535256949604372) (lf 15101321435) (lf 15101321435)) (node (lf 3211553) (lf 7305766433879904206896) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630585349) (lf 3277151) (lf 4630585349) (lf 4630585349)) (node (lf 125355399856260) (lf 112162668904506) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729796874311) (lf 101165002031112) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143526599) (lf 7305631311597431685142) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695883) (lf 9060384792) (lf 1695883) (lf 1695883)) (node (lf 8707709976289488486564) (lf 981886980462428218) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132676) (lf 891806189405683720) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1007735) (lf 8781415875692177211418) (lf 1007735) (lf 1007735))) (node (node (lf 86871553228934) (lf 102263910383674) (lf 86871553228934) (lf 86871553228934)) (node (lf 104465551376534) (lf 127551604064264) (lf 104465551376534) (lf 104465551376534)) (node (lf 52232641470535) (lf 6272568601973985820684) (lf 52232641470535) (lf 52232641470535)) (node (lf 17249018049) (lf 8560181053094384680996) (lf 17249018049) (lf 17249018049))) (node (node (lf 6375596059) (lf 13690830872) (lf 6375596059) (lf 6375596059)) (node (lf 141300197695665) (lf 1103509463195516966) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025179345) (lf 6272613642368306118676) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375405) (lf 936856486981271620) (lf 3375405) (lf 3375405)))) (node (node (node (lf 319495) (lf 3424615) (lf 319495) (lf 319495)) (node (lf 7046750217) (lf 13422461000) (lf 7046750217) (lf 7046750217)) (node (lf 119311039013061) (lf 101165136265224) (lf 119311039013061) (lf 119311039013061)) (node (lf 860263) (lf 7305676347593705472022) (lf 860263) (lf 860263))) (node (node (lf 3288604689) (lf 1035913685531148316) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 109956934828104) (lf 11879702699) (lf 11879702699)) (node (lf 7449862223) (lf 111063023042568) (lf 7449862223) (lf 7449862223)) (node (lf 134155586912434) (lf 7674593220167616217120) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 120407194837147) (lf 109960223342664) (lf 120407194837147) (lf 120407194837147)) (node (lf 102816351084699) (lf 1103473178103300116) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765696389844703002698) (lf 6493974566855176880140) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195149) (lf 936849888703545382) (lf 3195149) (lf 3195149))) (node (node (lf 35736342732825) (lf 981896874993221656) (lf 35736342732825) (lf 35736342732825)) (node (lf 15235326147) (lf 1103512762401538096) (lf 15235326147) (lf 15235326147)) (node (lf 9445746397716005126304) (lf 8191093040436098662420) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3506497) (lf 1071984267011932264) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548871) (lf 3342667) (lf 548871) (lf 548871)) (node (lf 8265006124671624773776) (lf 136349911810076) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125907840344261) (lf 1103512764549021776) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108474425541) (lf 7305766418486741418004) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 42334217805837) (lf 3408249) (lf 42334217805837) (lf 42334217805837)) (node (lf 783720904639398026) (lf 16643981396) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 927853687049044106) (lf 936836688792256520) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13355992209000575549482) (lf 8560181045397803286550) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 10403094675) (lf 13422362631) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783085) (lf 1117002666804592712) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510223377) (lf 936859778536783880) (lf 6510223377) (lf 6510223377)) (node (lf 9445854496202495295672) (lf 8560226086891635212320) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 88521223397525) (lf 1035951068926492768) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953575611) (lf 134702523744288) (lf 12953575611) (lf 12953575611)) (node (lf 14832738461) (lf 891813890684928012) (lf 14832738461) (lf 14832738461)) (node (lf 3424537) (lf 972874287944171562) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597575) (lf 3359063) (lf 1597575) (lf 1597575)) (node (lf 12013887651) (lf 123156845821996) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768226848774) (lf 891789696731021320) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029808365639) (lf 972891878654083092) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 253969) (lf 9059893259) (lf 253969) (lf 253969)) (node (lf 103915460059301) (lf 136354743648356) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793849541) (lf 855775192826560520) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449944145) (lf 7674566195271317061658) (lf 7449944145) (lf 7449944145))) (node (node (lf 10470203538) (lf 15435874315) (lf 10470203538) (lf 10470203538)) (node (lf 12416606359) (lf 134701314785288) (lf 12416606359) (lf 12416606359)) (node (lf 5839167571) (lf 828743704692031500) (lf 5839167571) (lf 5839167571)) (node (lf 17248936159) (lf 7453277329477995986980) (lf 17248936159) (lf 17248936159))) (node (node (lf 8117288054694580748428) (lf 1026906483658555416) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 175926222913568) (lf 1103478676869480486) (lf 175926222913568) (lf 175926222913568)) (node (lf 14967070927) (lf 972859992816402452) (lf 14967070927) (lf 14967070927)) (node (lf 3211559) (lf 8191237171017337569328) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483200005) (lf 3440993) (lf 2483200005) (lf 2483200005)) (node (lf 3154436131) (lf 12483117114) (lf 3154436131) (lf 3154436131)) (node (lf 44535120437257) (lf 909808493555515400) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071984270166999238) (lf 6272631657866327261206) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1433759) (lf 123154362794008) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488437388) (lf 8265042170506912530496) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854107422429315212) (lf 101166881308680) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1007715) (lf 1044936278955327514) (lf 1007715) (lf 1007715))) (node (node (lf 18143619751945) (lf 105562176667712) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576115755) (lf 666609718919331852) (lf 34638576115755) (lf 34638576115755)) (node (lf 65426780905495) (lf 7453160222693544607756) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227907) (lf 828755801064947750) (lf 3227907) (lf 3227907))) (node (node (lf 10805829787) (lf 15033171992) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933595545776) (lf 101166881923120) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123710025113761) (lf 7305631310497920057364) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522861) (lf 118760544862278) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1630343) (lf 3441003) (lf 1630343) (lf 1630343)) (node (lf 7046832137) (lf 125357748158536) (lf 7046832137) (lf 7046832137)) (node (lf 972891882211819716) (lf 936831191234035720) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 860261) (lf 7674638250666331865110) (lf 860261) (lf 860261))) (node (node (lf 11879456909) (lf 837764098019508268) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 109958277005384) (lf 11745452199) (lf 11745452199)) (node (lf 16040730831) (lf 127555697704968) (lf 16040730831) (lf 16040730831)) (node (lf 2040053) (lf 972870988738150432) (lf 2040053) (lf 2040053))) (node (node (lf 102815008776339) (lf 112157300195339) (lf 102815008776339) (lf 102815008776339)) (node (lf 846779546229620890) (lf 1103509461987557396) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610379350227) (lf 7674566187574735667212) (lf 122610379350227) (lf 122610379350227)) (node (lf 3326221) (lf 1071957877524906022) (lf 3326221) (lf 3326221))) (node (node (lf 53330676293657) (lf 1035947767908483096) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161633475) (lf 16443441336) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 7305658332095684329492) (lf 6913040483) (lf 6913040483)) (node (lf 3195205) (lf 972886384317087812) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286739) (lf 3490125) (lf 286739) (lf 286739)) (node (lf 2617548835) (lf 900805693153017884) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878649893058) (lf 1103509466953613406) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 130307766132901) (lf 7674728321559367811092) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 95118293082253) (lf 3506553) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 868438) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 747687700647411720) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 972891878788300822) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013723795) (lf 1106004) (lf 12013723795) (lf 12013723795)) (node (lf 97318457409680) (lf 136347495612500) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085573321) (lf 1044949469739221000) (lf 123709085573321) (lf 123709085573321)) (node (lf 25502367860) (lf 828753601907441700) (lf 25502367860) (lf 25502367860))) (node (node (lf 86322065875085) (lf 125353654567012) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325103) (lf 1103509462792863776) (lf 12819325103) (lf 12819325103)) (node (lf 53332690034767) (lf 7453376395475658784780) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277083) (lf 972886382572257322) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 3020202019) (lf 8265006130714777223212) (lf 3020202019) (lf 3020202019)) (node (lf 8486430125394151096454) (lf 1044912086343319560) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563847118798918) (lf 8560289130689348747284) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81605370723245044590002182) (lf 85770966892568) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915728511141) (lf 864793390150582330) (lf 103915728511141) (lf 103915728511141)) (node (lf 130305886871693) (lf 936839987327189000) (lf 130305886871693) (lf 130305886871693)) (node (lf 202317522337872) (lf 828753601236353050) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 1237015) (lf 868363) (lf 1237015) (lf 1237015)) (node (lf 12819259559) (lf 134703328296968) (lf 12819259559) (lf 12819259559)) (node (lf 5839151123) (lf 7453151215494289850380) (lf 5839151123) (lf 5839151123)) (node (lf 17181819070) (lf 8781442902787499622436) (lf 17181819070) (lf 17181819070))) (node (node (lf 8117414157133615890572) (lf 864785690750451736) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115691389089) (lf 1103486373450989606) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332689952801) (lf 828747003763834900) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326247) (lf 972891880533131312) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221601413) (lf 3375461) (lf 13221601413) (lf 13221601413)) (node (lf 15503515811) (lf 12885590080) (lf 15503515811) (lf 15503515811)) (node (lf 12101532530700077023240) (lf 1044916484389896200) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 1071983720075411622) (lf 8560027923010472411158) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1187857) (lf 774704906874748956) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 1008911876761583680) (lf 4228259887) (lf 4228259887)) (node (lf 5436465223) (lf 936845484885409800) (lf 5436465223) (lf 5436465223)) (node (lf 679987) (lf 6493992592248802672672) (lf 679987) (lf 679987))) (node (node (lf 50031738724379) (lf 109956800512007) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104751532957843482) (lf 792710508485935116) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 136354476007624) (lf 828747003226963980) (lf 136354476007624) (lf 136354476007624)) (node (lf 3482023) (lf 7305703377987562766374) (lf 3482023) (lf 3482023))) (node (node (lf 10671579287) (lf 16643981336) (lf 10671579287) (lf 10671579287)) (node (lf 9445602263833815416992) (lf 891809491497566256) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 123709890896033) (lf 8560009907512451268628) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211583) (lf 936859785516154954) (lf 3211583) (lf 3211583)))) (node (node (node (lf 4899151881) (lf 3375473) (lf 4899151881) (lf 4899151881)) (node (lf 32438747504683) (lf 13690896460) (lf 32438747504683) (lf 32438747504683)) (node (lf 1044953874766045380) (lf 720660604922314760) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 860233) (lf 909828289865531414) (lf 860233) (lf 860233))) (node (node (lf 14027202705) (lf 94567060389932) (lf 14027202705) (lf 14027202705)) (node (lf 16040452263) (lf 1026930672914841672) (lf 16040452263) (lf 16040452263)) (node (lf 14966972615) (lf 891820483057057800) (lf 14966972615) (lf 14966972615)) (node (lf 7986798679) (lf 8560081971703559094304) (lf 7986798679) (lf 7986798679))) (node (node (lf 8043618172539944263818) (lf 123154362794068) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685107357) (lf 1103478675795738646) (lf 12685107357) (lf 12685107357)) (node (lf 122610245001371) (lf 972867688861040652) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 8191237165519779430438) (lf 3260687) (lf 3260687))) (node (node (lf 87046201075363972919820304) (lf 7084324429206577840156) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 55530505150531) (lf 1103496270666399806) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504023779) (lf 8560036929110215540756) (lf 15504023779) (lf 15504023779)) (node (lf 3211591) (lf 8560226106682844512324) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3260753) (lf 1106053) (lf 1106053)) (node (lf 6644097059) (lf 8412697168098940895260) (lf 6644097059) (lf 6644097059)) (node (lf 1026932878448541828) (lf 693631310173929480) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074085041039229092) (lf 7453376399873705295892) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 112710479093893) (lf 3375485) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055082509) (lf 126458467762266) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 882795691481792520) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960551) (lf 1071975468637208598) (lf 7449960551) (lf 7449960551))) (node (node (lf 7748434236364146507923) (lf 704523) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 134699569741832) (lf 1466419) (lf 1466419)) (node (lf 123709085524113) (lf 1071984262045827080) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105533) (lf 8781397866791225835556) (lf 2105533) (lf 2105533))) (node (node (lf 88521223348365) (lf 136348770959466) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819325087) (lf 792723702625468452) (lf 12819325087) (lf 12819325087)) (node (lf 12913153249393756454942) (lf 8781559983183671934988) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3440925) (lf 891813893100847152) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3490139) (lf 1089541) (lf 1089541)) (node (lf 125905692565637) (lf 900814489246040108) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 738671705165299720) (lf 1646665) (lf 1646665)) (node (lf 128108608643239) (lf 6125039690877872898070) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1433745) (lf 102263641554968) (lf 1433745) (lf 1433745)) (node (lf 130304007577741) (lf 8412616119798322495546) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301325) (lf 1071947978161569800) (lf 121510062301325) (lf 121510062301325)) (node (lf 202317119488048) (lf 7010528444612839030810) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 84023517438318590189256710) (lf 16643981323) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 104465954128038) (lf 16443441160) (lf 104465954128038) (lf 104465954128038)) (node (lf 1531287650685304900) (lf 8559955859918876213260) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2105593) (lf 1044936279626416164) (lf 2105593) (lf 2105593))) (node (node (lf 4228128799) (lf 1008900880973791256) (lf 4228128799) (lf 4228128799)) (node (lf 106115557171377) (lf 1103496269055787046) (lf 106115557171377) (lf 106115557171377)) (node (lf 193520556703776) (lf 972862191839690772) (lf 193520556703776) (lf 193520556703776)) (node (lf 3195179) (lf 8781695110963702595632) (lf 3195179) (lf 3195179)))) (node (node (node (lf 882795696851353733) (lf 3506533) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 2617548809) (lf 125357211287616) (lf 2617548809) (lf 2617548809)) (node (lf 128106595147973) (lf 738672804676943880) (lf 128106595147973) (lf 128106595147973)) (node (lf 57731273498697) (lf 972868789043773462) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5435957261) (lf 10470121500) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 8412634141893413404744) (lf 7449468971) (lf 7449468971)) (node (lf 6375989323) (lf 1071953475719790600) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 6494001599448057430048) (lf 2007219) (lf 2007219))) (node (node (lf 85232590831888008332066826) (lf 1026930675263766600) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 103916399583387) (lf 693635714730115092) (lf 103916399583387) (lf 103916399583387)) (node (lf 136354476007624) (lf 7674539165976971395084) (lf 136354476007624) (lf 136354476007624)) (node (lf 3227913) (lf 855785095410728998) (lf 3227913) (lf 3227913))) (node (node (lf 14966579351) (lf 981890277923356696) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 118759067967536) (lf 5033746499) (lf 5033746499)) (node (lf 141302345375905) (lf 828752501322055700) (lf 141302345375905) (lf 141302345375905)) (node (lf 3350935) (lf 1044949475108126800) (lf 3350935) (lf 3350935)))) (node (node (node (lf 221195) (lf 3482023) (lf 221195) (lf 221195)) (node (lf 58827831861283) (lf 126457528238156) (lf 58827831861283) (lf 58827831861283)) (node (lf 99740291179273090748661770) (lf 891797393312530440) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835899593) (lf 7305793441184017317910) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1812111379) (lf 1035922481624170540) (lf 1812111379) (lf 1812111379)) (node (lf 4362477615) (lf 981894677043822664) (lf 4362477615) (lf 4362477615)) (node (lf 5436465229) (lf 999906875724562440) (lf 5436465229) (lf 5436465229)) (node (lf 206716307161204) (lf 7305766425083811184672) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 18143888236565) (lf 123154362794070) (lf 18143888236565) (lf 18143888236565)) (node (lf 864795044787617948) (lf 1103496267982045206) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 999920078253801626) (lf 828755799320117260) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195157) (lf 8560181054193896308774) (lf 3195157) (lf 3195157))) (node (node (lf 123708011454623) (lf 109961632350236) (lf 123708011454623) (lf 123708011454623)) (node (lf 55531042086981) (lf 1103509465208782916) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 7305703368091958116372) (lf 15504007331) (lf 15504007331)) (node (lf 3342663) (lf 972891882009526342) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 1044953874765250640) (lf 286725)) (node (lf 864779649745649808) (lf 125354795368476) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 112713432342723) (lf 1044943973456347206) (lf 112713432342723) (lf 112713432342723)) (node (lf 13134604255219359170596) (lf 891813891221798932) (lf 13134604255219359170596) (lf 13134604255219359170596))) (node (node (lf 1400971) (lf 3506547) (lf 1400971) (lf 1400971)) (node (lf 102816082665643) (lf 15301640276) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410282221763) (lf 101165807435784) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030076604459) (lf 7674737329858134196246) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5570224147) (lf 12886007872) (lf 5570224147) (lf 5570224147)) (node (lf 4362477613) (lf 9150611991234194735176) (lf 4362477613) (lf 4362477613)) (node (lf 5436448785) (lf 999907975236206600) (lf 5436448785) (lf 5436448785)) (node (lf 1153058410180968664) (lf 972886381901168672) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 1279039888305635340) (lf 119853881704459) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1432179870104141854) (lf 1103472079396962336) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 14832853149) (lf 7305703363693911605260) (lf 14832853149) (lf 14832853149)) (node (lf 3277079) (lf 1044953871946678310) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1138823) (lf 3473749) (lf 1138823) (lf 1138823)) (node (lf 11476983971) (lf 11543412780) (lf 11476983971) (lf 11476983971)) (node (lf 56630687883331) (lf 792710503452475400) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029942616135) (lf 7674755343157132083220) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7527046280383705464964) (lf 3506557) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 15033253984) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301387) (lf 765703198936973320) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040911055) (lf 828750302701420570) (lf 16040911055) (lf 16040911055))) (node (node (lf 83418980732527781374738436) (lf 15033524320) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12550824083) (lf 134700240912392) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322158224) (lf 6124985642184786214924) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1941693) (lf 7010555471708161441828) (lf 1941693) (lf 1941693))) (node (node (lf 103914386137229) (lf 85767544340504) (lf 103914386137229) (lf 103914386137229)) (node (lf 175926223028272) (lf 1103509463061299236) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025195679) (lf 828744804740546580) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244321) (lf 7305793455477668479024) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 1026915284114751620) (lf 12482936890) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453641) (lf 855765297221763080) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143526567) (lf 7674566193072293806102) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302663) (lf 5637341195) (lf 1302663) (lf 1302663)) (node (lf 8707655931444491223180) (lf 7527172407557188288576) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8117504253868195217548) (lf 118758664650760) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974947) (lf 828759098794573850) (lf 974947) (lf 974947))) (node (node (lf 18143619768341) (lf 1116994971498381370) (lf 18143619768341) (lf 18143619768341)) (node (lf 16711688377) (lf 134706147213320) (lf 16711688377) (lf 16711688377)) (node (lf 47834326425623) (lf 6493929530858903093260) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248821441) (lf 972891879727824932) (lf 17248821441) (lf 17248821441))) (node (node (lf 4228112407) (lf 688152) (lf 4228112407) (lf 4228112407)) (node (lf 141300197695649) (lf 1103512761730449446) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345490649) (lf 6493974571253223391252) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391789) (lf 118760410644548) (lf 3391789) (lf 3391789)))) (node (node (node (lf 581639) (lf 3457383) (lf 581639) (lf 581639)) (node (lf 3288637449) (lf 13422477384) (lf 3288637449) (lf 3288637449)) (node (lf 128107132035269) (lf 882787994900283400) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274569) (lf 972870988067061782) (lf 7047274569) (lf 7047274569))) (node (node (lf 5436088337) (lf 11543830572) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 981894675970031688) (lf 11879702695) (lf 11879702695)) (node (lf 14027448523) (lf 114361557975048) (lf 14027448523) (lf 14027448523)) (node (lf 991349) (lf 972868789714862112) (lf 991349) (lf 991349))) (node (node (lf 102814874558611) (lf 1117002668079775816) (lf 102814874558611) (lf 102814874558611)) (node (lf 855787295844221098) (lf 134702523645972) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12765696389844703002650) (lf 828750301761896460) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3244301) (lf 118759605190694) (lf 3244301) (lf 3244301))) (node (node (lf 53328528777241) (lf 119852807913496) (lf 53328528777241) (lf 53328528777241)) (node (lf 13624729795) (lf 134703329247300) (lf 13624729795) (lf 13624729795)) (node (lf 9445746397715736690848) (lf 8560027921910960783380) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3522881) (lf 8191237178713918963774) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155659) (lf 3375437) (lf 155659) (lf 155659)) (node (lf 1008911880453079184) (lf 7379562406379015110684) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 112713432342661) (lf 134705074339934) (lf 112713432342661) (lf 112713432342661)) (node (lf 128108474425509) (lf 8560145015501272629268) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 80999653353768227677749252) (lf 3424633) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837765199746654346) (lf 14630469718) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 981897982156300426) (lf 118757993480200) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 13355992209000575352874) (lf 7674755344256643710998) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 12013707411) (lf 13422878792) (lf 12013707411) (lf 12013707411)) (node (lf 106114751766673) (lf 1117004865827668044) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553310987325458780586000) (lf 118760812396552) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007723) (lf 999917875270238240) (lf 1007723) (lf 1007723))) (node (node (lf 88521223397517) (lf 123152416636939) (lf 88521223397517) (lf 88521223397517)) (node (lf 1581247) (lf 101165808181280) (lf 1581247) (lf 1581247)) (node (lf 1008927827197264028) (lf 909828289194442764) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3162395) (lf 909828291207708714) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1204363) (lf 3408215) (lf 1204363) (lf 1204363)) (node (lf 15235113123) (lf 11543593004) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 909804095508938760) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 56631493189671) (lf 8560226080294565445652) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 385041) (lf 94567060045835) (lf 385041) (lf 385041)) (node (lf 95119232770189) (lf 15435907174) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871749) (lf 882796790993436680) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449944113) (lf 972865490777276442) (lf 7449944113) (lf 7449944113))) (node (node (lf 10000416900) (lf 15436177510) (lf 10000416900) (lf 10000416900)) (node (lf 12819308711) (lf 134701583253512) (lf 12819308711) (lf 12819308711)) (node (lf 6107603027) (lf 7010429357724455305228) (lf 6107603027) (lf 6107603027)) (node (lf 17248805055) (lf 7674638258362913259556) (lf 17248805055) (lf 17248805055))) (node (node (lf 8117414157133615939732) (lf 1035913683047514136) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691421873) (lf 101166210785318) (lf 106115691421873) (lf 106115691421873)) (node (lf 14967070879) (lf 8559964871516177481748) (lf 14967070879) (lf 14967070879)) (node (lf 3227943) (lf 7674737344151785357360) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630683653) (lf 3490145) (lf 4630683653) (lf 4630683653)) (node (lf 6912532515) (lf 136351925076026) (lf 6912532515) (lf 6912532515)) (node (lf 57729259970569) (lf 936830091722391560) (lf 57729259970569) (lf 57729259970569)) (node (lf 1071984270166999206) (lf 6493992586751244533782) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1695903) (lf 125353386082328) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 8412616123096857378880) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 882802288551657480) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1007699) (lf 7674737332057157451802) (lf 1007699) (lf 1007699))) (node (node (lf 1261025489527685128) (lf 1008911878707740736) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 34638576050203) (lf 1103473177566429196) (lf 34638576050203) (lf 34638576050203)) (node (lf 12618104422856248672326) (lf 7674521151578461880332) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3260675) (lf 7305676356389798494246) (lf 3260675) (lf 3260675))) (node (node (lf 10805829783) (lf 15301640216) (lf 10805829783) (lf 10805829783)) (node (lf 9445602264933595545760) (lf 1103486374122078256) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141302345490593) (lf 7453205263087864905748) (lf 141302345490593) (lf 141302345490593)) (node (lf 3359035) (lf 999907981276201030) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1677795333) (lf 3457387) (lf 1677795333) (lf 1677795333)) (node (lf 1333122667527847944) (lf 126457259802696) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 1044949476249747652) (lf 118757322309640) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7047258185) (lf 972874286601994262) (lf 7047258185) (lf 7047258185))) (node (node (lf 14026940557) (lf 864785690750451723) (lf 14026940557) (lf 14026940557)) (node (lf 12819226795) (lf 1117002666804412488) (lf 12819226795) (lf 12819226795)) (node (lf 13893198023) (lf 130854232637448) (lf 13893198023) (lf 13893198023)) (node (lf 2007269) (lf 7231916398394055458848) (lf 2007269) (lf 2007269))) (node (node (lf 120409073868947) (lf 1117004867103031372) (lf 120409073868947) (lf 120409073868947)) (node (lf 855786745484361882) (lf 1103469879702585366) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610379350171) (lf 972865489837752332) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162383) (lf 7305793449980110340134) (lf 3162383) (lf 3162383))) (node (node (lf 53330676293649) (lf 1035951066443415576) (lf 53330676293649) (lf 53330676293649)) (node (lf 15235375299) (lf 14497022075) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 7674593213570546450452) (lf 7181475939) (lf 7181475939)) (node (lf 3227973) (lf 8560181070686570725444) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548883) (lf 3178833) (lf 548883) (lf 548883)) (node (lf 2885984291) (lf 8265042150715703230492) (lf 2885984291) (lf 2885984291)) (node (lf 918844288368394372) (lf 1103512766159634536) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108474179749) (lf 972885281584218132) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 112710479126669) (lf 3539321) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055131685) (lf 16643981398) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388921925) (lf 765702099425329160) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906480301) (lf 8560226081394077073430) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161207443) (lf 688139) (lf 14161207443) (lf 14161207443)) (node (lf 864788446912544912) (lf 1117018059967332436) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085556937) (lf 122060286967816) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105589) (lf 7305658340891777351716) (lf 2105589) (lf 2105589))) (node (node (lf 103914386186389) (lf 1117018060974129252) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819325087) (lf 1103473179177041956) (lf 12819325087) (lf 12819325087)) (node (lf 53332690001951) (lf 7674737324360576057356) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293467) (lf 8781541985277836836906) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 6778298403) (lf 8412580083304722071596) (lf 6778298403) (lf 6778298403)) (node (lf 1035937878814244998) (lf 675621309442588680) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108203214782563847118798886) (lf 7231817313704694988822) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1187979) (lf 85771235328024) (lf 1187979) (lf 1187979)) (node (lf 97318390243469) (lf 7527172404258653405242) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301381) (lf 118758396182536) (lf 121510062301381) (lf 121510062301381)) (node (lf 202317522337840) (lf 7305658335394219212826) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 47830433718291) (lf 1138794) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819259543) (lf 134703462531080) (lf 12819259543) (lf 12819259543)) (node (lf 14698569923) (lf 7674512144379207122956) (lf 14698569923) (lf 14698569923)) (node (lf 17181687998) (lf 882806693040783396) (lf 17181687998) (lf 17181687998))) (node (node (lf 1302559) (lf 918828887084204056) (lf 1302559) (lf 1302559)) (node (lf 106115691323553) (lf 1103489671985922086) (lf 106115691323553) (lf 106115691323553)) (node (lf 193520556818512) (lf 7231817312605183361044) (lf 193520556818512) (lf 193520556818512)) (node (lf 3375401) (lf 999917876343980080) (lf 3375401) (lf 3375401)))) (node (node (node (lf 11074183301) (lf 3391845) (lf 11074183301) (lf 11074183301)) (node (lf 15503581351) (lf 12885606464) (lf 15503581351) (lf 15503581351)) (node (lf 12101532530700077006856) (lf 1071938082556772360) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1908841) (lf 828753600967917590) (lf 1908841) (lf 1908841))) (node (node (lf 1140957193) (lf 774704907143184412) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 918844280784126024) (lf 7449485359) (lf 7449485359)) (node (lf 6376005711) (lf 118759067353096) (lf 6376005711) (lf 6376005711)) (node (lf 111830139851395718072385586) (lf 7305649331493499338784) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50031738740763) (lf 109956800512011) (lf 50031738740763) (lf 50031738740763)) (node (lf 11585104749883086422042) (lf 134702523580428) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15034163400) (lf 7231817308207136849932) (lf 15034163400) (lf 15034163400)) (node (lf 3514795) (lf 972874287675736102) (lf 3514795) (lf 3514795))) (node (node (lf 12819095707) (lf 981886979388424216) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 1103492971191943216) (lf 1597507) (lf 1597507)) (node (lf 141302345441489) (lf 6125057704176870785044) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244351) (lf 1044946176573243466) (lf 3244351) (lf 3244351)))) (node (node (node (lf 79791760533807327459983364) (lf 3408241) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58826892337187) (lf 119860458373196) (lf 58826892337187) (lf 58826892337187)) (node (lf 1663051) (lf 747682203089190920) (lf 1663051) (lf 1663051)) (node (lf 136904835916005) (lf 936849887629803542) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 936845490254913676) (lf 1008900883591462956) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16040583343) (lf 109958277021768) (lf 16040583343) (lf 16040583343)) (node (lf 16040714439) (lf 909834881834975240) (lf 16040714439) (lf 16040714439)) (node (lf 2039929) (lf 891813892027105312) (lf 2039929) (lf 2039929))) (node (node (lf 8043618171440365453450) (lf 7114227723) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559213) (lf 134702523662358) (lf 12953559213) (lf 12953559213)) (node (lf 120410684874907) (lf 828753600296828940) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293455) (lf 7453376409769309945894) (lf 3293455) (lf 3293455))) (node (node (lf 87046201075363972919787536) (lf 8264916049926136627228) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 46734412161093) (lf 1103490773510832196) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789635) (lf 6494019607249497178132) (lf 15369789635) (lf 15369789635)) (node (lf 3227975) (lf 999917877686157380) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 1138821) (lf 1138821)) (node (lf 11208532131) (lf 8486511165991677591580) (lf 11208532131) (lf 11208532131)) (node (lf 1026932878649892996) (lf 720652908340805640) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003056068993060733092) (lf 7674737328758622568468) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 112711552835717) (lf 3391869) (lf 112711552835717) (lf 112711552835717)) (node (lf 1351106279510458404) (lf 14630600794) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1495239061920104516) (lf 891802890870751240) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 7449960527) (lf 8560289131788860375062) (lf 7449960527) (lf 7449960527))) (node (node (lf 1220629) (lf 1138774) (lf 1220629) (lf 1220629)) (node (lf 1532083) (lf 81371712356360) (lf 1532083) (lf 1532083)) (node (lf 1008921229322191048) (lf 5534689831825006821388) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007277) (lf 6494019616045590200356) (lf 2007277) (lf 2007277))) (node (node (lf 103914654638229) (lf 774704900767711256) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564847) (lf 134702523777060) (lf 1564847) (lf 1564847)) (node (lf 12913153249393488019486) (lf 6051207677487115059220) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3490077) (lf 936849889374634032) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3162463) (lf 872488965) (lf 872488965)) (node (lf 94569074278532) (lf 8265042159511796252716) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453701) (lf 747678904554258440) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777095) (lf 6493974572352735019030) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695889) (lf 105562176487448) (lf 1695889) (lf 1695889)) (node (lf 103915460010125) (lf 900822187169611834) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323533) (lf 792726996127137800) (lf 130306155323533) (lf 130306155323533)) (node (lf 958563) (lf 7453250302382673575962) (lf 958563) (lf 958563))) (node (node (lf 10256777031044749778950) (lf 16644137080) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 104465954128022) (lf 14496522248) (lf 104465954128022) (lf 104465954128022)) (node (lf 1531287650685304852) (lf 8781316788803793485836) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2105569) (lf 8560172045895129923620) (lf 2105569) (lf 2105569))) (node (node (lf 6375612447) (lf 12482723864) (lf 6375612447) (lf 6375612447)) (node (lf 106115557171361) (lf 134704671277094) (lf 106115557171361) (lf 106115557171361)) (node (lf 123710025212121) (lf 8559982885914686996500) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244331) (lf 1044939579503476798) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1105927) (lf 3539301) (lf 1105927) (lf 1105927)) (node (lf 7046750245) (lf 12885770304) (lf 7046750245) (lf 7046750245)) (node (lf 119311039013063) (lf 747680004065902600) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047274597) (lf 8191102048734865047574) (lf 7047274597) (lf 7047274597))) (node (node (lf 2214731785) (lf 837755301926486044) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 8486421118188385828936) (lf 4228243495) (lf 4228243495)) (node (lf 7449731147) (lf 104465953177608) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 828753601639006240) (lf 1859795) (lf 1859795))) (node (node (lf 85232590957989897477251082) (lf 1026930672914726923) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015911276715) (lf 1103469879568367636) (lf 105015911276715) (lf 105015911276715)) (node (lf 136354476007624) (lf 972862191302819852) (lf 136354476007624) (lf 136354476007624)) (node (lf 3260681) (lf 882806693175001126) (lf 3260681) (lf 3260681))) (node (node (lf 14966841503) (lf 1035933474257109016) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 1044931878425788464) (lf 13356277955) (lf 13356277955)) (node (lf 9445746397716005191888) (lf 7305649324896429572116) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3408193) (lf 122060287705182) (lf 3408193) (lf 3408193)))) (node (node (node (lf 352267) (lf 3539313) (lf 352267) (lf 352267)) (node (lf 90067113590792198824411146) (lf 13691076684) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99740291233317385855918090) (lf 118757590777864) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136355080093924) (lf 7453367393773962166294) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 3422724115) (lf 1116987274916986924) (lf 3422724115) (lf 3422724115)) (node (lf 401455) (lf 9150566955237920948296) (lf 401455) (lf 401455)) (node (lf 5436465225) (lf 1044942872669356040) (lf 5436465225) (lf 5436465225)) (node (lf 206716307144808) (lf 972881983854592032) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 18143888236557) (lf 125353386082390) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 134704671146006) (lf 1564735) (lf 1564735)) (node (lf 990912328639266970) (lf 7453250294686092181516) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227925) (lf 8781541983078813581350) (lf 3227925) (lf 3227925))) (node (node (lf 106113677893777) (lf 112160655638556) (lf 106113677893777) (lf 106113677893777)) (node (lf 46734412128261) (lf 1103512763743715396) (lf 46734412128261) (lf 46734412128261)) (node (lf 1035953273856082082) (lf 7674638249566820237332) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408201) (lf 8560226107782356140102) (lf 3408201) (lf 3408201)))))) (node (node (node (node (node (lf 548869) (lf 3260747) (lf 548869) (lf 548869)) (node (lf 1008894837821505680) (lf 126454307012636) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125907571876035) (lf 1103512763877933126) (lf 125907571876035) (lf 125907571876035)) (node (lf 107598678058756990325784612) (lf 936849887495585812) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1663115) (lf 3252619) (lf 1663115) (lf 1663115)) (node (lf 102815948431523) (lf 15435874388) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410416439491) (lf 882793492458504200) (lf 120410416439491) (lf 120410416439491)) (node (lf 58830516477995) (lf 972886381230080022) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 3422773267) (lf 12885426187) (lf 3422773267) (lf 3422773267)) (node (lf 532529) (lf 1035937872572366920) (lf 532529) (lf 532529)) (node (lf 6510223433) (lf 1044943972181000200) (lf 6510223433) (lf 6510223433)) (node (lf 1153058410180968632) (lf 8560181050895361425440) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1279038238836817932) (lf 1117012563684425818) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1432179320012783646) (lf 1103473178908606496) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 15101305037) (lf 972874285930905612) (lf 15101305037) (lf 15101305037)) (node (lf 3293463) (lf 8781695105466144456742) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204359) (lf 3490133) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 11543429164) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 101164465094664) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029942616103) (lf 972888580119150612) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7527046286980976582794) (lf 3539325) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 97318390292621) (lf 136354475212896) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323595) (lf 792724797103849480) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040911023) (lf 7231844337501482516506) (lf 16040911023) (lf 16040911023))) (node (node (lf 85771907383428) (lf 15301640203) (lf 85771907383428) (lf 85771907383428)) (node (lf 12819308723) (lf 82471626653704) (lf 12819308723) (lf 12819308723)) (node (lf 1008921229187940496) (lf 6272559594774731063308) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1810621) (lf 7231916400593078714404) (lf 1810621) (lf 1810621))) (node (node (lf 121506572181645) (lf 85767678558232) (lf 121506572181645) (lf 121506572181645)) (node (lf 175926223028256) (lf 1103512761596231716) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321423) (lf 7305586274501646270484) (lf 15101321423) (lf 15101321423)) (node (lf 3277089) (lf 7674728336952530599984) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483134469) (lf 3342687) (lf 2483134469) (lf 2483134469)) (node (lf 125355869642884) (lf 119859250413626) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729259986953) (lf 882786895388639240) (lf 57729259986953) (lf 57729259986953)) (node (lf 127008828350631) (lf 972865490508840982) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433735) (lf 9060401176) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486540) (lf 900825484228100160) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707800064226900869260) (lf 999892582073188360) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974931) (lf 891813891624452122) (lf 974931) (lf 974931))) (node (node (lf 13745439023113) (lf 900825487650652224) (lf 13745439023113) (lf 13745439023113)) (node (lf 16644571321) (lf 666609718516678668) (lf 16644571321) (lf 16644571321)) (node (lf 65427317907527) (lf 7231799293808627335180) (lf 65427317907527) (lf 65427317907527)) (node (lf 3162371) (lf 8560226089090658467876) (lf 3162371) (lf 3162371))) (node (node (lf 6375596055) (lf 704536) (lf 6375596055) (lf 6375596055)) (node (lf 141300197630113) (lf 1103478677137915946) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025179297) (lf 828750302298767380) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440941) (lf 909835988728627270) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1237127) (lf 3359083) (lf 1237127) (lf 1237127)) (node (lf 7046832165) (lf 119860189937736) (lf 7046832165) (lf 7046832165)) (node (lf 128107668906181) (lf 891795194289242120) (lf 128107668906181) (lf 128107668906181)) (node (lf 8121032805) (lf 828759098526138390) (lf 8121032805) (lf 8121032805))) (node (node (lf 5436219409) (lf 11543085067) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 1008916274136907848) (lf 12819243183) (lf 12819243183)) (node (lf 14027448519) (lf 14497021960) (lf 14027448519) (lf 14027448519)) (node (lf 958565) (lf 8560036935707285307424) (lf 958565) (lf 958565))) (node (node (lf 120407060603027) (lf 112159246434380) (lf 120407060603027) (lf 120407060603027)) (node (lf 855787295844221082) (lf 1103489670777962516) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 12765696389844702937114) (lf 7231844329804901122060) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3260685) (lf 999900283486847014) (lf 3260685) (lf 3260685))) (node (node (lf 53328528777233) (lf 119852807929880) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161600707) (lf 134703463465030) (lf 14161600707) (lf 14161600707)) (node (lf 9445746396616225063072) (lf 6494001592850987663380) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3547567) (lf 7453376426261984362564) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286731) (lf 3391821) (lf 286731) (lf 286731)) (node (lf 1008911880453062800) (lf 8486367050803601473564) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125907571875973) (lf 134705745428584) (lf 125907571875973) (lf 125907571875973)) (node (lf 125909316706469) (lf 7305793440084505690132) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81000833945388945089052676) (lf 3449251) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 837764100167843978) (lf 15033172054) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 981896882577490058) (lf 999887084514967560) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 13355992207350703931434) (lf 972888580253368342) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 14161191059) (lf 13422362635) (lf 14161191059) (lf 14161191059)) (node (lf 864788446912544912) (lf 8412697194487219961932) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912858317001) (lf 1044946171204288520) (lf 114912858317001) (lf 114912858317001)) (node (lf 1007707) (lf 1044953871544025120) (lf 1007707) (lf 1007707))) (node (node (lf 103914654638235) (lf 1117015861950873696) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953575599) (lf 134704671227936) (lf 12953575599) (lf 12953575599)) (node (lf 1826911) (lf 936849886958714892) (lf 1826911) (lf 1826911)) (node (lf 3195163) (lf 1044936280029069354) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335435) (lf 3424599) (lf 1335435) (lf 1335435)) (node (lf 8338730055520019054755) (lf 136350985551916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486189767) (lf 936825693675814920) (lf 127007486189767) (lf 127007486189767)) (node (lf 61029808136231) (lf 1044953870738718740) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647185) (lf 112159246352395) (lf 647185) (lf 647185)) (node (lf 130303739125925) (lf 136354877866086) (lf 130303739125925) (lf 130303739125925)) (node (lf 112713566560397) (lf 891803990382395400) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449747505) (lf 6493992588950267789338) (lf 7449747505) (lf 7449747505))) (node (node (lf 85771907383428) (lf 868359) (lf 85771907383428) (lf 85771907383428)) (node (lf 12819308695) (lf 134701985955848) (lf 12819308695) (lf 12819308695)) (node (lf 6107619411) (lf 7231790286609372577804) (lf 6107619411) (lf 6107619411)) (node (lf 16040845503) (lf 972874287541518372) (lf 16040845503) (lf 16040845503))) (node (node (lf 8117414157133615939724) (lf 85769020735512) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691421857) (lf 134702523793446) (lf 106115691421857) (lf 106115691421857)) (node (lf 1008928926708908190) (lf 6125012668180596998164) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260711) (lf 972886382974910512) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 109964048269376) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874249) (lf 118757188075528) (lf 57729796874249) (lf 57729796874249)) (node (lf 1044962122311188646) (lf 7674584207470803320854) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1695919) (lf 126452897726488) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 8412697187890150195264) (lf 3288719403) (lf 3288719403)) (node (lf 1695823) (lf 891809487940616200) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 972886381498515482) (lf 811091) (lf 811091))) (node (node (lf 1261025489527668744) (lf 1035933476740448320) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 11585104751532957909034) (lf 792710508083281932) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12618104422856248672278) (lf 8559964867118130970636) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3318163) (lf 8781415882289246978086) (lf 3318163) (lf 3318163))) (node (node (lf 12819112095) (lf 15435874328) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933595480224) (lf 1103489672657010736) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123709890961617) (lf 7674566191972782178324) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522875) (lf 1044943977549987910) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1677860873) (lf 3539307) (lf 1677860873) (lf 1677860873)) (node (lf 1333122667527831560) (lf 13422641224) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1044953874296258756) (lf 999881586956746760) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 8121032777) (lf 8191147084731138834454) (lf 8121032777) (lf 8121032777))) (node (node (lf 11879587985) (lf 900814492534374444) (lf 11879587985) (lf 11879587985)) (node (lf 16040452267) (lf 981894675970048072) (lf 16040452267) (lf 16040452267)) (node (lf 14966972619) (lf 891817184522125320) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 7305703374689027883040) (lf 8121147495) (lf 8121147495))) (node (node (lf 6862900449933387776138) (lf 9060401236) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953559227) (lf 1103472078725873686) (lf 12953559227) (lf 12953559227)) (node (lf 122610245066955) (lf 6493992581253686394892) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 7674728331454972461094) (lf 3211535) (lf 3211535))) (node (node (lf 87045020344130017658339344) (lf 123152416636952) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1613893) (lf 134705745166440) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 972868788909555732) (lf 7181492323) (lf 7181492323)) (node (lf 3342661) (lf 972891881875308612) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 548899) (lf 3211601) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 8412616103305648078876) (lf 2886000675) (lf 2886000675)) (node (lf 8412634141899923931268) (lf 666609712007053320) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307497435301) (lf 8191237155624174780436) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 112711552868493) (lf 3187075) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131661) (lf 123159932829786) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 792723697592205320) (lf 44535388921869) (lf 44535388921869)) (node (lf 130307430383788) (lf 999917874599149590) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 12013756563) (lf 1138772) (lf 12013756563) (lf 12013756563)) (node (lf 105564995960976) (lf 9150621013826612281444) (lf 105564995960976) (lf 105564995960976)) (node (lf 114912724066449) (lf 127557845188616) (lf 114912724066449) (lf 114912724066449)) (node (lf 2105581) (lf 972868789983297572) (lf 2105581) (lf 2105581))) (node (node (lf 103914386186381) (lf 1117018061242564708) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564859) (lf 792723702222815268) (lf 1564859) (lf 1564859)) (node (lf 52232909938767) (lf 972886380558991372) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326235) (lf 8781695107665167712298) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597603) (lf 3440987) (lf 1597603) (lf 1597603)) (node (lf 6778363941) (lf 9150449846254446313516) (lf 6778363941) (lf 6778363941)) (node (lf 1035941177416278150) (lf 693635708220506120) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407277777123) (lf 7305604289999667413014) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1187975) (lf 1105944) (lf 1187975) (lf 1187975)) (node (lf 130304007577765) (lf 900822185693216826) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323589) (lf 999890383049900040) (lf 130306155323589) (lf 130306155323589)) (node (lf 202317522141232) (lf 6494019610548032061466) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 47830836387863) (lf 16643981319) (lf 47830836387863) (lf 47830836387863)) (node (lf 12013854871) (lf 134703730999304) (lf 12013854871) (lf 12013854871)) (node (lf 14698569875) (lf 972858892767887372) (lf 14698569875) (lf 14698569875)) (node (lf 140753462083774) (lf 891813892295540772) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 2214846491) (lf 94563637493784) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744817) (lf 1103490771497566246) (lf 141300197744817) (lf 141300197744817)) (node (lf 193520556818464) (lf 7305604288900155785236) (lf 193520556818464) (lf 193520556818464)) (node (lf 3424553) (lf 1044953872617766960) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221666949) (lf 3424613) (lf 13221666949) (lf 13221666949)) (node (lf 1035923583015338118) (lf 119859653066816) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455614661) (lf 693636807732150280) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274597) (lf 7231871356900223533078) (lf 7047274597) (lf 7047274597))) (node (node (lf 2214731789) (lf 10470088732) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 918844280918343752) (lf 3154468903) (lf 3154468903)) (node (lf 7449747535) (lf 999895880608120840) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 972867690203217952) (lf 2007267) (lf 2007267))) (node (node (lf 50031738707987) (lf 1008916276754251848) (lf 50031738707987) (lf 50031738707987)) (node (lf 105016045559979) (lf 1103512759985618956) (lf 105016045559979) (lf 105016045559979)) (node (lf 16644833497) (lf 7305604284502109274124) (lf 16644833497) (lf 16644833497)) (node (lf 3178761) (lf 8191147093527231856678) (lf 3178761) (lf 3178761))) (node (node (lf 14966579355) (lf 1035930175722176536) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 1103496269726875696) (lf 4765294659) (lf 4765294659)) (node (lf 123709622460577) (lf 6272631656766815633428) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277119) (lf 118761215950928) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1138699) (lf 3441009) (lf 1138699) (lf 1138699)) (node (lf 58827831877675) (lf 123158993305676) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979623499) (lf 765696601867108360) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108608659657) (lf 118759605059606) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1204243) (lf 1026915282100977708) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 8265123239698251857992) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 936856480001851400) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988264583272) (lf 936849888300892192) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 8043618172539877081226) (lf 136348770959444) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559197) (lf 1103489670912180246) (lf 12953559197) (lf 12953559197)) (node (lf 999920078253867210) (lf 7305658327697637818380) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326223) (lf 7674737338654227218470) (lf 3326223) (lf 3326223))) (node (node (lf 106113677910173) (lf 102265050841116) (lf 106113677910173) (lf 106113677910173)) (node (lf 55530505183301) (lf 1103496271069052996) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789603) (lf 972870987932844052) (lf 15369789603) (lf 15369789603)) (node (lf 3260743) (lf 1044953873959944260) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 1008892085552283676) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 738667307118723080) (lf 1630279) (lf 1630279)) (node (lf 9003074083391570215076) (lf 972886381095862292) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112711552966797) (lf 3416479) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068262641749675245580) (lf 136354072559706) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1495239061920104460) (lf 118758261948424) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7449960495) (lf 6051252716781923729434) (lf 7449960495) (lf 7449960495))) (node (node (lf 15944596496389) (lf 14630469643) (lf 15944596496389) (lf 15944596496389)) (node (lf 1466531) (lf 134700106678280) (lf 1466531) (lf 1466531)) (node (lf 8265082710607389065360) (lf 5682263784414951669772) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007261) (lf 7010528450110397169700) (lf 2007261) (lf 2007261))) (node (node (lf 121506840682645) (lf 10469212184) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564831) (lf 1103490771363348516) (lf 1564831) (lf 1564831)) (node (lf 12913148743045081579550) (lf 6124994653782087483412) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522845) (lf 118759605272624) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3211615) (lf 1409359877) (lf 1409359877)) (node (lf 125355869642914) (lf 8412616112101741101100) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729259987013) (lf 765693303332175880) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777063) (lf 828750302432985110) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1302667) (lf 109960223064088) (lf 1302667) (lf 1302667)) (node (lf 130303739076749) (lf 9150485882748046737466) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 101166478606344) (lf 121509793800333) (lf 121509793800333)) (node (lf 958547) (lf 7674611231267590848538) (lf 958547) (lf 958547))) (node (node (lf 10256777031044682629126) (lf 918836587893719098) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101167016493206) (lf 127551201411080) (lf 101167016493206) (lf 101167016493206)) (node (lf 12544308434414017740820) (lf 6051207673089068548108) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2105537) (lf 7674737337554715590692) (lf 2105537) (lf 2105537))) (node (node (lf 2080595991) (lf 12885426200) (lf 2080595991) (lf 2080595991)) (node (lf 106115557105825) (lf 118758396878886) (lf 106115557105825) (lf 106115557105825)) (node (lf 123710025212113) (lf 6051252713483388846100) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260715) (lf 891820490707484740) (lf 3260715) (lf 3260715)))) (node (node (node (lf 73735) (lf 3359079) (lf 73735) (lf 73735)) (node (lf 3288653833) (lf 136352327729216) (lf 3288653833) (lf 3288653833)) (node (lf 128107132035271) (lf 765694402843820040) (lf 128107132035271) (lf 128107132035271)) (node (lf 8121032807) (lf 8560036930209727168534) (lf 8121032807) (lf 8121032807))) (node (node (lf 3288473609) (lf 900805696709787676) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 918844282260521032) (lf 7449468967) (lf 7449468967)) (node (lf 6375989319) (lf 107764488110088) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 7231871362397781671968) (lf 1859763) (lf 1859763))) (node (node (lf 85232590957989897410068490) (lf 1026930675532202056) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276699) (lf 720657312494387220) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 6051252709085342334988) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 891813892429758502) (lf 3326217) (lf 3326217))) (node (node (lf 1318945) (lf 105560230330392) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 1103509463866605616) (lf 13624713411) (lf 13624713411)) (node (lf 8302034753247350751392) (lf 7674584206371291693076) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3440961) (lf 127557845844072) (lf 3440961) (lf 3440961)))) (node (node (node (lf 614411) (lf 3359091) (lf 614411) (lf 614411)) (node (lf 90068884478223274941366282) (lf 136353133035596) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291233317385788735498) (lf 738678302235164680) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 128108541542600) (lf 7674728322658879438870) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5570207763) (lf 12483354682) (lf 5570207763) (lf 5570207763)) (node (lf 4362477615) (lf 8412724213885960978504) (lf 4362477615) (lf 4362477615)) (node (lf 6510223439) (lf 909835981346619400) (lf 6510223439) (lf 6510223439)) (node (lf 141303956185305) (lf 7305793446681575456800) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 15944730714125) (lf 136348502523990) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244527) (lf 1103509462121775126) (lf 35738356244527) (lf 35738356244527)) (node (lf 999919527894007962) (lf 972870987395973132) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162391) (lf 8781559997477323096102) (lf 3162391) (lf 3162391))) (node (node (lf 123705863938193) (lf 10469670940) (lf 123705863938193) (lf 123705863938193)) (node (lf 55530505150469) (lf 1103496271203270726) (lf 55530505150469) (lf 55530505150469)) (node (lf 1876069) (lf 972874286467776532) (lf 1876069) (lf 1876069)) (node (lf 3457353) (lf 1044953874094161990) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p36917 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd420d51958106075c8c6501d839a03423ebc21d04851eee3dd82828ee7021480e40b381661dcc43887d70709464e3b980b2a32303cc27380d0a31f14bc812518d81e6462e27480d0a313435c048518785d20c5a861c05f0166017c861518580fa438a8c1c7f10ead460602f807f0ea2459a8bfc87d0fce1f941d5517d892614828aec3db22b945ee02b8128a2f303cc86251778fe6200e44c8802a18b021417180d0891b021c24647f581de081a3b8c0b3218a04ea3b6c0b30eda1dc444b88870eae1fd403a8007084d12460438490a2eb01a417280d0a2e7112c28650f1838201ec8785171817a45be0678312a2db00f4048516b817a0c5a8b3c4d100be0f6c8b3516980be459e2228428a2cb175c29247778eee02ca8b1c05f029204ea8b0c0b922bf032c189515d8d0a11fa8adc75b10314566059877310e21f5c1c1515781661dcc43887d7070d44560a49114a2ab1db40595153869a0e1a8a8c1db0685220644f88810da9453e22e8524a29b0154093514b80be010c2268074a2930e8418b514790e21f5a3d7c0b30f5e07d28a2c0cb062d450e149830ea2830b9c19d50bb803202cc85d87488f8321143e0513f80ce050c89ec1d9067544ee0849136a273033c292513780ce076c0a1513587660d1a522c121148944be0338109225d1fb644387eca267087c163513180ce44be0e681428ff71f6c3fd512d87620c5a895c109025944a63ec88450f29435e86b80b2a24f0144156821f04791dbe3b780b2a17b0d3405990bd02b11dee01f805f01ba05ec03a877b024544961d88342a2470cb41e7512180be03540468075223f1d6c3b2511d820204e213ec34d04f9446e29785910ac9444e0659112a23301f413e511786020eaa44ec89f113a1c4a88ac05f01ba06e40f781390f061e92889c0b9062d43f607590fca2231c0c1a3510f81de0c5a886c81d0fb61daa218c06b09ce0f74218510b80aa04b2884c7c1108a1da2883c0eb056a0c3a882c0ef22070b9418b50df810203ac15a90dea20322343ef50ff93a22a240908a08a1fb0ad418946f98df243ee389888b113e22723aac755104d43e629385b6906b227c41a50f788be148287ac30707492236447888c8eeb1dd40594821913e2082879c201079d42b607490ac8ef71dec44c8758a1e3040487150ef89d60342876c27f0f7702cc85d87ba8f73225c3dc50eb842e18bc12747ad910e1eb2874c7a50eb7221c3ad50e780c204e2872c14903dd438e03080b3218a04fa3e6c8a90f99438607885d704191d8e44c8762a03f1b54389901f10fd437e02880a0a1bb22643dd50db84020f4a86cc1b702fa02cc04790d78eda225c3b047518ff602cc3a88776a1ab1dc405950d3816610a43b890d1910e1fd2867c3db0a9210b2866c0872197139406850c9a18a02ca863d0c301651e0e4438782a18b1e0c4438770a1871dcc8348138a15b02040cd90ac8eff225c3bf50af816642bc3ab479390e21e4a860c3b3040942fe0df81388f1f22643c747f1912e1fc285ec78f217722643b750b98f2621c440350b78f4207c23d7d0af0f4105ce04181728f0b1e1443887aea16b1dfc44b8756a1671e8c82cc8990ef5091e04282468f63021c82c474f8e9e1ec2434c89f10d142c63d880b30e9e1dd2123c2ed051908fe11f8021048d05de041811102ed42be44b876ca15b013c05048798d6a1d4e3a98878a15701ac1ee8434a153008c01b823c9137226c38950a7810605da113c22704521b8a846c3770b1642323aac7551125429604a84cc8307054c0c150a38dd214ac29e454d8de6108c2a6509d8e2616e484e889c8e131bac3a183450e11428682e8038a13f07ac2db509d913e212237dc6e50df5426e3cd8823911e208a84cc07318d9425e40f8833915220ca84ac54d103e20ae454882aa12700cc01a85fca123162c04a81ff035d423e11682ef051542360fe8095035d422e1bb872890970bac1454527911a223c425451d8a3a02f429350898e761c1a843c6e90a5614ea842c01f006a1052841c221043e0daa840c36706d6021410f82ed051541fe1c58366a0fb0434093503987ca40e283dc08709da0f9424850799a22110c681507786e20daa83ac0b9017a16ba3e8c8970fa141ce39f907186ea1ca2837c0bd019a081a836c06b086141ae3fb906990e21e12833c43320cb18e437150638186032401c50618dce182482fc71310ae223c450505d8442088c371505b80d613b4218505989de124282bc7030ab9415627b80d0a0a7043c29c50518b0e1322827c4e9209b07442d7504b806a04ba41ec897107941260848128841f161c2664209841e02e4104470b8aa21c2a823c6950e5141163758708a087172c820c4e90a4940fe077903d87820c5a81dc50d0fe2225c40a5039810e13b424450378bb6174c39450358b9216fc39445c183a2081410387450b821ca2818c08707be40c2819c4e700d6115c1ee8432a063128c2728488a05f1c4c1d2889d113e1f72816c6950db240ae2c5902986f21ca2813c58b0e51409638784772047158c810c7131066407e454889aa03b0bbc146501b844a0a2280cc70f08ee1a3242ac89f10a9405e14e90158e261f2443d88a2a027161c39450118e1e11dc2b4500f8a26146c068500d8dca1bc437d500b823205c2804c70f0b2214bc2b146f78dca1bda803c42308a1) (ReplayFast.packedGroup 6 0x15412152778ec61fca8c5c1d101e2462a835c0610a922264835813ea4eb011403080d724e204e4939c77f0ec149c60c0808ca4df0b4c1d18382a4db1bb4121515985a60e8c8ac526b81b212640248090a4d3036424c804921b1499e2c481b2a4cb010c22084292307460c03a4fa99f5e366e2208fa89b27366c3178d92a4c716042c38171003e028a930c2e924bf13ac354525d83a604440b7525b8d2a132a2f2c5712015177e2f287190bbd4826046920903e149660e290e6a4af036c024849b012149560b78173023215da929c04f025949460e683b50419493e2ec8728a49b03cc189524b8abe16ba924c6430dc5389e71381471d1d45168a2820487d30fa41f386e2a17b01f416c90bc8f7701f416c834d0f75491e2eb851ca48b0b9c1d89236a4870f8c20a5241878e0efc394523f89ce10ca8e6c2bb239948f61bc82c8a4770b9c07783b5061d48e62968562a46f03cc18b523588b610ca919c17d03dd48c626a8800a45f172c106522d8c2a1a0a8dec055237a21b2915c3bb0e5148a601e844b093601d4913d11f011d4896174830ea4470ba4189501d80ce4072910c3b5243f0b9c887521d85b6435290dc3b5062d48662eb9056a42f0d340e08158a42b0ec41738316a4270b9c0ee918ca0ab077482a521187ae109a907c059082946ae0ec8067235548360a1803520d9482e0f8808f24131d8c3d1520787c61062902c4f30871415617a9054a40713cc21b52018efa1d928ffd0e903e147f61ee91fb89e641b28fcc033025947de0f887a523eb1e0c09c51f38936023a8f8c4190d2241428f7c4e720d947b622d906ca3d718f421c51cb8c2a472a8f4c13b20d200628f3c6150e061a0a8f2c2bf057a1ca20d3c0ed034e12ec05151e387ba41b28f0c7030ab1477e2a4813ea16f200485b51dd8b8614928edc179025d47661ee8438a3af00a411e51d58c4610e28e9c34902b1474682e8244a39f0f5c21451cd897a0292162c7e50e250b0616287250581472e1ee845b0831472640a850ca38f068405051c5806609128e1c615083147061d091148dab20c436a51bf9066158a8dec033025d42fe3bf90bea3771d943c190e6a37303b425c80a4a36f0f7420c51b58f8209fa8d9c71323631f941d343e387c60f84371519180a20afc26080a4a313070c40051818e7641128b9c8a1109a16d28b6c0f10a3d204e40988a0a2d304240a1516388c210da8aec149217d45563818680a243013c89550f1a1ba1f4a875c0232095436603c9188a19f035c86c506780d6419a454c4d9230109f603e827c914f03848b948a580fe4572451c2dd21e1227e03290ea9133136c867477b81f61dea44bc079224104e60dc8138911f01ac8c848878372458a43dc4d322d121c603c916c90db015411e470b8dd61c2a03ac05f00e91a36386868c8d1f1c34347468b8e1a1a2a344c70d0d11159e38785668ac71c3c2b146078dce181a0acc07b02b1024603c809084ff01f413f415b80f6056a0afc07b02bd10a60328428811b01e4046447b80fe11ea213c065084d10b6032842c88570194215415d80f60572127c063049d04fe030813e8277018409d413d80c204f223cc07f08f111f603f847c811f01e404748638a0612722a0c6e90a8114fe374853e8a7b1ba429e428380fa0a0a23fc07f08fd0d3e388834e8ad31c3c2b445658e1e15921aac71106a90d4e388835286a31c441a846fd8dca1bf229dc6e90a750a0603e82808c131b9c30446038dce180a302c6e70c09215e4478862905f223c41747b7911e1eda3c5c88f0f15213e4478856901f227c40747c5913e1f123a5c8870e951df6443877c9003225c8aa4747912e1d1a3f3c89710011f963f387e48f9f1f9c3e747cb8fce1f2a3cfc7e70f3d2136427884c9077213c41d4831909e20c2413c84f104d204e42788128f3b213c3ce486790f621b2432c87b10c9204643d88108fff21ec3ff485990f621623a6c8a90e99217e4548866908f22a442f47db8fb6211a40ec7db10391fbe3ed87ee908721c442147a790e21e9a3a4c8990e911fae44c87ea8e27229c38948a1914a1c4a442c8a30e25220e45087128dab221436a487f91061b523a6c87f0da900663a680188e971d2c00c47498e9200623a3c747003146be1a681c105b20e0a85fc10100c242fa88dc70f2235423e042908e9097021442550898dd6422283ec05520f9410e07890428913021c24440a9810202a2052c0810149186e376861a8917021c245448f810e123a12bc06904ad0a46042829085130214144428b810a0a2a146c0850519406e042901a851f021414747058dd61c12219c06b0865028e04080a28143020405040a78102029a0a1c0670285186637686188c431bb4310461d8dda187230fc6ed0c3d1c1e3758706a017020c8054171810605c20b7c08302dd05d60418174886b01ac21a443780d610da82dc3e520b546b639e8728a3570bd487751a98d221ca28d3c4b90a411f2643d87c883570f143948691048106a60d587270351469634a82c2a3471a54261511d8382018c88e504f8b96413a8abc615082d165e2cb9156a343066c0278130908b07442e382068fb3171c104443980d610e21e8c8450fb10f261e8871b0791202e3ed880aa33f1d843c6c8970f19467603c80d90536011c046413981f2051409c519b859246660758316a32f)) (q (ReplayFast.packedGroup 6 0x338412d8f36a7ff01ac670825f1f354ff600d802904854b069d292c0a7f7032405b8524a7f301a4033838d06814d7e390935ea7ef1d743fb8445084e001c03a526f837649ba9fac6dd0dc208ba9f9c29105164fc618e93ef86e20d9a9eec1d30285467e06d81c302fe15848f9919f27b94fb62c281b2a7d71fb44025063a0c610ca9f4c4f508654f9e3209336a7cb3bcc12f8ee6a7c7033405e820ca7c312bc9efc3df09114f7607d817f02b54f6e16a80d921a94bfe2b890a68f2b0d3414b879502b2000c00992fe8f2b1e543c987c10ece09f4002808ca04f0dcc81352ff859e4bfa9ecc1bf020204fa9ebc3ed0dc54f562b99038a7a70b5c12753d180ae106a9e7c1c5027d4f3688086fca797080c28c85e2a7930de40d79267278f042c85353c589e20fb424553c3a55a4eaa9e0c88510ce1a229dfc86710714ef60a88350a5cb0dbc9724a05939a28140908a84a777235c9dcc12112254ede0348257005e03429dac88b10aa180a9d9c36f0e514ec637786f6a0e31d1483853af87f24eb62f68602a75716242f153a9871a4d9a879c7250e2e43ca9d3c1cf25f54e9633483f925994e8e3928723035e06b402780a48cef17cc33b441d8bda107434448139026218a9d0c69b0bde1a229cfc3790d2a027c16350918b0e146404a90910e4a13229cec407081e00e28cbc01f232d4e6e02980a8a73332a47ae84411ebd4e5e7a58f610d0a3daa9cac84f10ed266633189988e871d0c3835393913a1b3429e51f1810e0204018801d23e213129c8c121214519de33b8618a71f0df4399538d810e020c2c2857aa7174e2c6a684951a8d4e2e24b84991cfd4e2616b8800a70f162c0438081270e11a423384c4a70f030c05a8087010200c400e9387018602d404380810d224d2a9c3c525083213129c2d2fd0b6d4e0e28a85e6a703209c29d537f810200b400e8083025a06c29bec58b099136ce6e38db302fa34aa9bac58126e94dee0408085058e0b043499350a6e70ddc040808326e54de63729296a6ef17b43025375810e020c2d1857aa6b302149ac937502fa05fc6e15375a6b202040428d2702f635829b9c589040206ba9b8c4770ac54dbe296853ca6db236c45c8121122d4dae040802d003a020c09681a8a6d30074017823ca6cf1cfc39a53658c6e1b8a9b1c8850ea61aca9b0c37501020074042802f20e64d7e93682c8a6bb21e4442535b910a21643015359810202140418d511d4206046d8535790ce1a2a9aac2c726a7030405a8316a6a300740178242a54f4a9c345534f910a1d4c35b534d8e2222729a5c5250991447e01e8075223e21c23aac7550a79356e0c0817b1ab54d2606080b506254d1e3a98884a5774aec4415345a5a214ea365c6e50dee222c42a889d0d9618126b6c17f1ad94d0e175822504ad4d068a5933fa16a439a99ec2e5266d4cee02980a4845b08ac11686e2a67301f41678774a66f087412b5335a5aa0de405153338172148a998c06304261d1a91ac3dd24694cbe1e0830ea65b01fc26d8800a65709ac7b4532985ba072486a532781b2038c60e532581d60a9c052532383aa0d840b7532181de4c7e0e780d0895b161c2568728a63b03bc98dc1d101a14c66703844b1c054c5e27a8436a62b0b8c189531389ce1482988c2e3054a4c3e10f82889f470f041d98fa2a61b04040df80610ede435487187490f5a1094127530b8a5a1592984c059240d4c1e97d80d101060daa8c1c497092a34ba74dc305205d399635a8e318ea62242713d183084d37de7138df7028e3a6c3428e649bef37dc3428e30a60b03c40748d34a60700f424b808ea603158423c52ff852e02348849118a51306fc08081588017137434282db01b6125c04787610f721f9c23d847d0016005c944815505054bf642688a0a5f7021417680d0a06340c469952f981f2040468f52f7822e429a3b8c0610ee14bd602c92f38c2a090a978c05900714bbe39e8730a5db0b3c10a829504fd4bae270862508514b6627692d8a19306e4864813ca5d30aec18cc0eb01490c4618c80bb06214b9e1e6819f0e514b961c4831d06c94b8e2c5809f03654b86338866b15554b7e33186b4a5bb17ac3024847908e214a098c7430e5104ae098801f02554b6e3748884a5b30f94219441d8c06213c43544138826008c20e52d7910a1d4c35d52d581da0292969c053095e0f7c20a52d1904e2282967c3f90c054b3641088550c061b3c29d52cb8b06027c0b481b0a593226c42f868ca58f2214433868ea58b1b7430d861900b20f8420a52bf8b0a4afa961c79d11414b0642485b4a57f05a42bc52bd8bee00e241bc07b00fe4a2c29688372577208c29e52b983d616ea95bc5f70bea00e295ac68f25671b1437d52b18d321cc2957c3710e51440688083a6a55b07fc0fc80d0a5570c1415052a985ea1cd2953c86711094a961be83a6a543204c95052a3843e0a2a950c07f00f24a52948c07f00fa4a4294fc6e711094a7639a873306ca0bbc94dc4f70d514a66446886aa52f43ec37d52958a06127a949c07b00f207a40c252918bda1a3a947c7450e514a3627886a8a51714b42b4528980fe13744005287810203a40685285803e08f2846c58b211a0ddc0688081035d4a0e392872709854a062c1857ca4ff0f7422c906c90ff18d4432887ea4fb014c051527b891a12441ef820ea4f3) (q (ReplayFast.packedGroup 6 0x1a4420a49959fca49147d549578a421a443414949a8f2096c7a0488980d601a47bc462d9ff6113c7ff4103820601ac624862d1c3a113c7118e0f00d237ac21d91c304b637723a6c43b0c6300ac00d84148c5b01ac0818e210a8a170c70f454588764fea081c43b019202dc0818445088e15147178e2d23ba38ca2a2c103087615149fd8441088a384c31694691bbd18b6034825b1bd9151621d81030882111403485450c5a37b4a398e128c5b170c70a80692386255a2a2c0691be2385c8e1825b1bc5086e06480b70a4108660be91ba8207314421d81031176156c627410380d230f40338c351886032402e948f187206e462785c3189a383c4a484d3088610f407287030206108c2a2854b0432181c10d807900fe01ec60b8c4b186e15cc9f0460780d230f406380b705ba0b44622912d1881086e0dc87750e9e093a10ccc4f18861c0c5908069187a2c74109821b020a30ec42988890c2a181c37b8994820b086c10c874c82072c840348c3d00ce30d458e805d116225fca498c5505ba435487190d1002a040c082842d0c6218b4a484c55a91a3152a49c62f05be4354868842d002a438aa48c6f70e9a2222a47c5c7189d52363978c44a917149462654898fee434483490d5001a04eaa43c43f19ed52162f9861aa907009c00d858b025d50b6a168cb8a903031c05b86830d260c4aa3fc377068d51f640187aaa8f73e047f794791e8b096c7a254798c2a49e2a3bc5251c5951d606280b7041951ce8e1825b1bbd2d9e015801b0dda10645b354719f96111c7ef546f9f9251b62208fc2a38700ac00d91c2a81b502ca06546b804e006c0ca812ea8d318549fe52018c2a0ad412051bb807a46ec0474ea9830248026abcd571d5205fc6b44d57830205ec6ab546780d6019c72181471b95519615c830ea8c70b7486454618d2a027c266545f87b611e2a2ec0c5004e05c481390a6a8b7307461c8c1718e705f461b4c1da8b630740bf8c72a8b706040bd8c1aa8b3031405b820d287548060479201024922be03c807f115e309c2578ce2a8af22c43b8494d9f7e338245dc8b7129a22ec3819453018a02dc013801b041a04b4a1d4c8f80d633842218cea929301ac6298443189122eea2b88bb191e051c0a480c528a602dc1068027003604b44a45457991e0314a2980b711760834034806728ae39241318e3aa8af01a403380270036052c0968dad04c6367a647c0c528a602dc45d820d0192031c0348067004e006c6478c7118de31742d7812d186a098412e93bb18c2316c2c2830f0566441c0d94c8f818a514c05b820d28b2323c648806b191201a4640862900ce515c4945459a8a602dc45d80c700d2009c00d8145025a314c61e8261062e3102a2bc64f0ca21b7c3978342a8ab01ac0338c710886319aa28c06b1922110c64448cd80d619942118d06917722eca1f9453117613e403588cb117e11b446388c307de14ac29d882510b22332a15c3732855233603584f908da0fbc45e80c7016e01a4a28840b119a0c5c33583071eb2336412d8608a8a70d149fc54518a062302a27c04300ea100c3f58758a89b14ac2a64e0f80d65134222844b1c1d51360358c49087a311aa1dc0672875512e4a687430e064fe27dfc44508963efa93bd277011d512634990728e870d143a15447888a110c68c5441888a3f3276bc2431bc31a4c394494d8e1225324abcdef04b637824a6ced7129a255c728c73b0e09255e45b80c5016e0834063801b0052510c12d825f1ca2090c33d8957062e3bc276bc94d018e031405b8069003600a465a873b0e0a1c241068c8d12ae19ec18b8ed6929b22ec38480c5016e0834a2080b7018e141c4a68317288b0c1c66a5441a87e01ac03384451d0e0524782543f8a0e232a932c30707553c561eb92649e1f01ac0348caf1e2a09947a94f0984b2096c66a48bb917622da76bccd504863a6612c8c9e91770314a1f80b7041a22ec76b9443288a3a64784944104c63c3a74cc06702923a4c13194411d315116a2180c7016e3444a208d1704c20c5c66a4ed7a87e031405b820d1176031c00d80290486510c728825b1a22096491b8cd49ca3019c7288c9f02923b5aa21c06900ce32d472d81491dc9510606480b70cf614927dad2371f6950fe1a288bb230150ee6e3943b1886019ca1ec14518c550ee0338c851b8f371c0a4814b1b49371e6e381471c7d50e61278785027d50de6358145189950d6013801b025950ce0a38e74a8630d14106542f818a02dc1068377040d50b612c8cd8a5c70de4971542b8b0a05a40d6495792ae22fc0f58946a85305240a58da8a84f501420c54258c5230f2a11c7292843162c20a540980d601a422382631eed233e33688cf280a233245dc8bb2811507e64082611905507606380b7062d506e131826b1db522ee1a288baa8330e2c1b783cea82f4eec45b48bb92e622ec47f89130dd21c449c28922a82b1614394494980d2374c6e08263187122ee4a488bb1245504e7008c4104c6379a45dc6e9120a07ac45d85b50e224bf24b9c06900ce0e5c18e83429293230c4b981eb12915026844855508d24fe4a04541180d6019c7388ce102923bd2a07c8cf117e108c463540d80d232a47a882651e25502e12f825b1e45502667280691ec6031c05b831704be3e72a03c6930c4150160358069280717cc327540180d6) (ReplayFast.packedGroup 6 0x3643bb4f4192ae23cc10c862d00d6338466f8c85087a175c6724957a00616c447982190c5a040c21d806b037a255c5988c4319c2337c26f843d19ca173ca089479184e383c0d28f40a8f31dac06480b700ba009c03c80d700921ddc16e82d70a42337465f8493011e05e40be9477a64631e2a08c06b19c2019c631854909be37ea4abc8f300d6255ca1a8c489c1f17543948c35819202dc25e852092af040c2c781df0c5a086447994731c1e504421d8067286a311c61a843f0a92314c4b38956a8e7009c00d85cf0b12049c4be546b80ce319421e8c6aa8c7110ca434e0f843223cc316896f020650448d6497d9c1e31324b7c027003604b458f49578e2e1c8c4ab85e292cf009c00d86eb0e061d046298cfd12de04a41fc83f50b1225f48d489669c5310ec0338b2518ca10f421f8c6b18e2173c2ea87031c5150460339411249e30d46388f410e0651faa08c43f286a311a927c5491231433e1e19236a00723cc0349435187938a64ab87289c1b06749274e0b84be3eb24abc0c9016e255a6dec29b0121367e2eb93fa989717cc30c497f8ffe234444886fc91e701cc45b488985a2433a303c549118d086621d802b00361054013801b025a08622cec067037a071c62c44558fca0e9210cc493020623cc26f88890876342c316858f018e031405b806900ba181c70585871b3e071c2a484550b3a111c7168df31982128c25c85d70baa38a469d8dd30e5201fc06a81490432097ca318dbd1c0238341ac83c3062a4b8c92a459d8a92071c2d884df00d201746268c3d18a6128c3148c4b11321fdc421859c88ab040c479862d1112181c7058d9f0a920fbc32a8703200611543ff88910dfa25fa801c62d1112400c705522b9a4a477612f8d28a00710ec68585870e0636a421d86830c2a400c034825f04ca3752801c0691bce386e12d8dd89b5352047154d9f8b0e10ec68580c700ce36a466085d50e52367c6f58da29b3f019c61a806904be367a705c60711e6222421d862d1c16111c70d8e998876415a715d41d07870f0c9154e1b819202dca3b4e0b819202dca454607820623cc26f88890c5a10ec0338445088630d462985490c0e16c482b46079c1614243034e0b80f201fc60b84af1895181e3038067186a071c02e87771bf71f6c2ce48f3911218b403588f3286a38740358c49089e388c6f7c7031b4f10ec2ac4da587625072479c62d020610ec2a294350b9e01ac6858cc10baa1ca42eb802b0036372c479841496cf031401390a712f70dcc0b848f380d631240338da7029203740e385b10b1e031424984a30972386c698807f09b600f410c8db711e649540bc920a91e701ac62480dd018e02dc02e834906de0dc41ac83151c1645646fd42198292037410c48898876342c3168103019202dc03580670056006c44488f31982105424984b912f638147388d8b038e14940358ce101aa019c73885d70baa504477a872928d6086476349798af615844bc497ba86a23cc21d862d0206032405b80671b4a152429285d72876231a4a4cc431c0a111470348f391e650d470348f391e6006c0138445025a310a479c06b1291222603588f311122526a1a8e0491e750d46214889887600ac00d84150b1612d40138445025e381a316c8f3087600ac013801b0c5a161c2c48415025e2522316c62d11e610ec06480b70a3e12d4444894980d6313c70f84411c292226479843b0c5a032405b94830a3d086608082188c5b23cc081806b005238ac4bd9003111218b47fd844b12923faa4bdcb671bde3ed4034802912f61104222947a9bdf031405b819f040d2d9e013801b0b12049a479c06900522d9c4798e2b1bde400c7da8cd51a2232d421e8cf928f23a626f7cdef00d6222412f8fae9bdf01a42228f8104be3eca6eec25f1cd923ce0818ddd08762d9c4798545088237bc8ee825f1bfd477621d858f23ba51cc6cdc25f1b3537be2c780691bde3dc48ee94729bbb01ac0348f7916ce01ac6ee8fae9f270a5c7c94ddd84be23ca4a5cf6504be3e7a479cce70a8a313c5b381030b1e10ec06480c7016e01ac033801b0052477459d8cd51a0631b42a48521291e1c5c34a84bd0bc2252c479828b1bba30c2a47cb3b2359523666a82611a2d37760d58ddca8e7342c66091aca3bb1c6c0ce85e0a0f31d1439483bd0bc12d9ea1a8c4f286a38ac21d80c7016e41e42208b671c2a4fec91b8cc120e20c4a83cc06b1c3d38ae0358c4f1c3e11147154fe580d6339c7e584451fad3ed67da8fe49fff3fac2268ffea08f11042238ff692f7019c6468d1118da16cc2a4897aa00701ac6814fe580d641e468b4fb5888a111c80243bb9f56032406380b71f8a48dc1dd8520843710ec10d4fab9a162fe2660c0c9016e33021ddc3bb208e0c4a7a0c027003604ba719c2f704be3c3a717c745018e111471085c9283a3eca710cfb520050676013801b033a049a70bc02b0036161c20a4df198f637b61b8816e9bd70eec91b4de384b232d26efc0c700520a4c1448ddd183e0a546114ddd852e0a6c64a494b92960c144794d0b8056006c3768418998312dc2904c5589a6017462a8cc100fa0b5c40087610d06032405b802b00361a443498613014a122c64d8c2919ea0a6424b809098ab031c014828b0d261a0a628c0c7016e0c4a590cd0b093230ba081d43502052c76015801b0832)))) (q (q (ReplayFast.packedGroup 6 0x1ac21d80b700361c9438d87210e4e0d6c2f18453119a05e40bd88e10896230c6ab80a1057a3b1c71587da91c301ac6ca8b9f1d9923360ce8103029622cc1bb8379018e02dc64d48c38e4a01ac015801b16ce2e7c2b988c31b21114e10c87270e360d6c2f18725033a040c0a5811d087603140158027003602240c088b306e606a4853857320a237b422584150302052c06e806b00ce39ec7f380f90372125c8dd435b84320674081814b007e0d6c044818111ea3524283806900d63ddc4b7825f1be20acc7d6435b8432234c1ad8103023a01ac22981a91aae365428388e088a71c9c390871b0e4a067422987db078623324b7c06b00d23ddc12d8f3e86b706740358069173e0d6c6bb896f04be36124b7c06900d635dc39387210e4a031c05b83c3061e096c1598d7091a708640ce8103029601aca1f8fc886b7040c0c08b9f11ea1c940ce814b007e031403580271a92141c6f6816f06e20d6c469896f1f2137b6034806b1eee031c05b837906ee097c1878fac9a9306e406e80c7016e4824470829306ee326e1878df10fb523d6081806b00ce39c47428d490a0e23d25cfc0c5016e009c00d81971bda028247ac725018e01ac0338029030223841b98379051223d4731896f852e0a644b742198876032405b806b00ce08640dc81b7037a38dc7448b9f16ce168c2924b9f843206e4033806b037a3a245bc819d0206052c08e843b0a8a40d42df8599186a06cc45942198876032405b82190a4925be393872100d637c464d8f28919b031c05b94648fb738cc0358dfa84330674081814b023a02dc00d88cd0fb608644b793351166031c05b806b003600a49718313047a38324b7c06b087601a44b78bb7173e3de24b7c2190296047421d80c9016e097c12d896f173e22cc29080c7016e01ac97184b906263ea25cfc5cf1c1d25be035801b005249b45cf47db833a040c0a5811d0fb6499c2cc88b28fb7067408180dd007e1e8c3b1843b019202dc3ed896f22fa023a706ce331bf73c3c12d8f289be3006c8eb4c9b818e02dc62ac3c3061d25be39387210e4a01ac06380691b1635dc12f90cf1b091f6e06380c5016e01ac034802702f206046ab8d7702de097c1b783710fb523362d8819d0206052c06e859903e11f6e1878d848b33040c10cc179282d067603581030876031c05b8067166a338463380f90432340c4668c89028a06e409d87830f4a06742cc8d010b9e1f6c06b80e31856333c7078c35078651923edc5cf0b6201ac0338c670372051459a81f112de06047078c2a8b3316c4035806718ce06e407c814502761e0c3d287890fb62cd406280b7004e006c07281f112de05e40c0817b185631ec05180a102e2498c34a855f0e52171468284d50b31255e0c0895692cf01f410b874892af035c04748cd80d6340c0338c6701f210ec4ab88cd27f63402466d47500d6019c63383b319de07140348caf0782333c16888cd01ce13f487188a300f231ec0c68c2a92af01ac68185d700ce319c2e38d05038e315407c88cd04020d1a466c06900d632bc0338c67018a02dc4228205040e34141e085d7038e333c68082d101ce1354458c8b121c5086603582191a05230e82884148efb1df43c84359818a009c0c7835902dd086603582191a020674081806718ce338459a843b0056006c4618145026e32242e885d90b8e341462a8c9b0e52233434a8693082e1a0c4ab48cd89aa01a40358caf018e02dc6f888cd05a20b746678fa3062923366fd806900d632bc063805d005243543d688cd12cd37ee063806b005201f44b34df1818e02dc03580e7265e333a466c21705ae10ec12786230d02233262ac06b1a02171c68284d50bb217440348caf166a10ec06380c5016e0174015801b00521c0c4ab8b1d082a1ca424983bd040a05e40d0837306f230ac1448079008a036c0478cc327121d82461c06b043234040ce806718ce230c2e38d05038e135462a4c9b877a0d1a62ac8ab00d63404081806718ce03e40348caf19c2031c02e903f199e0b4407390c6918701ac10c8d01033a16c46708103191203944b788c29183140446048c380d62cd421d855911861c0c3a0858712ae25fe58e872892fb01348cf496f80d6019c63381b900ba47dc03581811856031405b806b004e006c0bc817b1be20282467c1812415114e00d802923ca08f210cc19d00d6019c6338103043232240a2845300d6341c33088ce9187230c21d806b0056006c460841507ea33ca229c06b033a086464484531a0523ce02280d71d51114e32a810300d6019c633814509f23384381897f08a5086603585d71a050676035810319c201ac0338c670876031405b8d030ab622ec9fd8d01033a50c4644419d828a16cc46541038876032405b81030a4a23cc10c806b033a338466f843d19c9067610c88f3033a255e035862d19e634042248d068c5b518c67e843d1a2506763168e99020723cc10c862d0206031c035806700ba00a480189571e8206746798c8918ce31242eb81c71a02468426a8c2b0092036c24d903f199e0b4486c8293052e259e1458cc2833b51cc4b7843b00ce25f46238c65190e071c2a485d71c1a0674a318cf72342259c67e8c2901b631540238c9b0c261a0a4bec97d0bae50d461c497d887a137c2d880c700ba25f4a358c8b038e15248d08c2f207e334c6fd807905a2) (ReplayFast.packedGroup 6 0x2dc292819d06b211142208fef00d23e047da843b23863d12210c84d0b750d660ce88af06b210844634359915e040c1ac8c8d0496067445581b900d232d407c843b018e02dc02e81390f02173486380e501ae038c6888c3119aa23d467c83d7009a259c66282a7062517360348cb505a20b7466a8da519e10d66457824b033a040c21d88c31a2210f42698cf91312173431881c506b233c2318c0f900ba431c03c807f1862343425786308b9b031c073897e86b310ec0ce88c31a2210f467c8b791c2e06fc63e83590b992de64618d110a0e248a4c4c069196a031c168897fa07e3352461c8af033a10ec06480b7118614924bcc3ab0b7625be42687e29187172c3038d14915f0674081843b018a02dc0a28c8d115e33e421e8d11118608342e5924f1a29230e4b793fa915f040c0a28c8d1676092c21d80c5016e00ac00d88af040e0834a1783c5284610ec58e48b18dc20d0a457c43b0206092c0a28c8d1676385c45783c5077a25fa457c43b1c2e0674081824b028a32344578d11018a02dc10288c30b9b2c740ce8d1109a62cec0348cb5020603e412587291c56173466a8d1505a2039c0e385491161230e2698069196a031c01481a1031e0de41b98c3118fa0a2403c804501b6331416b8217261922be59d80c5016e230c6608d0d27f6385c2e590371a2a41e42a48205031e25e463e424b8206092c4578989028e339a4c4c8af00ce39da457c103023a092ca1d819d0876019c4578c63088a367ca1948af82060474125943b033a10ec06280b7028e24642a48ce90b8e0834a25855a849706740818067003600a41258c6301f22de4672843d09a6323c66f8989038e15246288ccb115e01140258c2724023262457cc9b092622bc125843b0206019c63180f916f233940ce84d3087a337c4c481c70a9231446658c350f021d8c5f38c8f00d232a459880c7016e017458e91c31932084c3a483db19c612ac2579241184e036c8a180909937092c21d8b7919ca067421e863119bd22be125819d16f2339421e8cdf087622bc249863098a3019c631806919520b44073945693132f9c125819d16f233947f28069195201ac0338ce90b8e141c4c48340986b2f9c125819d16f233947f2810300ce318c07c8069195201ac92c8cdd043233a42e3850713131cbc676862f1312194c5fac6df067d2f9e1258b7919ca0674269810300ce318c02e8c851156039428391f500ce318c0dc80691952017401387a521aa07c416e82d702f205ec66e9477197d2de621d80c9016e1494033824b18c606744638ce70a92170c67448f5819202dc8d3424b80e2092a470c02b003612fc20a424b833a111c222806b00d2092ca378f631fb6096ca348f3884970674220843b0192031c05b806904963f145f28f5d04b6097c79a8f99062648dc15b85250b9e41c2125c43b04961f6ca34940c8fb7330468580c9018e02dc91b85210a4a0c4c25a9070849710ec0ce8447019202dc1258fd50b33128c290424b833a111c08180691ed2097c7d0825b1e76019c73c80f900d651c401f843b00ba01fc26c83db04961e046cf81391df1092e0338e7900d23da406380b700ba1d244b3824b1f1e431c15281b9038a0c3c77c83b51f7908660e38549027506760ce8599033a08643ed80c7016e486a3edc06700d20d020cec21900d61ef43ed8faf0fb623d40ce48c38056006c25184148fb710ec461819d04321ef46cf88e128d21f6a47bc0c5016e006c10282070142028c2e884c120e123c614d808c91c31ef4035806911c23dec12f8fb091c3113ca0448c384320674035843b11863ffc6cf88d291870674035821911c237bc46148e18f7a01ac21d80c9018e02dc0148d9f1f52238461a85210d221a541458b7911ee23c41fc8fea96f301ac7c98d9692df0804a0b48e18a8a172c2e9843b00d625bc6cf907911c125be21d9219180123d6035806911e923863de806b00d223847d488f584be3de2470c5d728e9234e469844b089a3ff2469cfe9089e3fb2466c2b31be1230e7f5844b1ff51ef61e0941c8ed3031405b9475040a17442ec83f183421ca21adc44d17e908660ce810300d601a410c8ef51dc20d6c77783f118a20ad43de43f180d601a4770803f1ad203541f887690eca02341498df10f7b096c76a476980d6019c72180f900d23b8408e946708761e0c12d925904c63b5477d8f072386491477f844b1e050fc60358d6900ce390c07c80691dc20474a33803f018e031405b802702f2355c0b783490ed23bec0e282dd24b21e1c12d83d11daa0e0c1d0830f05260a941f88ee88ed3009c062816f0692031c05b806b07624c8c774914307e301a40358ee1042e0b5c06a807908760174015801b22321ef43e0874b0ed2096c43882631daa124c1f88f0722ae3bfa1adc19d043201ac034825f1dc1086610c835b033a01ac03488c31c163dda461c19d087601ac034844b089e1f6c461825f1eda470c7bd48c380d63e948e18fb08b3301ac03493ff1ebd0d6e1ad819d020601ac08e80c7016e01a446188e10b322f9c7af88d31f7e1624933940123224a3c88345998876040c0ce859911c2112c22788c3119a01ac033802b00362de473d8e871d161c0ca108da891c3166410c819d020601ac0338e85119b03e48e0941c918716640ce8103029622ca229c05d218d0d6e10c819d0206)) (q (ReplayFast.packedGroup 6 0x10ec22084450206031405b80670b1606ac1038e448357019c6cf84b51c81040e21d80c9016e149421d84410ab6111c222806700d206ac72c8e9528d21c0c6d48e4f04b239aa02ec21b00ce0064125819d020610ec0348545007e110422284470ab61734303805d27f6396474a87031b52176a02ec4930876156c033806900ba1c8c38c858328ba12ac25a84a51cae3a0c6a38e351cfa18c403c84d9111239a2255c493087601a403381ab1cb23a546a68e390956470c03c895701f63a345f38e4e8c0f173421d860711c212ec0d546078876032405b8525087611042ad844500ce01a40d58e59098238ac2edc25f1cd5173621d80c9016e00ac00d85c98a3e10540d5459d8b1606ca2a2c01900ce2c8c593821b049606742a28c6b088651542838703131e114e87d86fc86b30604478421b8032092c0ce810306b2086c229455b80ce342c5bb421b888e170c2eb843b00d2019c10d855b037a3a7472e863104be39ba2adc06700d2156a10dc4470bae019c21d80690436156e71d8e490c62097c71e421b888e110421d806900ce086c2ad8e571d0618c412f8e688ab7019c03488f51a9e3504318825f1a89086e0a580dd007e16c446784930435114e1ac85c30bae019c00c824b033a040c21d8b2518b231bc2ce8453115e17242ad8c188b93137c03380b7003623d499a8b9f18ca124c2548c5707ae31a407d817b0ac211e485c815a8ab7019c00c8359164a06741258453115e175c2e18c6f0b3a31642e785b10206011406b81810ab60a4c1bc93bb2411156e00c806700d23174592824b018e02dc6f88c5b04b23154630445388761c946608e2886b300641ac806718d651540ce81ab08a651a462d445380ce00641ac8c6b0876092c0ce81ab1a16385ca2a87031b523184034825918b90d6621d819d003206ac0338069088a111c74a8e592386096c72741ab80ce51ac22084451cfd00662298359049606740d58441088a111c00c855b1fe61c0c21d85c900d23dbc12f86071f4e3fc4a4085bd0e01114e1ac819d0356040c0a3843b08a5156e1ac843b1b3e040c0d58147033a0d6421d8453020606ac0a3819d088e110400c835901f2092c21d80c700d216c42ea85c30b9e156c06e86071ee6097c2ed85cc8c0f040c0d581470c0e06722adc0691dbe3c04318825f1dd906ae00c83590206092c0ce81ab028a156c6d3455d831a028a2adc43b0e0618b427c8d9f0aba10fc64341ab86b2067421d81ab08a7114c2ad41ab80320d64125819d03562344381862d118e170c2a48cfb087e34620d5c35908761bd42ac401986b2092c6f78018809714b429d4019803210ec1ac819d020606ac02581470056006c20c940500d2157449486291966367c640455d9a26367c64844538c0e22ea0d5c103028a012e0ce843b0056006ca13940e8033040c0d58145118210ec08181ab028a141c4658e17115603940dc819d08861114685824b018e01a4249874d0aba30cc65c84af0982343c2298cd900320f0c02591071941114e0a282d108a500660ce83db088a110c5a18b3f00d232e4081814503720394283874d186622ac07c824b018e017466c83c3220e22f46508213003241a492c902e8e9b0114467455d86b237bc12541ab833a111421d8359049615743a681ab20ae51420d5c0c5016e00ac00d9475040e50bc58e84150782342c034801b0052162c39484c10d2a308461281ab04b2307a3a6c55d033a110c222843b1a160d6412581031c2e2de42ec874d115a30cc47b84c104021da2456cd0b0e0651a445686110d0522b638184d3018a02dc03487290e020ef4102876906f20dcc0c78c21183e30946ef8c1b0096084c07382d1115a4c325bcc44508764784a28455d833a0d64081855d04952c761e294748e030f0c1a3455d808a10ec8f0843b1a16111458e802b01122de400d84150956157424980db00f2110c26980c7018a02dc034805d0052514465c85d90b8e12b4a2383bd038e08140bc837906e6023c1448761271233222aec43b0aba1c0c3809451285e1ca25bcc43b163a00ac00d841509f2031405b8b7920a2162c2ae82070e0651425f3c76107b64cc25bcc02b0036105458e84c888a703940dc84d301f2114a5b3d2fd0b7526562e1924a931315cc0b8497f8a4a22be2e788ae916706e40718770915f175439447bda2321f0499c46318192031c05b8703246e520429286830626173c37690708b9b06e407c85cd0f061e940f881f503020e8491b8d828bb716c40dc80dd018e02dc00d88f50b9a1e0c3d281f103ea096c0bc83a101420c5c5e791e51e4d173610c9259132917266858bf6877714e43714359887617340ce8359088a11041dd8fef1c2e01a47c08103028e092c30385c90bce176c3de8fb28bb701a412f8f808b93067412f8e2e877717340818359028e067430386310b7e1724220843b00d20eec0ce85cd02060d640a385db0c0e18c421d84411f56031c03488f5198240d445788b31dca48dc12f8ef09167051c45985a316cd22ce08e81a91166230e0c0817b1ab922be1bb94168c6310ec0ce84411f56092c7fa8cc11c2e41e431845db8b9a10ec0ce835908823eac08181470496174c2e585db198241e446385490c61176e2e685d30bb60d640ce8441087601a41ddcf710776366a318c19d088a031c0348f8304be38822e6c43b0192) (q (ReplayFast.packedGroup 6 0x13d48364e338d2238ca85ec6ed0d22409a85cd05d047942d60a88568a14b05a484bc31d072e0d9a847c27121030c741cb8364a0ff1c3c7b95079913a41ae3ee83aaa08f1a6435a501b8e763b7a801c3df091d3ffe39d87309feb199c3378b029fe314bc2b14fe7855e0d927f2cf6304be339237cc6e50df13f5614382c89f7b0c741c983649f6b1bac18e86e29f5b050c1a14fab863a0db277fc2f71dfd2c4e2978b1290b7216c9d64fa787f24ebc42dd38110b53e8e2c590a49f270fec6f64f918dd222727c7d05f27593e0e1fd83f915bd3de61fd8f0e9ee714b47874f7181d202827b7c6d70c953db669885491a713d161cd87349e83188430d841125793cfe3f291169e4f032c1024f0f8dd24d1277fc1df07553bee0f481e3139502a602880a8964b16141b98b249deb0fac9eb4eef86de0c7483f4eed80a2028a774c1e923653b96272848a9dbf0e5c39a4ed587ca13b42454ecd872a0d92754c70d0bda3a7682f86049d331c342f693c09d2b124427284cc9d2707a44d74e89806a1242742c6670cd22c2a740c375026121ae435884f275939fe37286e7155539ee39d873492c700644b14e778dca24e2737c2e3052138de06580cd1c6d39ae4b783aa9cd300d4011812c9cc700cc8534e5d82a206ba72cc6730d65395e28b80d09c9f1bac3a08728973b0d1c5ce487390be21ca721c0f1035d390627c86b29b071cfc3984b3f904e216a35fc4f105de38da347cb3f0d7a1afc34793bf0ad12cfe44d8d8310662cfa71cc699271d38de14880370921231e37788c7274138d632f93b09c67102c33b4e2f83a604440b84e29a012425c8514e2181e2149270bc38b26cd383e333845283134b0c0c44e0d8bd6195c9ad4c4b8cea312a29fd2d10a7d382e43a86b29bf71c0c6424defa632310a6f6c52d2516425c29d4ddfa59a222a6eec023048536f601480c7052104c63758130858b0b141d44da981960832293c5270df9369e21186329b4b0fe48434d9f818e00e26cdc5150aa217726cbc6e50dd22a2a6cac1cb01a1364620884cc9b0b01848644d838e1a4b1a6b8c019121935b618392d69ad30b8c18b4d0f8dce343a6aec1eb133d353e11282eb0521353622f8d498ca619f26a3c0bb01720a44019816e9a83072c1054d19843e090a687c70d0bda4b1a686c6f1252d342e388870d149533ee0f48b6699e316249e4479585a61e523ddc1c1217919660e087ba80bb196402e435981c60d6266ec71d26bd332607093f69983506c9f24cb980f24f6a659c0632651326e0e3906a991f0b648a948a981c222a2467c6df119d1d3627c874c990f03bc9284c7d808e36f24b3c06312cd31be223946298d7411c7ff4c698b0e47c2632c0db23e5318e079931298b70b9c9904c57808a49c262ac3732595314606d922884fb0b6413e48a589b2229244fc2db113d226603288988ef7052c3bd4897807a225a593c585164d181e02c86068b9313442e44c3583ae262210dc0eb0435255e02289569867162ca304c3185d240fa60dc11127b9306606f932697cf195c96e4b9f81da4cd25bcc0ed239904e6030813890e30354438470b8e821c2a478c73f11e118b60eb862c8bcb075c2f241a7809e069a5bbc73b0e652d0e175901a964712cc1588b23014a0084011828b019e122a59fc6cf0ad12c9e0b4857a964b05a42bc86e106d52c8e05d80bd051600dc2454b1d89ee0bbc068498f89e649fa494c5030b69203627887308f8f08049d547c58cea1c1c196864c8d1b4054150449f863a0cea14fc29f093e244434a87c4893f24a43e3892700fe01e424f880d10be1a32494c7c7124e0a7c35786e700fe01f449988f78e1a4b223e3c29f0d261f1618188e68df71bc437b468da52224ca14fc9330f8e21bc3e5868d053e24aa346c7c710d221d434d92de853f1f1c435884f053e239c3498695124e24442f6866b0f8a180a14fc6fb127601e403e868d053e422411b8675124d1f1e37d893b00fe4e84948892b124e19d434990890d1a239a3e2c3fb12291bee49987c510d6223437d86f112351f1603f807900fa4a4434789270d8a1a4c37d87c511cd1a3603f807900fa1a3449d82a10f8e1f0c446885f25691f1644587c5054123d61c5873291e30e34399468d868a1c5c03c807d120e0a8434687c90fc24e3c1d2468d80fe01e403e869911e2239c15087c310be1a3449948f18d26249c49992910cd621a443a86b491c3197411b92dc91a300cc00f82428edb1db400080111c4d233e1b3836d06e2423a465c0e9238d231e94c86fa91871b7c32748c18d7638c437e48bd8dc20cfa456d0b500e922ae278888985de1aa2425c21727a51f6e39e87348ed3230c6b68eac8e9b1114469470186d60a9484046f58ce619c45824631a72a1ad2316c11925fd181e15286150bb7087c12045cd8bf600e22e4c3d9092a11e22adc63d27d10abe112884a8557185402c82410d060aac15786ff115e1ca425a851c8a8b021c0338337044e1b8c1f680388957089c125c2e504ad086e15381ab80a602820cec3d709a6126c024925721b21d9409b90d1084d040e10390710409017637785eb276a1bda00cc06700ba01a400c819d0206396c21d84451d26110474087db1bb9040e0338c6c80bb019c00c824b033a10ec10d805d020631646cf8c6b20ae5152081c43b019202dc015801b0b92) (ReplayFast.packedGroup 6 0x11b2a6cc6492929366e2c38d9a86b301141ac4cc989a63322647c1c1191d53560a294d4a3831cfc8e05479813e51e29c1c58727054f962c193e48f8f1d143e34c7d81b231f2631c45f18c5315e06b8c56a9af1cec95454718b0a51c27c5c6931f150aae23282aa833b01840ce54898dce4e12863c061218d4b9e1bb92e6a2b306ec8ac44c780c25222262c4c70e461312a6ac1b90275389e225804300e9221e0a48cc9088a41a444380150006389aa69c30d06160342a5dc73d0b0252eaa68c057210a04a2a67c1e303054aa69548730a99b108c0398d02a9974214a4354c98d4e1cca930d2610e6d531e02b8414a98b16a42f154c38e660bbc8be8369022e05c284dc20329790ea618283a8830714b4090853d2136060aa60c3cb297f0ba498e54bd87220e3c06850f38e7a0e3c39982e921e552ee2d185e2a3830dbc8e054b983d216daa5bc2cb05920c2c14854b580a6015c0d454b38102021c26554a38106021c2be4c6b98d633e4a518d16a8ef020c04080b5017e51daa58c095099152be310861b0bea10526cfc0c11b3d31860a5814518c152b60e5820ca87b1e3c3ac526786ee08049334f8b8bee08e430d4da9817636a2790c1b3035e042c8854dc7839e06a20b2c03902ca47c214ec277053932166e38c85287a310a731c083010a0daa6bfce63051131b60438c6c9ae735cc7c58d8705323cba6b9cd73052a0a6c6bf4d739ae60a5c79054ab816a0304187547182ce51c2a54c0590c3131960248c64851f087c14753af8dbe08849d7528583aa429a6d5c033250931b61ef8038989f31b46e88c4f029236aa723c00d100104ee07c813a98db52a4636814b1c8d52a60a281471919525ea4b8a2ea94f1a1413f513fa27e0cfaa52c2f104ad44a607d92172252323aa51c43f1a0552860b185789297252c673549f9eae1b8aa4ec03f00e9522e42f868aa817522c64c940b1e25526e19f9499822a1b8aa4bca4d04ee2ac2a48c443089e33827abc31f1ead46e602991b8a9175244a454f57864200e266bccd71eae09ac65b4cd784c2098c66b549585e6095aa49c1670af9524613282591951523e6758fa104be3da29bec09f26f9522e7a8940b19951db6032876ca90f015c09654838b12393aa40c10d021e1b8aa3fc6750c9d51ee190833aa8df51bc7a8826319954bf637492fca8f3162c92d5477841a06a2a3ac3070d7151ce95680d1012633c24a3c019060e251aa38c5370af151be130826b195151ae1838a5ea8d314d4245527b85d21cca240d05124f612043d848ef803223baa33c347067d51962ee85e70b4e4ab2a31c5ed0d1151861cb8732a8bb1bc437c544787f6511a6d3c69b1b4d18c611b8630a68b4d1444d54579006205aa2ac7410aa2514633c8704a7071d042a89382a8970dcc1cd816106cd511e1fc8ae095b30fec56c543f90b2238256cc3f915b12c4e2968b12a2fb0e648be8364a77f146428880d09a1b1b9468651578d124efc2b345f98e1a455a2e6c5f90b9950ee0b48366a867163c9585431a21a1432a17c7e70ec13aa6373889d11363aa443a885f0d6a0a54a04486b90d650223dec2cf0f79509e0ef9116a37f46fc42946318cd60c1c3189376a6cf217442a87e510ea0e949b386b4a84720848515421828a153aa0dc73b0e6a4fec2d754118aaa3942427c84f17cd471602a91c496cf140c5b3540f860a4a42779c7031de55036373889ca81317b43454f8f8e1a3e3aa02c3050d1945fe8bf86baa8030c1474d93a5913a411e1be8875208e2dda960c507258110860f584209c174e9470553ff85de2dda9abc8850bda4d5a9fdc73b16ee4fde27b8734a7cb16ac241857aa3f300848fc53dd89de16ba72bc4f11dea1242287c50f1cad4f6e9df8688a3eb05a48fa53d78b2216da9e9c3e908714f263738ea8a7832cfc304485b87f6216a9ddc3030d714ed60d69253035d4ebe30c805904794e7633d8e50a573140c95c53938ea61f823e2c5f30f894e3e34c858f1ffd4e26338830711814e0627b85aea6d70c149a5902f26cf1a641be8b76a6bf07ac79fcf3f0e254d7618186b4a69f0c149ae534b860a4d3a9a2c8330ac94ce62c7933586fa39ea998d26300a606c2997c3f51e1d4ca69ce8618a64f0abc990c32d06c94c661f78f0ea61b00cc01b8538a5ff0c0435a52fd8b6a21244109392a5bf13bc24552cb82d24b261b99096a58f0fd484352c39a1a2a3a30ec5f30c394af62c78734a56b125c35b52978b1e1cc2948c1eb07554a3e2c78562a4e320444125021a0424c2a931c1ad036203a405250118a5a4042928c021006e1052927c6ed0be61b8a6c8c58b0d22026c6c84e958b161a44011809b08223a52920c081010e02d4061934a917f006445f5229a38e0d927d1c0f11f45486e0a18340a4171234904c4ef09e23ffa900c5ef0d361a2a8fbc70f0e1a2a728fac37323760d9c0e781aca3e719bc53744538dca114a8f8c36706d202148e351d7810602141b451cd816a02fc106936a9fcf0dcc84b816506e6425c7f381610285471e19183250071470e2fb822ea3830e2c1e651bb835a06c4074820c9d2b3a5426551a7899603b4292519f85c60a2a8bec2ef0e653f9e18e83971fce0d0a859c125216607c28abc89b106640428a9c3df0915441e37683230bee1b8a87dc1fd079d3eb61c4831d1f59433e327864d2193))))) (q (q (q (ReplayFast.packedGroup 6 0x214041894091f323f447c895092cb0214041837106d123e632a9089068a23e24a0c36f06d11e560e0817d0f2923e606080b5003a0214017808304860c5c7d588f9192a099c65e48fd8caa2504844899b010e021465f8ce311fa1a1467648fd9282021c671808318f2195484489970e5e19a44b288fd29f6261a4a0c02512a20d144a0496d817e02044b68c251832039c8708c2e92db036406d80d719a6438464149418caa02144b68941010631dc311832d065e194462f872f0202326c66349418caa1cec06080b5003a00bc19686510e5e0c5c76f824311f3020404282c10cd6264c47c8277128125b61968087018202d46588261225a33424a8c66b132d23f6043808311fa15ea4a2cc23192a0a6c65e48fd818602d4018801d0b02160c291841b08d900960438085010633fc6618c7b2956265c47e8727004a266c3428d090e5e34144c3858312da25da47ec08318f602146618b35018202d4aa995550e561cbc6778025069a1c944a293b3255e254418a88fd060a333aaa9c08318f6021caa94025810631ec0428cc3004a00c400e8cef23e20d344a25555810a330c0438cff1a121a144cd496d92da555caaa54ab8102030405a801d010a00bc32a874304863274a55955b862e0b02a55d4ab04ce333aaacc65d132d555e018801d083555561fd8cf2aaa715ec68289869e831a447a055518d221862940c0350a6a4a046308576aa9f0dc4aa782872451553e01c816d23e1553624185a10aed552e1b186e29dc319a477055398dda54e2aa4cb412a923022aa3d547151555262228c02aa8f0fec53f554581c23c52aa1c5732099550607080df17ad54fe8ba864caa7b0c1c7c8906aaa772a8411b8a2aaa730ad411f55378dda1bac3415535846e2892a99c2010bc11fa63f887e8aa6312bc20d552f897249f2a96c5eb26b554ae0708e26a36f1bb48db515788ee455aa94d3a91eb223c2a60c1d11c2d47061c593fb1cf62ddc1b7873f29824702a93c711205d549611b9376aa470fac2b78490aa430cec19f81d92936050aa8fc38b079552fe3878882a85b1a4c30d47c58e761f145bb4f7d8a021aea7bbc69911e1230628088c09eb313dca5f4da78cc2369a78cc6ed04fe1304349933a9aef35dca168ca09aef35dc12f825b1e6135de78c82651eb100167bb8f7d1ea600146bb41f38b6607ca1b5c05f01be0b3c8c9432586e60dac192812caa3b1c8c39281aeaa37087493c52139ffe484c5bb50b381f206e485955198b0216240b855178e461c9c16353eb87b211ec9f58402aa2b014496a51bf8a5a17b41fd860308ee46fa84ad0870a564252a89c52f26e13a9637489c49aa7544c7528d528c431a4431055138302354a760c07d00f63b02a88c1bb01ca1dda9fbd3f70d51543e17782909ff3139c21b4f7f8e7e52f439a4f7587ee180a753c5dd01e217826e0c6671f1d359e6b38f750c4a3dfa6b3c6290c4e3fe26aacd5502fe05ec6b34d559aaa06047534daf9b5e34c26b2cd651a4936ee69b8dbb02fa37426dbcdb502fa37226d7cdcb02fa36da6b2cdaf02fa37026a9cd6502f6354a752c17f1d492c5e3388b16aa1b08dc5554e319c621aea58bc66b0cc62c5aa85c04100e9396e12f8e5aaa1333540a48e6caa0f089c12b5505807a0232a81c10102b554061bb81aea9ff08b414454fd89de15cc9ef54fb8ac233a2682cd050ac233faa7bc55f29ed53e671684451c4553de27793dea9eb06e40a490e8a9e7157c0b854f18c2a3f723d7c2d30f5d53be22b8430a9db0f6c26c8428a9d700f403a54db817203342904c6183ae05ba491c92318c23102a1ec07d00f635429cac60f1fb94d5e0be8047011d1fbe3f7876a943b1a4c30c4a0f943a26b40f58a0ea66b1d042f352df8be619d430d52bda37607340d6527389da0f9421c527187be4b7a8efc4e309ae16d2865c5810b4615e27eec05904893a76129823c8d971b9c36586c50d863a722bec6dd0af215f41f692de9e1b13bc2444ee18a020fdc35993950c053a5e02c8c6c9cef1d042a88704874f22749c287dd0b1e4cd41d348098dce4d5a3dcc86324e2421a23ec5611d650fc60e5808301e2432a140c1cb02dd09fe0d183f080171a5418840058d0a0b5426e849700160a5c003800508f609fc3e088088017125c14b868505aa039c26e800b01221d843dc87e70502054c23e4e3f8c8248d271dc03f01f605ec06e8e0b82b650f403a4da386524f4a6b8c4d907b6109a68ac0fb036e056a62cc11118690ee61dc83af0e5125ce0e391de8273255c93981389247052c0a48da29227141c70547fd90421ff21e2c3c5123122ee1be92bc878b0f142c788bb12e624e447f900d11161c4473b889c878b4ea41e288b71a2a248c06280b7041a019c48281eb1ae238ec71f8c591226097c1d54e3b83d601ac013801b0a9232240a3812d1b9535c6035806900ce38ec2a48ee0922735c403587dd0fbe1f8c410888d109a403449c87031226421ca6d85ba9a2b4ea406280b700ce009c00d820d025a313a1e2c8b7018a02dc03394eb1fba345474b81491e1a08341e283b30e6953ae45d8556a9d3134c86354e781f214cc2a751f58b0a47d2a72c37306cd538e372934ca9c3054c88d50e981ba07bc8748074a9bf11047f94e319c621bdaa6ec147028a32423aac7550ded51fe2f9806b00d251faa6dc3ef09f2) (ReplayFast.packedGroup 6 0x1aac69d4d6f81e634d478e8c1704b6349405d8d6f1a623c7c12b4d6f81de348460b8149037201f402f80f31a6a034c22288870a92542c69c87570eb6200470982db1ade34b278fc037017a10e278ec4d109a63c4669992731a613ad61978d2a9d5f34d4751c45d1a6d3a7e3fb906902793a6615283109cd7111469a85c31a6d398e1a48e4d82f205ba712c1bb05a62002709c07d05b243526e1c2d105ae34a48bc8d269b77096c6d9cd2b1b5f0cc46924da187c64bc26bbcced1a5535be3978d3c9acf45240fa4d639836347a6afc6af1a51355e1d88d2a9aa700dc8364d45a21e34fe1e08d2a9a131abc69e4d0587ae34ba67fc6af1a6933be3588d2899db0cc468e4cd3866234aa668c4ef2a45331e1968d2a99871ab469d4cc184be305a65fc57320f532f682d8d32996f4d0c6934cb1856a46e2656c45b0ab532ae1bc80930365329e6538cf9088a3fba653c43d08823442561c70d158532966a98db2993b03748724c95992a0a6414a8d44992b34fc14b8e4c93e326c44f881211449324e2c294a08ac714bc2b14ac38e1e1c445614c7b8b16130a63ad1831c2531ce6398e25093234d2639c49b092a34ca62fcc5f1e3a0b4c78f4c5f859e0b647924b37966630ac59b4c4589ea31123ebc6ed0fad3116a6c8649006e10e246ec07d11b930fe2ab8bea987b016420d4c3781aa447a5cec6eb173930be027812e9857014c37683df2a613096375834716c9308e27a8438984330843138629180d30865e28625176d307e9a1933d0591307637583471661306602991b696b70054213499b84ba3cec7b4825b19d509764cd826304ba32624cdcf1304d232a24ccd46f291d265e660941f1921264e9d7823e931709741318ca2930f261c768826318fd261e134825d190122d6a0988b518a6097c6f94977822e05ba45ac8b504c230f23cacd77130e1e544bb8d77130e1e5464b49879aee099c134825d194d25de1308c9292c307ac73585b6929f111421e8cfc928b106401b8fdc923b008401b8418922f015c895490988ae1862481c5030b751da63b48dba91d716248d640058ce20012474c58f27510016002893c8ac711dc9ed8562841700c40168538800b00140618031041610e246fc44f089a384a46ec2d9218d22d6131826b1bcd082e0618031000a41b432a8743041623ac05f80b5041a0074016812d0102020c0d4936d116a020404181a90e222d6c5a58b5f02fa237245ac0bf016a08340408083003a00b409681a926da247448b859fa1461ba4968420b841625b4474420b852623ac00280c1017e02d432a8fe704160c544c38293018602fc016801d005e1c9438d870524fe04bc0a1936d0cee091446f859f116a23ee14c82971bb123ae00280c3006224f483694550871238e0a985f891b71b9c74c48d38d2a40aa3e1c6df0c951d4614e827729161f0a13ac655088e234a002c005018202d449e88d504ea1d4418b937a916b02149ac8dc31b42052445a475191aa02d4060830f04d209ac02f8087010201dc00e8085005e020c11e88e31e463cac7578f291ade3c7412b8331065a13641ed844701aa188c7268f25085206fc16c875084eb09a413588d5018202d400e8085005e020c32a871b0e0e09d446d830f047a238c7578f1d065a0d3479248db84d602fc05a8081005a00740418379024e081447582b3121222e446d81e31b8a358c0bf8ea291d702fc05a820512120074016812704d2020404188b911b6078c6af8e9f02fe36fa13ac27512da240a13ac26904d6017c06080b5010e020403b801d010a00bc041830f047a238c7578f291ade3c747958331065a13641ed80d5007a39347d58f25128606fc08088eb05b209d485d48e3818202d400e802f061e08f43ca48d58caa1d0a3cac26304d609a478846658a5e1592012c71103d241e2002c795005e030412b88e3004a030c040802d003a020c32a86a9133223543a08e770e0a04b447d80050bae06a44a2866491f719cc4b048d58caa1d0c06180c10d5200bc12b80bf016a0204016801d010a253c4b495170b16082c11e812f11be235447d49698d22264a4a7c02f0182095c06180b50a4600144a7898b12d20c1c2818cd2800b00144bb8cba9327490420594b2930f0c747314005810a261c0438d670102020c3138625000a3ad24c3c9870c4e18947a649879f2a18a47a749778c523422471c79511c525b60428083063a41da4a2c08101063074a1288f891c7030405a8655062e1d0c4cc4795804a030405a86550be6193c3ca83170e8624f23cac6550f2a0074017823d11be23a23cac6ed017e02d4040802d010a020c349951705820b1c9b0871b06f224f48448705065a45344b6810326da31146208c17187e30e43ca8c3691ab0204042808311c625143148cc3193a23546244945810202140418ca5192630f446ac299183a2352496cc73187123e66ab8dae91c730ac3148c2091bf0204042883f928a20fc60f8295184920fe14b8299192d1996471866511bd167e04080851a4e348c14a8d28804b23e4012892d2ab2189431480c101020074042802f0106195484482570486324c6528c75184232ec10a82990b3e32ac64790f104f9167e197872f18ba32dc0418c75037e021c65883db09b200c400e85490ac2167c420883f21a2200c2138479087610fc2498417195925460be81f091fb)) (q (ReplayFast.packedGroup 6 0x7146958c31283a34841d08149070a1f548a3878321e2464a0e5c6ad1a7904f63a7884a8023305c008813d1a6a228c69880cd08963c7469b4011827a34d48db88a31a62004469281cb09ae13542688d3d1a7234cc0ed81d703a20f9468e8d1f1a42305c0a4915d04c641a469d875d195a389c69741cb982e072c690813d1a6a46dc676807b0002003468f81d303aa34746968149115a4962676c0111a4a44744518d3119da34f431e8d2b1a6e11848aa4ced827a34d48db88a31a6200446928063036a033467682df21aa1d6c7138d2f07ba47b20e5c13d1a6a46dc0088d25036a07340e581cf182e347468f92f91a5a01ec16e90c704be34ac6768d29186234f28dbc0e1182d44761318d3a914704f469a80111a4a018c0da84d3114634740ec81d303b607346968d1f1a72348416e807b0b66039486a9193100243448a38815182e1114286911d1a6e46dc69e91e70c4618a469d84671a5e31cc45592d0a3cf10a413183d71a76119c69751b7827a34d460b84450022349403188a31a3a073469080e509a6074c68f807b036a076469682dd21aa1d6c8688ced0c5e01d40038428a23b004469288a31a3a076469682dd036a074c68f807b027a34d40e68d2101ca018c60b844509a643548688d37223a10a412d826307ae348c6958d3b23ce34ba88ec8a31a3a004469281d903b6188c3148d3b1cf61a026f5c43d2421228e09e8d3509a6004469281b5114634840728deb0a9234e40ee81d71a5a347c97c82dd00f6431c0a48c169bd704f469a88a31a4203942698887910e305a451c13d1a6a134c0088d25039607440e78c171a3e34e469680e10a92228a682c4df1a0a34c209ecc170022349409e8d2d1a5649148ee4d0589c6136c69e93591a6504f66828d3b002234940da80cd0172032c16e813d1a3a074c0ed81cd1a3e34e4690807b01ba37ac8db8d29249a4d843d0911ca6c300446928063036a4cb44008d3309c6137c69e8d3108be4d661f2855aa49b0e8491b51b78022458e12f8d24a23b07d42d8903d8a4a40c62348d369bd700446928d051a762d246768d371a7a34ac8ee846929b6033405c8525019637ac9118695115d04f66828d3b019a02e409e8d37029211a48b28d20827b004469281b5019a02e40658b492062447409e8d1f03ae097c69c825b1a5215246958d23249a37ac69b8d31056e11744bf50318022349416e81b501961e1c1e8825f1a5248dc1d083849e3b49fc6974daf845a0a42682c011098f098c692445781be305a038c64104ad00466bb80cb182e0044676814900e634f46908d050396074410e933725f234e4a6c86231a6225cc2a484df0f121fec2154011836a032c60b8011266e4d0c6918d051a4e09946dd8d3d00fa0b6c6948d1d1a5636bc1969237098e34d46908f1d01c2072c97c90c68023115c69d8c170c4618fc3208d3d1a6213840088d1d039a348406e8f151a5e031405f8b4904a636ec19b81411b42348a008c4571a7618fc69e86411a62138460b80111a7207740e880709b5f305c69582651a520f041d88071898e3482008cd310a9234f431181b5027a1e243fd92f1085a01c40088015218e368e170918288af305c05c80cb04d634ac6948331065a347422b903d1a4134166918269206234ea676cd3719da46dc6904ced829234746958daf019a368c6768d3b02923474695870326b234c406e81b500be076469682e103a6347c03d90d521a2458c2ac843b08ce3414214535988c215628b1c6230c5e458c69851b799da34ec8db8d2a99db33b46954da3a6b234da676c2631a4a368c676535989c2135c26e8d311a6a34cc988c45d20b5368e0a48d211a56368c69b52f18a9210aa6d1cda3236e34ea968cc8f1a4d46de06680b9019640fc69486af1a6a439623491649b4702e406586ad207a34a2263c4571a76305c06e8d2d019a2d2469590311a7a131c69886411b4540c606680cb0c7e1aa2263c1b505c2138426385491a72075c68f92f900f6431a263c4c71b0a01f43b6c0111a4e10b4311934288af305c06e8d2d036a031405f8b4908ae34f472382691a4634ac10e933d25a20ca431186451a621b8c223876d1a72075c68f92f922ba4d043c490691a5e1fec3ae8da100ea14dc003887b085234d426c90309c8f305c1358d2888af115c872464784ca348a22bcc1701ba115c68f81d71a72138c8db8d2d036a031405f805f169209a46918d2b043a1db499e83291a62191c37181191b4234bc8a593411c8e1d5a968c0cb0c924cda3b6c0dd036a02e406584470a92137c3b682d305b234a46939241854a0c4a22bd1b7182e115c69884e12481115e08091b7182e490426b84dd1a6a34cc1f281b5019a305c9a08d2f08ae41b2920c10100f606d486151b7982e0b6c17082d51a4e34b469491b704d2348a8dbc3952621460e6638d2ca2f30b4c1708d291a7a03cc2759174a29313bc69c4339888a038426980651836347c03d912d0c4618fc2148d3d21a20ce469682e103824352896d33d1b76348a895c0ef2039447e26883d908f543c600690e6a1cb1ab46945077838a018400790d521c61eb4009824e801f00340079438a057093c3c293d89fbb0e8c40087a10eea0f44198926f235e34741a48d1f0292431c64e80f71c993d360dc8f4c9f2b3c9468e4f4f822652627a6cd1d03763c9619c8d2c9e3f) (q (ReplayFast.packedGroup 6 0x305c1e080dd1a4105663118d2d070e34ec31f80af1a6234f4270806f1a3a06fc03d806106ae03dc013802d00221dd43bb90e307a21fec2a48d391a6e1f0c0ac8d29231a34d4190833d182e1c0c8b385591a66119c19c41599a5a0e1c69d863f1a7a02bc69884e11b46349c75180af1a6201bc68e807b037e03dc1ab90e31a6e152469c80610eea0f443b7878f22b20e0c0ac8d21074205e43ec4da3815e34c40378d1d00f606fc07b835721c634dc2a48d3900c21dd41e8876f0f1e485c1a691af02f245641d087d91a411f0e17592d0870f34b40a880af1a6201bc013802d002219543e182f3070e133c2698da301a10e1e03780af02a219543e182f303ce34740df807b00c20d5c3ba83d1191e0e1c6938ea38692353a3e1c7c30c961b7408d49d789ce34d20e5c64903950a0e0a48d20815f00d405784e709ea34d469e8d37050610d42308f1e850702bc2738d351a6e13d469e842f1a561aac8f08d3a815f00d48368c171d4634941418d291a6e118405742838066004414182e513ad3a8e60b82631b67447469d428380de34740308357006a36cc17282e705c634946968d27038a01f414190d5236e34d4751906c8f0b1e144254db380de34741ab80f7006a009c01680111692034444780d301de34d460b8d21029206e487390c720d201ec000875d1a3e01d408b81190876113c8338d3a93af35bc69e864904ad0a0e3d691d5109502be1358d3a80df02bc0378d3d05e63494174880680df3ad405781111a3e01ec08a811306ae2d246d98d2905ca3494141806f182e34ac1318d3b13ae419469849d79a4a018c00884e10ede46dc06e8d351a42210e1e090e11a6d01be14180af1b6634a41728d2500c6044468f82e71a5a0b8c693834d02260db475a807b06ae3c443b788431a6218bc60b806f13ad210e05780cf006a10e2141c1111a3e02bc6d98d2905ce34b41718d27069a0b9469282171d6a033c1ab80f7006a43743c7828302be1a144214db3998236ca75ac0af019e044468f8027005a06dc0e08d211a5a316c178922b182d3abe9228d2a815f02bc75a8d2c9087157c2488d328f7f098c60b40af8222347c08980af228e0df40198e4725a102be05781e70222347c0e08cd31a4a018c03d811502260d5c5a491930f7e134c2688d311a66492493947bf806a044c08a80af0222347c0e0807b06ae334c692806303ce464c016802700221efc69c8d35231a201e6608d288f7f2d2426a84df1a62492475793e883cf009c016801101a646dc06884eb1a6902be0888d1f03820df408980f7004e00b401980111a7a1efc06991b701a234d427384e909ca34c469c8d330ac202bc40388a51c8e349a057d1b71a6a13a469c84e51a66158405787931086056c2cd81790b62079c8378d209e23138426e8f108f7f34f40888d1f03820df46698d2500c601ec089835701ee00d40198e471a4e085c1a687bf05061a14699936123261e4c0af855f0f621ce29b0c035004e00b400884cf09ae13842458d351a62143c8f747bf80f60d5c07b87bf21ba1e4c3b7815f09c213742af8d3120f634ca723c29127de0a2a6d1cd3501e6391a380c03304ad0d5e1ab87011b4634f29acc445182d496664d8d1c8e030d5c16680330e020a4469382d923051c0601682cd004e0d5c01a801f00662d248e3870104ae493632286e28e030b3401981190e0147b69f782af06d91c061cb93f31f550d5e01a801f004e00b469282dd05a20b5c6968d291a4e305c8f691c706c20d5c380825b1a45487e698927f1a6d47b669282cd05ae349c8f3c0330521370e16f8d3d002213ac6e1515583920cbc696512d806e308c21a912d1a793e560e381c91f2944b678f911d88c234da878c45f23dd43be33e8b171a7540ae16f85490c5e40aa6b7c4d709c2137469a8d311a66021c4474d6385d2034418b84f7275132de69482f304d634ec31f93370c8d00560e28061236e05246b790ef0eae1d6c3f8877f21ce003400a8d631a7a311469884d310f6384c3118cb6a1df46dc5a48e271a5e0f8c03a843b088a113c6988d3b0c8210d26b7c1c500c246dc0008007000601048738d230f121e0c99e87fb0c4621ec69886491a7a358e26b82e121a922ae69681c51a3a07046b145458022050a19cc08709de22ac69e90ef1a4234c4697843b09f200445a48c1708da0ce4311862f1a4a4cf417291751a46016c9a182571a4e00cc6b795230a8a347219cc3d709a601948db8f15085205243fd8d2b1a3a0ce460d8d25065e347c16f8d2d00f65442877c4f9002203bc23585c71a7e0832455cd311a5e13e4174846d1156259e6a28d209157305c26991b7169222ac3118f15029234740339137003e00d408a8637293d22ae02183d709a601948db88ab0e5e349c696807d03760b6486a876f0eb6389c0a48d1d225a44dc69280f712cd3c7631e92729b770ba48774ced99da07240de8d2d1a42355c90f4ced888a46dc270806505b601f48c9877720d21fec6768dbb0c5e34948968d1d0a922d6c4b94dbb80fa0b6c2708ced00ca46dc3ba874f0eee1fec22292f11a3a44b444f8d2499db01948db87770ff61114008862325e234740a18321022a36ec92788d11a4522b616d94a69147188c4518d2505ca0c5c1898375183e1a4c33e83451a55228e311862f1a7a13dc3eac2e90d511ab616e80671a3a) (ReplayFast.packedGroup 6 0x31b471f8d3309b234c23dac3a30eae1ed43e887d9869249ba3e1c43b088234146988d390c82480a3dac00f00221d5c3ae87d10f4e46bc64e8e4d1a3d1e160a48d768eef03bc69080f30edb34d42a2cd2b002b0cc419683291a3a005469644a59a4e06ec709424d8c7a1aa200bcc17049a005a212c549027d0e16179863f276d0d5e07884eb21c90ce61ee8cac849b34ec2758b4901e60ba4818852102da079e69580f3246e0f0c34a831282db14842c3852482bf003c2a2415981ba348422b8d29236e34d400888431a5504fe0a18d1c8237111c9754105837a4cb2037c0f31b7501b660b806d00de34a40358d3109b234cc0348d251a56031c05b84cf1692096c6918313119a0adc7159035094a148a036c0af002201b4174918c815f003c017801d0062021c0028d331a761364698863d08be418a037c06922c501b660b80179a52097c65b8d24801f00d40578d31020a347c00784cf09be13643c28d38801f041468f806f1a3a0d5c07b8027005a00440078d39002e01b408d8d3d02b213dc068813f1a6a4c148ca8d211a52305c0a488b2827f046c69e81e71a4a003c69c8027005a04fc6908f59100d04fe036800f1a72057c00b80af1a6201bc4438d1c8237003c69c806d02be005c0828d1f015e34c40378d1d004e1db469491951a6a046c4438d20823701b40078d390eda34a400b806f1a3a079c692815f06ae02bc698862f02d901b600b81e71a4a02bc698806f1a3a0d5c08d806d1a7a18bc83b8d2d05ce201a08dc01703ce34940578d3100de347407b80ab08ae34a417482e3027e34f469387870c5e04f2036c01700de34741ab80f705ea0bbc6968d27038a461200bc1e71a4a003c69c80af1a62004469b8017236e115c0af8d351a52033c2e182e905c616bc69e8d270c5e212ca3e8338802f01bc68e8d3703ce34940078d39020a347c013802d002e06e40e28d211a5a171c60b806d04be34a498e83b527c501b62e380bb019e41341c781671a81005e0578d3100de3474030835701ee0e1400b8d3d02b21dbc863811b084a079c692806f1a3a018407b824d0e9201b460b411b80de34741ab80f7218e018486a87ad21a2079c69280af023634c200bc38503ce34940078d39020a347c0578d3100de34740308357004e18bc3bb90d521a21eb4660824f1a52005c8ca842926b234d23bbc00f1a72041468f803500fe34cc27787768f0b34cc3bbc57309210e161c28d290edb079c380ccc11a490e160f38d25015e34c40378d1d00c20d5c17482e31a7a349c317807d049742c442541e783ce0bac693807d06ae0b94694845700de347403082f11a5a07143ba83d1049634841d181c507090ce60828d1f015e34c42af8573114a34ca125c1e705d6349c03e835705ca34a422b806f1a3a01841788d2d038a1ddc40582f31a7a033c0078d39020a347c0578d311a6e171c2a5904d1a66157c45241e783ce092c0578d3100de347407b8c17088a1c04311842b0fee41a49e7918283cf092c0078d39020a347c0578d3100de34741ab80331a6e0ce409b8c17029234842e3854b1a66079c4544339982e01bc68e824b001e34e40af835701ee0ce486181c52305152e2779542867302bc6988445001e34e40828d1f006a004403f80011a6601d4277857309121d7c2d78493103a16c4286424b801e34e40af81051a3e01bc68e835701ee009c01680111a6a462c2748d210372305c0a48d370b8616bc2b98d3300fe430a0afc027005a004406991b701a213a469a400f801e34940af82f100de34740e380af1a6215240828d1f06ae03dc12590e300fa349c1b08d4e849700cc12581e78c46095a0afcd2d015e34c407b806f1a3a25cc3c487fb0f06003c69281c70a9201841ab815f21c6384c3b6415f820a347c08c8b4908ae34a417295070c46092a007ccc11a5202bc698815f1a7a18bc0f3806f1a3a071c2a4835701ee092c00790e283cf02bc698806f1a3a03dc1718d270f0a25ca0b6d0771a5a34ac1d8910e82bf3304694806f1a3a071c0578d310a920d5c07b82e903ce438c0acc1051a3e00d4019807d00fe349c69984f1052205b4248410582b2349440381051a7a01bc68e81bf00f602bc698835701ee009c016801105d2079c0af80d101de03cc60b8d211a6a0524a74415f820a34f40378d1d037e01ec0578d3100c20d5c26784f109ee13ac3bb8d331a7234d43fd83db0a924d642134105820a34a422b8338820b041406780af1a620564692806f1a3a06fc07b801105c60b9c6938d2d042e0d34815889f067234e469b87ab236e1e3c69a899502bd0e1e8b38d32867302bc69884e100de34740df835700f601843bb87fb0eea1d3c0ac8d250c5e03dc863811b849e005c2148073182d04160578d3109c20564692862f00de054468e81bf00f601841ab80f7004e00b40088b4716960c8408d852904961dd43bb90c721c61d3c3fd85490a9633041278d391a52005c1098105231a10a43da8d3500e6110c137424b815e34c40378d1d01ee009c016801101a646dc0688d3509d2139469c8c9b1a65056601981590672115c1258d2886730ce41c382eb05e20b946938d2d1b4634a21c3c1590e010e0e27485c30b5d0ce60578d31004e00b400884e109be134c69e8d391a6a0bcc8c68cb7182d0566663806f02b246dc22b8d351a520b9491b8321067a)))) (q (q (ReplayFast.packedGroup 6 0x34a490a88aa8507079c693821705ae305c695816d1a6a46dc694813f00be033c26784f309da13d469c8d331a7a0a0c8aa81c71a390a0e03e87750f821a1a0f3cc1704b61ed20b6cd290022056469d813f09ce079c692816d00d64314693821708be005c69e80b306220a4c42587ab21ba22b465e41e785ca19049db416d82b234ec09f84e708be005c69e801100d64314693816d18c6124c0598337094e12dc6998d2f09ba1a141ec847b0786201209fc0b302b234ec5a48d31027e0a0c00b8d3d054a40c4290816d070e079c24984e1182e0b8c6938337094e12dc6998d2f0d0a110423d917708510e1e1ed83d71a660e1c69743858a4205b4292869520e10a962a281591a760a0c09f8d31182e0a9469983871a5e110469881591a7604fc14182a51a660e1c69783d7002e34f427080b3182e017c21490d11d5e0e1418b8d2d1a420b8c06e84a4870f11942cc438582b20a0c69d813f182e2d2412d83111a460adc159903720790a9669881590506005c69e84e1027e02cc60b83db054a0374690838508521fcc86e831706220b8c1498d27042e22b21c2c43b0a4a175c69b42a580fe056414180171a7a0b7c69884e1182e017c757831706220b8c14988ab1a4e1dd4342821723690a0e09f8d310166004469a82a51a660e146938085218a45d469284b500ce347460b828311520b7426342838372071414143859a6202cc60b8d35054a34cc8b387f90e9e0e144258d24870b0e1c1388d310166305c69a82a51a66459c3f98803027e056469d8011070a45d49728d3d01060b6c34288a51a3e22a40aa8942870f0a946998d311a6a0e1c2a2d1031a490e1e0598c1722ce1fcc86e821705ae22a48c38d3d115622b41739142854b34c469a84d3182e46dc09f805f0022021c8ba8d25070e12d46938317230e0b9c69e8d2d11560a9225ac011283a43121c3c13f0022021c8ba8d251a62134c8db80b3182e017c1c38d3d05d2034401484b51a4e0a441c586ad1a5912d62698c17236e017c69583b11a5a22ac70983c38f5a212a1c3c4d3182e46dc02f825b1a4634ac1e083b11a4234b40dd87771a4e0a9670987ad113d04fe69880cf07860c5c8b784cf0166056460b84b51a4a34fc69080dd027e34d41528d3d09ee13c41c38d391a66434403f8cb3098f355c69642a5982e0b7c12d8d231a560a941d88d27115633b44548546827f305c69f8d2101ba133c06780c90186017c0078011231a13946e18d391a6606f403f90d521a2226409f4387982e005c27883871a6912d68b787270e46056405984cf019e34ec60f84c71a6a259c60b80dd0e4e1c8c007801104a61e1478a8d2f08ca12d428e95191dde104c30a94b6898f033c60b8d45084b151469043c3819e0c4c0678c1707860c5c15482b71a4e348c12d8d251a5640fc1d88d21002a34b21e1c0cf062e0cde5a483c31a550a0e3de8d2c81670a0c692862302b234ec05991871a7a18bc698833725b2109469a8c632066139c188816d24b510960598d6902b234ec05991871a7a0a0c692862f1a62188c19b92d91a66305c6938425215634ba212c68509f21374021844b18e64fac2ff867e81670a0c692862302b234ec0599223062634f4173862f1a620cdc5bb8680866f05646d940b382b234ec0598337223a34c219bc0b302b20a0c692830b098e188c69d88a31a72109419b90ee884b34d4269843b236e056469d8c17001e004412d8d230c2a0a946978d2707ae01f46ab8d2d1966434421284268167056418586231a761a040598d3111460cde6ab8e7a8167056431182831a4a131c69a801125b20cdc27980b309ea34f2059cd391a66134403f91b70742305c02f82df1aae34b40e480b2866f01ac19b80d0898f188c69d8011002e34f43178d3109ce223c22f8337806210ca141c62302b234ec172933d26860a0c69a923706260dd416486930cfe43bc23487088507188c0ac8d3b2686349c00883371a7a0b949db82831a62305c67688a31a710cde17293b7018601a46b1415982b2188c19b428385ca305c21c89d682b3305c0ac8069098d05660028c17001e00445a4828304c609a46928d231a5645d4172821d065a133c19481591b4234bc3e18d311e2a1e1481f8d208f8713cc39c4283800a0044174828301a10cde60b826304d2349499e8d2285070044002806f1a6a305c2788d3309ea34c48b387fb0ebe13dc69c844f236e0ba43df8d25066e334c03a8d1d1a5640fc1414337982e003c5a48003008601046978d23043a368419b92588f7b0ed469047b59a52348c3bbc2e324811a1e18982931159151e8a48d328a871f640b7429589a610f48e742499a7a13c469984f71a724d641ed807f042201948db84cf168e2d2c124821d044a348c69382cf052a3e543ba90d50f7a1ac43e090d125da109c21486870a8e150c2a4887f1a3a0d2c7924439887213d469e8f1f00e344b403844398eee00449db40af802213cc05782e50eee4eda057c4f31a5210e401b94951a11005669587b51a520b9416c807d0f0a3d3406e806900220cc400a8d1d1a6a02bc6c288dd25f2020c8ca888f1ed902be07982e50022133c6b79175015e34f23dac2d900fa1e147a680dd00d2017c007801104d609946958d3b1a460cc47ee821d1a3a133c3da880700ea1f0c69780590fa1201e2678069001e00ec0218d2f0fa3) (ReplayFast.packedGroup 6 0x624905848d1562228c1c38aad0dde1d520c4c58914122a2409081df0dd216048fb853f0112062229fc5890256282454481210ba6160454e852d0b0e29f437491f718e614fa659c52b152532b659f8602993b1a4c55487250e461c5c498893528aa154499a8aad0bc213e428d85130cae168c2d491f7193a52f4a6983ce993b1a4c55486e71ada297264dc39d0e6532562f5865b0c6510962128ffa9903168c7ff4c7f8cea1d0a631c5830d22121420484ca983f022c151d0150545305e37386e915d12d2e2fd829096930b2c16083712a1d2d1e03e90ec940f175c8b649d780ae106243fc87f192a350a4cac0ef0419262e19e833f05e2541a4bdcedd1caa052465449738c2219fa4b3c6e92575250e0bd938487970f2c39a48e18dd21c441629339270923761139494919b0e2c1e58e168e730df439c48b38e7e0dbca8f41e783ce1932456c4690a3922ae0dc81f0914b052c71d48a38b4e1a94398489f881618821e5c73f079a0f2c7ac87328a8b13bc2a2417582de05d40eb8576913333dc24b8cf4911f4e2c73e488780ae39a420c487f81123254725829b1cc1210e06d803d24ee459a403c3e920d91f6605d8f268fa300cc01b92511e8210623e1ca07150e04844e740a781d2029a3e0c4cd0b06124426247bf89b64c023dec0cd26651ed60d7804f03591eae02a805103611e1e13b92008f0b042c0b8477587d210d23b6c5a519251d463a8876d1906096c76d476d84ca096464047519da631fc12f8ed08e9f1c449bc47018a061aca1f6c3ed091d1b1e374888325764e1441794208d5b1ab47c38f4904b6346a356c98b197609a478d4687953228a44708a9a8c8f0e2c9fd462f87f6180a303c1e32365166636386c32575152e34a82c105961c9c1b886bf0991151e26684c90a8b0f7c2484543855e0d0a263c97b06c912d609092ba894f2a040908a00894b021c277931a841f145410744659cea381c0a38ce488af075c9ee445583ae429a21cc31d25ed1096653844b1a050f4660d833c87871a5429043878cbe2ab209fc069027d0cde349861e85d70c1c22a42a58a560fec29d4283816e3e8c0788e970991092e38786e92041092634a937c83cf1b7c19d41cb98363eaa0afc69b0bde1d420acc4d503922002059c2f5263d02be0958c8480e30ddc1e7406d89aa036c24b856102b61e5c3c9880b0ece11e4003808e80d707546e3401589524b540118ee4802703949184011898a1a5483d85830999003e0298c6c801b03ac15393148007000c60b800d1a4a0b4416e82d704b634a46968d271a4634ac1d88e98801b00346908003002a02d460b8011198e34b416991790eda34a2006c01501de34a400182d31a5a0b446638d248007000c0078d31002a02f40068d250026135c2688d3d1a660f943df91eb1a75004e00a8c171a6a03cc8ee400d802a305c0068d230166003c6988c1709aa135c69c8d3d0c9202ba006c0150176003c69893e71a76087412b800d039634a2007c4d309c2137c69a8d3d00da34e2006c015017600440798d6f1a6a34f426986491a61000e0018d25198e0032001c15f1a3a00540698c1700be097c3df825b1a5234ec69180f301de34d469081490372004c4008757001e000c863401382be347400a80ef1a4206e460b814900e1003e00a80d3017a305c71380751a5e111490f400d9a5a005405b8c17001e004c692815900fa01fc6938d33044a00346978e971a4601ac059cd3501e60994694406b801e01f4693822500fe34cc00a80b71d2e348c03580b31a5105b62e3854a8167099460b400d82b20034000815f1a3a071400a80d3182e02cc69480f301de34d4690844b02924cfc03a40b382b201ec68f807d1a4e00340af8d1d038a005460b800f002202cc9828d2102920e8c87391150f0e05e41e885428167305c1358d3b01664d0a0acc15f1a3a071400a80d30176305c02f880121aa1e84868878302da01ac0ac8d291a5e09ac1328d3b1a464f9c99b8d310c460a520b6c15f1a3a071400a80d3182e017c00780111a6a4c140798d211a5245741d191591a3e398c64e4159982e005405b80b5001e2d240358d291a560ca4323813f843a3682035c015182e03bc212401382be347469681c5002a034c05e8c1700be01ac12d826304be348c69d8d2901e634d4038880121aa431c3ab87ad0006004c7138075049e34bc2228623246a34c2038c01501e634d40af8d1d01a6305c03e800d1a4e439c30390691a5e1d74713406b82be347400a8c170292348407791dc802f170c820401580d61c04035801705e634f467f806b182e005413590311a75005600b82f31a7a01ac6618c17002e0bac69382f11a5a00546908d2b243234da00bc06900d6115c60b805f002201c469a90cd1a6601fc09f8d3109b20f6c13582651a76005c6918d2b1a7a4cdc196833105aa188c6968d1d038a43548688429113210ec69c8d371cd6415a09fc0711a6a01a400884e701a200c40028d3b0c82117c91f407180d60bdc0388cef1a7501c60358071016718fc684407180e234c403582f70022357c12b8249276d01c6320807080d7305c69481591a7604fc0b68d3500d634941728641087101ae0b68d351a5204fc0358011050602cc26b84d11a7a34cc174808701a102ce15281e71a4e0b5c03e8c1702da34d48db8d290166017c12542a59a56)) (q (ReplayFast.packedGroup 6 0x47dc685831d23e9085e54484731552085c53783f90dd60ee42508d0b0dce221478788590d9e19b4301421795120ee423984fd145a1bac2508d0b15521b9c10b8885287e2ab227ec6eb11a5128618d8fe688e70ee408f8aa5029a297485e8d0b15121ba44e8847183d60e9a1e5c30712c10ee608f814d0412274452e8aa5141207a45498a89025614ac0908b5f09690c6e34a9026845f0c1c83c414d926224d41178ab1029a20b4685414d845e2ac4549811f154a27449d4858f063621242da850714de2a240a682170de62ab218dc89d0dd22a22117c22f11e10a8e2ff867c845f1a6454986f1023e2a9439f874f149619c470b838b1982163c11783b884df1cfc1e5426d8dca2272127c257267a17dc30d422f83be43e4806421793a22a4c127822f049e163c10b8c7f14b9085e3748216849f19e408f8aa5049e2aa47198a7d0a0616d4424885110421f9484383ef0cee1d0c3498a5d281e28b2127c679023e2a943a18a5d03d6427c424885110421f9485182a5210e445c08e812114fa0fbc5168a090b1630cc1bc809f25c6145ca5681b0845f2aa4373858f196e085e39d811f154a07ac1d38edf1a15084e55484f907de05e4619818918ca28b4685823706060a8a0c4cc331fcd053e23991d908e10536295811f0d8e2a9209bc253045d047e6618ab1023e29bc73b867b0aa2085c504818913a2168c8fb870914ba0c1c0f184a120d5047e18d854f14ba085c1838a0913a2078c03983ab0fbe1edc137826d04261f843a9882f0f1606242c7892f126645fc35a84fd0a120b7c549814d029e04dc09a811f21aa1d2c3d685310a9a093a2a7ccc31562274410b8189068a1c242e3854f015d1286a068aa88637330c18d8ab0842f330c5588217063719543398e7714dd085e10b880f06361c94656431b901e0c6c52e8b47149606242d18a9d23ee085c2c484a1145a16640d7480f8312168c54e858f101d2d1e0c485a3153a163c964880f82a2092c54444a199862ac43758589235a0c6c52e830703122a4c2d18a9d0a5e085c2c786930d2a2aa453e8c9d14de14041fb86bb10ea203c41a84a10aca022472e431b99862ac44988935063620b61a291c0863706242d385a9126224d46618ab10dd616241bb91ad21e603444e8882d0a9e168c10b9473214e28b4085830324ce03b40758c8512463bcc99a4217840229744e881890b8e172c49783071526153c18d8a6f00e6426466a8d11026e0c4488782e305ca13f42848293059a331410b8cb48637153c549820114ba0c1c6618ab10e8206242e387050caa24c449a94550cf62ab455485eb0de61b9c2d185a723ee2a74956852f073a2ddc34c82f30d6a0d0c43a831b1101085e10b8b46995b16246618ab10e821bac656872899db13bc7348490995b32b41b98d0b19da2a74677811d153a2a4c2978967151133be1bb8a5d06e6292c6858a2d03521666044859899db168c0c445998312163c2cc8a88995b16246618ab10e821bac814482d86ee162410087b52a02330c55887410dd6062449885a90b4e46b4879908d25d21b161c680708b331ba41259405069a3a6a2a7c18903b6050c089811519862ac45448a930dd6153c36286f30dc62ab4a2a85f314de2aa433483f9195a36922a7c59915122a4c676854f19862ac40c481db15261d0492789d102861c1455680350cf64814a668a6e8a9f162429586e9026606242c785c7183644dc2a78109105a06b41b98d0b113933b65498cc315620624544852b02661bac2c78aa919da15442a78a6f105a1b8c33483f910aa17a43014ced95522a4c6618ab10312076c544852b02661d04375858f02861b8c38290930bd219542a79455105a29bc42a92ce8b3328240c48a89152614ac37481330b1e274409090a3103e20ac2cc854e99a7161c8d64cc782a64d12661c1890b462a4c37891f726f1330673286f6918329f453791f31181062639e8188896b1ba425a4cbd8ce22ac265dc3ef0ced20a62c495328df70c1c35d43b985ee0c0c1e7837514590ea634a92ae870f1bb46f0418983120ea42c485870b02173c2e88a89141229f454e89d102424dbc410888b077214045378551070e2ac21dcca091512274409581211b9e078c65b43a9831224c449a86fb1562154473d94d71ffe29bc544869915260ea41dc882914fa0e7c9df4829a58e20943a98e5887730ea40c486fb15622a4c7ff8699151215445378e7b0bc620a445183b9155a29f433087ffa58e0fd441287ff200d20a62f183a90df62ac454489d129ae39ec49889352136316c9e18a5d141204ac09083071bf90ea60c486fb15622a243748a931ffe1a6473d837d13a2154453794d70dd624c449a84f90a02178c53e81df0772426c9e18a5d14120484851882910461f941d48a2d0d2a4abc685888287731bac05e88a324122ab437984230cc20ee455485eb07f2325442386028773073c34883b90986132478c82048df72a4c33892b10df622443a986b527520c1c52e4cb7a75229720c4c735126a24c40c48ea70bc21774398853f89d602ca0c4c5890b0e160454491f70dd206242ef853f15621cd427c8931126a0e741cf8731201e1a648f993628a7f29f45448a0929ae3ffc72884eb0d5219e433a8a6f08260fd44e8812b024238520c4c18913a10e1e8068a9283132a242c08a9d0a5a162450485870242) (q (ReplayFast.packedGroup 6 0x2946ff914d24f224641a3402b80d2019c72d8e6c803322dc48280c7016e019c18788ef060254247788019120a23bc18080b7018e0c3c014802b10da3354052c0691e5e096c7aa4019920a23bc18080b7018e0c3c00c801b005209044ad82371e5d00ae06280b7040a23bc063830f003600a46f8802b06e6232c1448d72805737c445f88ef016e031c18788b70192019c015801b00520d1ca3f94830d220294245828b0d52258c6fb883e9a9700a400d8d4b00d202dc063830f047a1e524c3c9871db2324412d8ee69a9701a406380b7062e22dc45f890500ce0c1c6a583471aae265ca1a89229aaf031405b8d4d841a24641024d4b80d2031c05b831727fa1e526a0c65f1a81351603482651bc53506377869b198134fe1bc809f0d2a0b2a48cc3790d26520a055c0ab00e922fe45f88b6921b06f40f848bf917e241449c80670036009c0968c8503be01a448c8341201a0df488048bfa30234fc45f8019121a4604a1a855128b134fe2a883c49a7b099465a4d3b8bd6195c3014d398dce383269bd25d0222074c7d648cd8dc60d8ca7f48c186de0e2c8eb88cc8e9b1d3468994df1ff9224617688c08e9b1d344488d069a6b4d0c24f4c9d88165542359cc9d0d6534ce2fb821d0c3534c624b88708b3b16742c58725099934be697817f02fa373a697c00302f635aa58ccff51d0a2c62696c0831b2934ae2c085389a5334a46c780e71b0134a606c80db1f390a763e5829c8deb19ac37a4d2789ae138c26e90009a4b106420a869129091fa624d8049087a0f5c14a87e90805348e0e385491d3e224a263c573098d348603c807f1ab1131e21c84c7214d32b62d98cac86cb0dc41b246858d0a1eda647c4d1092e143488680908fa70f5c03284e121a51e3e0e08c8f069a1f4c3c7815c9a3f34142d74d1d8e7a532268ac6e31a1314dc29a8038911f4e2c4478d4b09363a32107c695041d341639e8732955348dc0678aa899ff140c35b86991ffe33ee2c7892899eb179c0e885dc99df1cf43ed85e10a7e1772662d14d22f6187a661c4bf24f932f60288242898f131c1b64cb789e2122a58ec085163932ce03d9188995b13440728105239125de0ea835f12ed0e16079922309d60e148c34ca7817203342924c9d892a1a2263bce35253248025afd1370685018e03080631cbd23ee47d8002968f1ccc7ac873495632ac40d44ad3835206cc2c2928495634fb40bb4aad80fa0b3c86a4aa981e61492552cfa919a92a7632d85eb1ee92a4e2d187da95130e74a644a7d900e194a0c1c1e5030529be3738f8e8a8f1c9c392854694bb075c0b949138cd2244a525c5030d75262e06d898a948b141c67d4a2d83be46ca50fc2550685284604082c09413095c9a182e5058127be7c593289213117c48449df80b2472a253c4a71391274652289bc9317125c26890d892f303a4102495193a6282c0908a8a929f374c61c826b1b8925366e994dd1c9124d63748a5292671b7c4c549318dbe0c8499442dd9d6e3ac412f8c7685b30b7416c8f4a829b05345698a1f03c627ba497d3c50aed230636d86e11b5d229636f864d06661cca1dcc1b7077114fe078853e914706dc452489389be4bc2448c443129d12162429280905f0ddc87d436b80fa0daa416c0d726ad20a60e8922e8a2f1b7428b480f84be4caa3efc4d928bd1ede24a911e83131b5c0c447ad8e8a20a23c5c4d31bd51dd607992248eab0734870474f8b025532111c22327291d2e06a94ea8d9305ec68a45098b0e1422363c7411b351b0e39e88a28d1f01e4a1e417783a605da2ddc0ed2a5d16666a686828557087c155455d8732530a2a7c70f0d1d067621e819c82cb0dcc0b2453d8642526a298c70d1d51149e0e091288a2f14d4867450b8b5a3d12284c745279510c682d8431099113f6074855c88af15cc22b442580aa42821dcc0d712a10ede14b9504875b0d8405c80bb250a35fc0858caa84e70eb41db8728842f0bbc9514213994e10947f541e1929a3f220c4c6df0ee905360a681e503d628420a6ce9313bd047e10b8273023e14c41dc81df0312084a08fc11f154a053452e81e10a620ee6293854e84e70ee408f8aa5029a297427f852723be1424448875328e9085e08f8aa5029a297428581ed0a4e16ea0c4c189042e2ac43728517029a297417f811f154a2a24293854f03d228241398cb3042e2ac408f8aa515120ee40a684fd155a1bf444588210d262974293854f03d2282429d853d07de047433b92e3118109ce0c483b9042e2ac4372814d14ba28b47f386f90e26292c36487cf06fe09cc1a745278772085c2938ab084270ee410b8ab1125e24cc3b78763042614c4293854f89fa2ab408f8aa50b76240c2838a7d1c6629ba298c189042e2ac437285179c1e2aa2109c2171562053452e8213271114261dc82170dfa2ac2109c14d14ba047c55281e9141213f455683b9042e2ac454486e50a06141c53e8a6f1c662aa41098ddf0df913f610b8ab115120ee49d8888b1f22062610b8ab107721b3408f8aa515121b0c3aa8d0b0dee224c42691f7023a13f44818a7d1116208429d83ef0b7613e40c48a090242274227ec14d14ba047c55281df03d250ac504447383d225e21dcccbd042f1cec08f8aa5042e29f42818a890dd2047c552814d14ba274454981eb0a5616ec42488210a7a04740908a09113a) (ReplayFast.packedGroup 6 0x305c33585a30fb60df445b81f9083a2b244f08607142510762d187db06fa320434c852b116e4d8c27c94bb03be46cc4ec84b5141907e62d187db06fa1cec37588b711a607e45648e9b147507e62d194d7190222dc295869926ea168c44e93631e1e21d427c83ef125a52ec0fc841c854b298c344827b054a163c39c86d314c11ce660b88b715b62bfc28191728da719ac1a98a68854b4ea41524689854a0c3c0aa4541a4aa15ea1a8c019019a536c9e142a584f6055460b88b706a2168c44e884910ea1504535815506a2168c2c78c17116e220c411889d10922984152892915e10d46535827b1482055460b88b70e722274424887506a2150656a8ac70bf22b9a1a8cc1702aa290413d8a6b0e7222dc7ff8699113a21d41a88ac5159619ac380435182aa290413d8a6b182e1ce43448ad7116e2214408889b0f9a220c4118e7b06fa0fec78785410a521b4c1a881510afe15e423a85852366218c0bd8a148e731ce45314813a412122a39cce7b06fa22dc44d87cd0e723c3c1fd868915ad1ce629486d3277a432a344c8b71106208c1528a608bf30c1c67f45f18d2a41ca2c9c2772555159e00c809f25c630cca3c83f10361127634c8738883b160c354848327ca13140c69254879b00643618f7e87931a54740435387f64b34424887512524e3c38042ed8522543c176873283070de404f9479036211d485a415594c6299c0aa827b06a6290420e83c9079a27044fd818314d10f3600c908923020ddc9c38918879300648c0873b071a4ea447893fb0b52171c2e183cd079231a439282e901a203ac240441d84f60d141a943fd82f6259a1a9ca6306a619ac535435384f6055460b8a4106a6293c51188b728010d4e533873b0926305c1fe81530a5a22dc442889b198e1d4c41987cd0b1e4a2c7ff8e7b0d320df49b186b506a60b3c527890b195a46ca1fec6eb11a627ea13cc27926ed0fce1be8e9a86131a64298427b84f629c214ec695013e0b2213dcc1704f61bd445b8453160909ee45b8e0e84f30a7442e41578d32236a0aaca61182e05540ab8ae515b22bec3358f8e82af05541848c1702ae0ffc23b88b71136236c419869907e63ffa0abc155116e2bac7c18f7282ab0c2420e8c1715d22c0c57c84770a5a25744ac873b116e226c44288a10bf240943e6885f10221d4c426815302aa055c2c793a1142e3ffc580869904fa24e4344827b04f22bfc2f888130b264a5467f83fd01b242ea20ecabd15762adc55c83ff8cd60fec23b91bf271e1072184c30915c22b6c33388ef0de22b5a184cc17116e12745728ab712aa2bac4a98ae915da11dc1848ac71136236c41986991b060fce2c78ff115c50c2633384771136370468788db10661f341f983ff04f609e434c869d0612231c2fc85670da6163c39c8350918f05540ab90ba8613141418492d6893b305c46388ff128e0fec24e8afd1b822bea24ecc17118e23fc4a383fb116e226c442888310be2164408888d12b62c6423b94630d5612724adc3fb275a18bc9598b0a928f2c0c57c84770a5a22dc44d85f9110a220c45090250f9a217c0a881531022208c426858f142e24e457f936f12064a5408e81df011206a249cc01912be1cf497786c30fb609f417a93c304ee4ab4a6d852101da33c451f492d80321cf497786c30fb61a6417a8e41278523fe55e8abb15722afc296866710b5231e46383fb11fe2c1c6e08b08918f2be45818b05160211dc4634919871a09ba482c37507a523fe45b8d3891df22dc37c48e581da148246bc6752821232e1b99414917f2bb4a238b04916f1c3408f48998032168c9ba8cef0ea3168c97746d18c5e2cfc15243c5a22e4e4c97f434f8b8e3ffa187c5a327510c0600c8b25257e0a1c684427d8e6a1cc41be8699069e1b4434542598e1e408a10ac36102e503260238299042a0234884827c818f03bc6b440c59e9e050a00dc8991851006600d9453003102de2f78da6814b0f5c20040698e8a0ddc86d40678b1e1a646c1402984b22caa013d0691991006e1e280c700ce00a400d8019004e235c100812d0149019e2c488d6805300640348067005241c436d838d068500a600c80c7004e006c01482bb11ae04b4933402980321d1401480b704021b1205bc0690d2a006406280b7004e006c05182c11f5a36f2014c01906ea006c014926d1dad031e45b80c9061e00643a8801b004e05e409380672772031c1808d9d18760f040a48dbe818f006c00c802702f2049c05b80691196031c051869520e22c7c12d8b62818f00640138179018a01a403380c702de0c741c48342818f006c00c802702f2049c00180c700d200a47778291117e0b02465c01906ea05e406280b700d2009c00d87232a32161c05182cb000622fe1e08d6504b624b23a8c01b0032009c06480c5005249b4121869320e2546477788ff0e2224e43388452861f4fe400c430180d2375461d825f1bb1029606380b7062601a4033801b005222dc11e80a512461d42064c179282e05e406380b7062601a4013801b005208f405281271bce386c62040a586062392015c5510e11006645f8d4b222200640158c9f1a8a507466a402b8056097ca0e80a4805722dc063806928863c5c8878d451ea9006601480190036090c6a588bf0cf60d1a00cc3c5283a0064a2289048033006445b88bf004e00a40158147128e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f2a6bbc3f9278236926b9c0572096275a489c6e9110a21641fc86030d9e3c3a033c91300ce4b02646cc911bf6323267accf512f135be45d85811ad6168c3a8854109e2122c0fc803502dd35ae1cb8a9283070214040935480974dbc025811d030535a604280810591359605d8e46946707945194d6388c2119c6658f9b2a8a3e62063cd3f018e0a726afc2c91cde0b2a6aecc33141a0922510c70d08a527ee11b8a208e731ce44fd4d5981260342578cefb1ab10d46065835095734dd455c416b805a05aa2d2c5810b49079e17281e6872b0e545784301a71a0c021dbc0d5076d1f4601787d083e703940f9495b8bea256a10ac1d5042933fe1f09052890b160c242482981e220a245dc73d117517d62fa8cfe9a4301ec690489186ba22420cfc19f0255331e3888cc694d71c349534283812a0a0a2aec0cb0ab9067606d819c849f0b941274843892e210a3e8c0210fa1038e0718e24802706f4009406d838601b20f9c1bd03e525964b28a6a9447475c51140b78de602da6accd5d1405355e348861a98df1b8463790ca927327842f1439b87360e6449c4d4b87162ba26a2c2010b12499c085950083070fbc0c14d3986e606ca55cc5a30d861cf497786a715710c6615a831892bb49841e741d983b6076439a416b86e200d400f8a2312ba0a140b580d09a5b14b49b845a583f61692497c581125d2c9659282c298df168c4bb87da84eb09d46378cf30892340268ed49119ca111c7e446cd8dda1a44669453b8d9a14ea518c7110e1a28c2497c6dd0b4624bc3a84d1586f20e1a684cc23240a1cc267fc4092aa133c66d590a9047a14e482e4cef96be4ea2664ca1704060dd41e74c81822a0cf2636c0cb0189316e2f9940307ba433a61dcae918761cca559c7110e1a2aca61dc2f3068530b62c48745211530a65638576960b1c5c5824c178d2641c25b3c10f290d27be34989ee968f0c4407a45a58b4a178a59fc447088631324f6ca0f03c607a44f64b259dda0b1a1b6c6df275e186a157d081055e0db2590d093290122ee1cf85a90e690b16388938511760b1258ec0370046090258cd0d11c25150e18e83891dde4b94717854296170e74068439387260e540684b0987ba432224fce75029233921e8c31d093e0f448f64b07858632f41634b058e46179a467cc1b119d2c0e2738806957f4ea427b88f086db1cf418e83971dbe0d0c2d48c1b02860db401993f29133160444c41e785ce0ba40f345a18e7a2afa243c5a10aee1d3c3e384871dc92c0660d834295ff094c3274afd85a6056219fc109067d159e2c5856695f705148594af98b0e179a57bc09f0b1606ba57ac745040201c20c1c58b03052bce163905d19792bc618e81db03ae47b41a14aef9c5e0d0a576c6e726b52bae13b940895d34fdc399485390a6217ca044ae783c608ba55fcabf0e61250605e80cd040907f60fe81f7209a00640b4894095cb2b945738497092a3622573cfc10936363200dc01b1642125424d8c2c95cb363c7e984991f852b8e17483ce95c34a1485385a90fb52b6e1b9831d072e512ca1d941a95b309dc34d920110e64bfa56bc39d1a392b5655f8ffe959b4b8c77f8d3e853b0de414e4a7da3360b0a152cc1b257909ee36e86e114f9055613d82a502aa2aee1c588fd068a2aea25ac52b096910762c4841c8033006458e4acb803234b2564c0191a292b1e00c8d08918300644604abf803233ba212c01908492af600c8b4693df00644f74931803224c255dc019238114fe00c853e84df006413744a5803212923e8c0190fa12ae600c93c28b9b00642e6400f8032003a037c01900dd2ade00c8d62816700640594a6b8032553a520c019293d28fe00c92b6947b0064a944a3b80323dfa516c0192425288e00c9228942f0064a694a15803252f21f8c01907e1284e00c8f5882cb00640b24a0d803231b24f0c019277d276600c8f5692c70064a39450f8032143a4afc019238d257600c91f092b700647a0495980324e9a4aac0192189254e00c931c928f006497d493980324c1a496c01918b5246600c92869217006495648ff80324232477c0192315238600c905481a3006406848c78032403a01cc01900710a961528a628da71b4c74742a5854a293a431c69519a520461b89096901307a493242a5854a305c45b88a1104e27ec4e081212146299239cc121138115960f183aa854b09ec15286eb02aa1cec250856506e61554728865514c242941fd835320fe2bda2b2c6eb02aa1cec2508c17116e2bfc56d88a1113a213443a85f8854b09ec0aa8a6b182e22dc450883b0dd6162439d82a506e622dc80d858f0b461ce42958397212e42045bb815104e21a642b2880915f51ce656b8af507fe2bba369ce910e0639ca344ca2d0bc5181e0f48b66883b006439e9464854b0ea47f341f98b46432ca34857a82ab298c0aa827b054a07e42c183c9083a422432a8a6b14460c2608f830911e1107613d834503f307e4532852b116e27ec25a89c083f3293c0fc827b182e2904152873b0dd6234c20e86890b1e19ac45b889d109221d4303837d16ee1a649a786b5147a0e8c2db46899cf60df4303c3072a4d107639d86eb11a622dc5668aff147e0c149b58713114213e43e5882715e61cec37588d3147e421c85188e107de04740ef859d1606022413b82a083f309ec0aa82a514d6) (ReplayFast.packedGroup 6 0x1f9c2e444df8efe1fc42a484df16b60862769c04300ea54ac06e8ee29da34c3482e4ec7a3ca1eaa75ac303060e26ca758c1cf03a239ea6dcc3e91a110ade15b83108503171c1408de69607201c5818db89c8b033c8b54e21932a032c8874da1803e3682244cef5091138169f18e209b1f1a448094d8b85ce2dda62ec923129a22d44cb826b04c2051462e4d2f9b9e322c0a38e4491f3516c697844511f131e663c8ec9088a3b1a613cd8b184e11146c74e0380be01946704c4389c613847e6433f9c0a310c2208e02824f43ac09389d9067d35fe90193170e6133a66bf8ce89d5f13ac7ff4eab871a383c9d44ea99ebe137c7b347078cea1c1a6dcc4f30bc5356e60d912f2a392c365868ffe9a5f34bc7558d2f1ab636e2753d4a5292a2dda751cf8b007208ec4ad4e9f8cf61d0a74cc6930bee08e430f4e4189ea39021e4c58307913a5e3758e96990332043714e4d9c9a30ca74bc73b11a53a4e3a087069d23226410794ba9057226c9a7882b0d324a5ca264e8f9c662a1a5f0c5ef14d5094e1298ac684df0ddc137483197c22f7496b454d8dd24d3c450869910621532746d34726b93a263748a628313062485586189d0b162c8d44e8384ae4c34a834e81881210444ec4e7d8dd22a1273aca0d099139ce58b867d1e612bb614e8d3f07de0b8c91b8c328d9f3c3c3678aec9beb025c07a4bf586ea09ba514c237145118ee31d8bf491f7000c47d829b1be939be11b89b09b8300cc18f8dc09cd7031484981429ccb2afc2d793a89cc751ec90d482587f22092730c6eb1cbf1b7437095209cbb0fe45394dd78dce375a319c65b0c653256209827490cb14ac7d3482588461bcc8439095104a163c4328c950e61396e18e837122fa0e5c574454d9ffe14ac2a64db7a0b610c42654c958d323252107c8bb1b6d027604e840d041d396600e8031083252ca729d3c9023d1d3e2c394a30e9e0342508c085142121ae138886a9c9b027c1bc858b25c6390c0d74e4b8ca611843264e499d12429a406c4a51019390e085948692bb3774212451188ce11a4619450982124ed21e6d37304021d141bb87c70a120f34288895c9bbb00dc6ee435183ae0d42720d27d08d538fe39e94c48acf0de42b34bdb86422f6a09bc5fb026d16963a285a483fb13dc0fe4e3d8e1e4d12664c0b519910a0e2c5828293db0e844f64cef871a33ba71dc179094d24c618f8930875b0eb410a4dfd85e61e5257ad24d06cd25b655f93a911e20e341ba873f12da4b9418e8eef072a285c14285e51bfa4fdc165871d26ca49343ca476d836a16ba2a1c38d1526150a243d3730b12121c3b6438987122bd49724e2b86ee5052614ca0d1851389e83a80189c4b077c9e68ab308a5386e39e873124be4eaa580c751152652ec1ce925e86cf0c745808366991f036c6474d3586e20e5c69a90808a77208429d4ac18e221c3456049338dba24ca70ac6711441384645b889c998b52046624137863e04da707d47b226e0d02706c30313e109be1c6826e82cb103c20381649443288408f4dfd8e7e0e2c1e7906f298224622a6c58f0a9937ee2d480d09bef1c9c1654df183ae034229dc53b11392bbe57793ee8f5b1eb423487c69bd74d0c9904de78b0215e26f1c2631ea937860498e429bbf4d94924827508da0552287d2370aea0922266c50f099937660428081016a0304aad4b0b873e2c2a6dbc5c313c20e743ed4bdb873e05041a14bbf9b6e0d0a57ac2a915e92cf65ed8b3d04be2efa51bc307146d214e42993768f571eac931431980a20c62116c22d05d90e3e39f838f299128de1818a369baf0feca964dd59db2394c0a48ca0999b13c43a849138cd2244a63acc7519992756387871113a9372e4f090509b8f1a6c535484f909e220a6e2c02101412c36a6b86a88c67108c31948bf961a22fa6e1c4770a9d370619e8db7a26e1cd26aacd551b6e000a6ded429286d36ee3b982470e6536d61fd8a6e9b67073c39a4c9382e607540eb8734990716b464949239246371464181471c7936b647d8dd687770f8c1dd4da788de31ac0aa4a1987ea0fe450c49f583d627d231ac5eb0c6931ce54988bb0b461d442c0839d251a15024fac1e313e931c6a7c8c52962b022c346476d8eda034243fcc730036051c447483f90fe051c41f494d929a31c462946338bd618cc42386049623008c01b808715921232586cb0d162a0fd41fc8b10961b0fdc1fc8b0c93bb27b44ee42df8e22220a16bc2df05ae3e5a6d2cf0b088a3c1a4a6c94d029605246d64da391f2516c2208d550006368c0be8db498eb112c2228fa498e731cc63a8e109b4737242208dca9b4300d420c4d179e0233f40a48e8299f333e46d084490896345a6d0cd11089a4012638d4dd18e1257650a895c8c533684654462787921a0a312c6250c4e18a47e846259ebe18947b54da19ebe11147b14d3d85de0a2267ccff71fde113c67c4c9f9a7a3c2464f825f1e5d34f67aa8d3d1e2d367632493169b37104c1094d959e6e111479c49458c2a251214ccf131aea0a647a54d8d9f363e642208cca9b13457c1034d83807e00f40014ccd999a10f4667474d81ba07d213ac2750e99347668e8d8883c307846c1946d19c936266758fdb088a3f3a6c2d203262e3ffa673cce71f8907e62c081f89b073efc21e8cde9aff51047ec49678e22259a673cce70882)) (q (ReplayFast.packedGroup 6 0x3d4465480ed1aea137406c880f007a034c03a843b1db103661c18f6b195203c476e80ed1aea03cc7a880d3017a02ec3ab87590eb61d8c27189d706b237a445680d929de3d74226824d1ed1036621d8ca900be00f403c8f5f27323aa4223805701c603647b48f5b1e96176c7898c7d233a124c0bc817d210a4c8c75945db9e3e185424985db05260242456cca91eca00f42e18c631ebe4e6422380571ed222b42498c7d01223c4c14982970c2a320e2ed8f4a98c73d9421d898f1eba3b642268f6889c7138c7b2498982f205f4759810b1311315e2ff815489c70e0c7b58ca901e23b740768d7501e63d444eb83591bd2138c22e8ed913310d663ac876303020d6462b83b71e260a4c531c2171e95275e0de81bb1ece1cbc7ad44e39ebe1d743d384dd07063dac654805f01e23b740768d7501e63d4406980b909c613647548f610b861cbc22b8f5b1d660e8c91944e38eae01e40718f5b0e5e3d9c26f91691ca9137665480f11dba02e45644383995203b46ba803d01e23b7406989d709c63d9c1c1939909ba01d4270c97b029644ec6f444dd87063d7c27084e31ece03cc7a882d51952017c0768d7500f203c476e80d30eae298c40081b71d650e0e7b284e31ece275c7ae80f31ea203b46ba80bd01721174836838320b60f542af8f6109ba126423c880b0ed60c0c93544e381e23b740de80ed1aea32a427180f31ea20b547b289d71eba017c65c875b04d63da423480b916d64e64a0590f120b63d84934829321512dae6548edd16bf1d2c564c97b13bb052c4ee4a638eb21d8c3ab89d71eba03cc7a882d51952017c0768d75007a01e40788edd01a6298c07188011eb606e472a8111159212647b0857318b205dc0bc83b715db0d847a54ac98122023c14b817926463d2a531c0b9017602d427084dd1ebe3d849ea857313c241d24ebcf6529de3d7c27080f31ea20b54654805f01da35d403c80f11dba034c23189d70ede1d8c39c940a93db25ec4eed1691bd11ce602c803d101e185439c8b1d052602442498f1e93af03c476e8995836e06e44b4ceb31053306c72a4739882e275c24989571bd11cb6373889a8d5b2dac39446218dd61cec2504605a15236ac29c460396be39ea14ec675053909e618182370cd609e22f7cac7292600e22b3c7031f5d145e302860304622bb2287ce991f1619ec92844ab9d620832204c23f06223cc21b1c311047e3c8a14ec6910dd6312c71985f308223a043718ac91a66145a142c73914c5093e3498f8b0dda521431083630e5212fc1648d5f050a352c1b18d8f018e0a741274363849e031ca1686dd0d2652147c586ed06ea1f0c87f869b0cc60cdc25594951e92346c1328fba866f1ab46928794853b1554382834712a219c47ef424f8d265214063812b053a1a4ca428de518a6099412d8e01049e37ca14ec6730cc629b211dc9ed13b906c64a380191a3d059e2f78dc6818f031c971837915ee042c0418f45013e059c14e939f047608e46d28d5d2226318c91b8fbd214d059e06392e306f22bdc0858083013e1bb40b38da50812318ca3c8ef506c638dc97b4167818e4b8c1bc8af70216020c7a28d3f03623a5451f8337081200e41438166836334fc1718379018e2bdc7a286ed02d2143c6d74167a226429a063c693018e1bb41bc88ea818f3d1404f858b06f21bb44b493e31e823a142b38491105236440638f8b1d462b1c0b39471190606c43968995041a04346b2939e818f30cc7a28615018d20a67a2858b12d220a4a388f4c8acf3d143498035004610247d1820d019604b42b34f41849203c47a04f4d9b4a031a7a2c58b0dda17c27a0c24928f2102c2924a2386fa288a79bc37d0e6a1ccc2c78699213a0e8c35b4f278946104a792c0dd216d3c7e30a84128bbf1d042ee85870b12177c7288e7b2302535c76c83b31b3619d44a086a89b37366c0aa4d119f023ecc12f8d109e3718fc17993369a8f154456a474f8b461a542c3873d0db21c842bc87510e6a075417a874f13c2025c6a394bb01de0b1a78cc5731e193a2e1ec84990f7e50bc0474e879d161c0c7434657939a195c4e74e7d8dce39f2781ce9b136136b652c83051455324657883a6907f20fc47dc8fb1b59322e03e921c9913324464484470886322a644cf03089e322278bc01d00621052788c6a308f50ebe3a28727075e178a785c06f09ee178a784c23f174a3a76a868a2e8b830ddc376873f1d0909fe1c5836f0d261ccc70b8ae90faa02ec17783cf058e09fc2e04d259c8a1f52137c34504dd31de8478c7690fb0bac43e45f58be617d4aa88411219e3a746924f07888a360a51ac307060628d2780c6c311762b5c0684da5847608e401c4d839b0601d2648cda5192132be7808f071a0e09846574f0784d6097c7bd4f019f62333c1318f529dff0bcca83832924992b46032807f09b2435252dc49b054710f41514a0f8c1a2342151c7650fda43441eb82950806188c15149fb93f6296a4f6ca0f13da07945684efb8cea50b2146cfe7051933e60408087099131ae67c923f18d50a3e7f3828e879b168c1e64b898a564cba053cb89014e2d3a779c6731ef93bb612d8ce09b1f1bb46c74ee79dae515c2e44b9f80a22e7ca8a82bf20693b8e24d903b05293b6e2629283234606b40504ed98c7a4c5a06cc0d915593b5e2688495114d0d7e1af92f696b7) (q (ReplayFast.packedGroup 6 0x2c4370835901b23d8c0698baf0936224c759819d18a230dc0bf8293053637a4789810d00aa10948e883d50bfe513a0cec8931d6602e405d80bd123235d406c8f63195202d44a98f5101621b7c5d780c51caa051c0df8de90d5e3dac3978f5b05a60674149829b052e3c4c7a5828f20f9067606c8f6300be1abc7b580b101721b7c5d780c51caa00f40ce898b1ebe3d84939863d101d224e05c80bb017a24646ba80d91ec6126c05a89531ea232a442388710ec23d943f385c720ea115c429c55f10a5211e05886df0dc202ec5d78293052e211a429c5c91ec1211e4668f4a8f0b32a41ac874b1aea03ac4cc45db89a23d822cac9891bd102c60588f6488571e14759421798ae100a058c5951aea085c7af80b106b202f405d80b51952057476e89531ea2176c215940b108e1ce47ae4847846202d405e80bb1dba254c7a880d91ec610ac32a803d06b20f5c429876521a21fb43c5829508061abc3798635108e2f9a429c0b5017a02ec4a98f510b8e00f40698871011e0a4c14b81791e960824459930e8e73119c30a81548bb7124c2ca8d7501b23d8c24d8f5d0162125c9388f6082bb35d4654803d01b23d8c269835901a62ec40ef889301ea13843b287910f4a201440c82f70e961d5c2ed8f5d02ba14341dc8493092e137675994fd1ec1057603c80d91ec6134c03280d3175a16c483a855f09ba125c7b085731d6605f40db81ef02ba20041bf952689bb034c05c8957011e1f7c26e45db8e961d643f587570fe200f424d878b12ae167c0524595842e02c407580e919523d4427084e31eba014ca05826b1ed2119c78f80971289138e0758f51195203647b18f5f09a6034c05e80bb1e2a188c35786a91ed5138676e84e119510cee3588f50842f2ebc05e82171ed203647b186ab1ed602c4397833a842f118440340b181b23d8c05e8baf1ece02c42d98edd1eca03bc7a882171ebe10ac2308ed9086e09ec832442b81b23d8c3588f68842f03647b18f670a0602e405d80bd01b23d8c2d98edd123235d40778f5108560a4c14d82971e263d2c10b8852885702e405d80bd01b23d8c2d98edd123235d4654803d00be03bc7a88f6509aa0d6406988710eca4344407940b05fa43642ca878b08563d74311861508ce19fa058c0d91ec63d9c1ac80b11ebe138c6ba89951dba03bc6548f51007a176c7b0894b05f2323a2edcca901de3d442ed80d91ec613541ac80d30e72143440b940b0ec621c4149829714c51ce606c8f63017a124c24d873893bb44bc72a49959952176c06c8f6309aa0d64069889310321434249849709363d847ae83df196d224e0ef835901722772420d4871eb9176e03280d91ec613541ac80d31ed6176c7a880ef1dba32a44208f6107b6125c2868cad1032205c44988031e2121067b585db1ea203bc0328841132927763ad8b5e9083176c7a880ef1dba06f465480d91ec613541ac80d3017a1a847718f5d11262064420850d0b36124c2af93de91270d6405c90d10eb6224c3a589dd1ca9265676e807901b23d8c1ac80b900261d5c5b545db81b21abc7b144e381623d7c7b380d91ec603ac7a884e30bb6214e3578f6a8bb73d9c7b080e91dba06f40758f51195203647b180bd0176214c7a582cf0bb622a2429c0eb0176502c15692a28bb7188c35444e381d63d4406c8f6309aa0d6406980bd175e138c28686af0926176c7b54739a2a63d72271c0e91dba32a403280d91ec613541ac80d3102a26540758f51017a2ebc16a8f6b09c6176e24593c51621138e0758f51059e3d2c16a84e31ed502c67b385db10a63d840588d7501d61ce47a844e3812e085ca0540b19ece176c65488531ec202c41ac80d30e723d440778edd09c637a40a5818123fe1d2a271c0d91ec613541ac80d3017a27b43af881d09c527b61ac80b91a4a1d2a429c0d91ec613541ac80b918c6206440b875b0fda200c3b188531ea203ac0778d751dba32a424b895713da1d2a692d16912f5214e16a82cf05ee32a44cc8f6b06b203647b1865506723d74021849507b21edc201826510a5318e1ac80d91ec6034c2868497092a35d47ae80eb1ea20b5463145db81b23d8c7b385db1aea03ac0748ca91ea2349435786b10e723dac7b48f6106723b5c7ae4d259952017c76e80d91ec613541ac80d3102a26560008cb3197225ea000c05f103220543ad8013000201d239cc0d91ec61abc3588f6b1e3a3da22edc0d91ec63d9c26a835901a602f403c87391caa01840e388010bb51ce606c8f631ece135406980bd017602d439c8edd225632a47a8805f132a347e6598cb998363aca631c6b11ed60ce47b4499586b203647b180d3102a1434357880f09363dac19c8f5c929732a401e805f1ea201e406c8f6309aa0d6406980bb092e323c2868293052e2054a058f4b196605649878eb306c23d6a39cc07901b23d8c7b384d50e72004c456c05f19511ce61ac80d91ec6034c05e85db902a138e286849b1eba49fc7b2435986b23d9226ecde913123d821acc359017a137493f8f5c89bb03647b18383889632a21acc0d90c510aae4ca876e849b03647b180bd0926125c8a98f6081b3034c5d780f301da03c47a88d751dba32a403c803d00be0e0c7b584dd01b2099403a8f130876275c407894b049a3d7c9cc87390c2a0aac3b18f4b1e4e0b3c7b084d90edd09361c18f6b01e6) (ReplayFast.packedGroup 6 0x37a47b38f6112fa3aca08bcf5b01b601e440081c5038225a206cc0551dba48847ad808d1952017c06d8079001e03640bc8c650ec21f9c1899161059a0b8c174880102b23d2c7b581c503823d9c3428e551d663d8408884c681b3015476e92211eb60234654805f0936036c03c800f01b2205c40a880306260b3417182e9100205647a58f6b038a07047b386851caa3acc62c8f6081b3229c2d88d88817f3d6c0418085010e23f47598f4b098a0d3449f40a5995235d47a880bf0fda32a47a88d75014a02fe24d876510e231f43578293052e3c4c5318f6a814b3d44654849b00924344407826b281602fc0528f5f1eca11843578ed91ed502961eb84d3085202943c584030de6508c43086af0c6902fe02a8edd175e051c7b28e55017e3d7c2308113226200d408a80c9a0ca10d205fc3d7080617fc4689130816344c472a408d89ae13547b58a131ecd0156654805503be25ec89e81df159101560ef8f6509c23d9c0a58de912f6042406e8baf0dc21b7c0588d75007a0cd418e831f1eb6521c7ae8101017e3d7c7548c6d19723d9c0de80dd02fa3d6c01e8f6700be03640468f4b05b20152046c0790512543c1498f6b011a0b8486b40bf82122ebc0a18c1b017e3acc0be8e8b1ec20f94939905b084a392c789950f01923d2a080c109290e3d7401e843b2732112c82d8f6323de306c7b090eb1d6605e474540d990823d6c01e807900be003c90887f321a21d8c86a808d05a60a4c1898f508163077c0a58de9224225ea02ac34d00f6165c3c7400f816a015476e81171aea32a40808179001e052c6f4804f024d003e08b8d75195203ac7a8800f1ece015476e80d91ec6034c0ce8f4b01620ab4a05419d837a16cc26a836b0f4e0c1c0fa40b1822e35d4654805f01d63d440078f6700aa3b740de80d91ec616cc26a80b10dbe1b8406980bb175e08ac14488cd06ba3acc7ad807b07461eba080c117020235d208bc00f1ece015476e80d91ec616cc26a835901a6088428688170ec6045c047803d1951045e0ce8de900aa3b7408b80b902f205f4215422181b23d8c24d824d1eb9067606c8f63001e3d9c02a8edd0b6613541ac80d3008a06040f98f5d049a50c40474055801e3d9c05880bd017202ec48c80ef1aea3d4402a8de9033a1e441108293052e211c7a58eb3038608ac144817f01f6474a110c19d0eca02e405d80bd123235d4654803d022e03647b180d324ae34c40488f5d1ec2124c9ef419d80aa37a405c80bb017a24646ba8ca901620d643ad874b028e044c72a4055817202ec05e89191aea32a401e80ef01621b841ac80d91ec602d45d7810d00aa0674110842507aa2664121823d0bfe18541498f5d0936495c3f78402851f3d6c4488f4a833b03bca05405581de015208bc55f033a045c759828f1aea05f40bf8edd1bd203bc14d805580aa502a14dc0b10abe067408b8eb3051e35d40bf8de9021a476a147c0b10abe045c759819d02f203a476e817b1bd204346174117833a05e405880b9022e0c740b7419d81b23d8c0078f6709aa02c406981011aea01e40ce8edd01de32a47a8805f007a0a3c0898e5505f2540c7598847053602347ad8afd0ec10be601e805f00f21e4c3b3919305f2023214dc0ef1ea232a4058835912ee211c0c58897028e37a2089c11322610a3e0078f670162071c0e4859483e7126ca188c64833b003c7b381bd01b23d8c2d981df0162034c05c819d03e225ec0898142833b003c7b381bd01b23d8c2d984d50f42057641e859a820303647b1800f1ece135405880d301d603a46548f511dba017c08083351eb60e8c16981f31a3e1e82080c0d91ec6003c7b380e91dba16cc0758f5119520d6406980bd1caa25ec45587a50f421d6c26f8ed30f0a3d7c3578f5d246a18f47b5400f81620d6406c8f6301a6067476e8739001e3d74654828f1da6010c3ab87590eba1e343b187a710a63acc0ae8c6521d207c46ba85b101d641d47a8855f0746056c7ad8101053505760ae8d75033a3b744298eb302f637a4058810d09c630ba429c00f1eba0d6406c819d051e32a476987570fce138c0588f630172045c0b88c3510a505760078f5d06b203640ce828f19523b4c3ab87e709c63b740588f63017205f40ae8eb31ec2045c0b8855f0b91138e2718eb302f2003c7ae80b1033a3b7439c835901b23d8c0698ca9051e3b4c0218c510eae1d748748d750f1a1e9c07581f11ea216c41d190751eb6157c19a815b02023952271c179001e3d74058819d1dba1ce436f86e106b203647b180d301762ebc654828f00be3b4c628875b1aea03ac2718093012a3d4446693d51e963d842688aac801f003c6544739837606e42cacf5b05370cd472a400f801e3d920aec1810b29038e4518eb2801f067476e829b1caa06e4147805f016203647b180d3131e3d7c269815d01d6014c7a887390eb62ab47a5822b01c601fc03d8f611d66045c00740e38162067476e898f1ebe05740758f5100be0a6c72a81b901b23d8c26980d3051e014c39c875b155a3d2c07188911eb51ce6058940b0f0a088497940e3833a3b744c78f5f02ba03ac7a880d91ec6134c147805f06b2038c3ab940b0e721e1214dc0b1022644da147c19d01621b7c05c8baf018a25ea0cec19d1eba3d942e385570aaa119c844419d816a02f405d89531ea202e448c8d751952)))) (q (q (ReplayFast.packedGroup 6 0x3da47b285c5298e277c0648af700da00e201ec0270b1205e42d8808902023d7465480a51dba00f47b1812908760884314871707ba10c4a63412981aa00b43a581290eba3d9c3d3890c807b00f4759819502023d740138baf1eca118c45784b70826184430b899a84573d2c1db8f50807b029476e8ca9007a03540808f5d004e05e42d8802d07721e943d1875b0ec61d2c047843b0926532a110c5890bce4eac4c78628814b05e4013818b1d66277405282071ec632a406a802d0ec21d5c981874b1ec210ec82d8628840f00b485f41018202073e06a8ca88203009c7b281011caa01241f781790b6200b40078ca918a23d8c2eb8edd11561e943d1875b0ec61d2c8a5808f27323da424984e721ed04067b2802702f216c40168109226e3d9c6548c511ec6175c76e81bd03e21e943ad81010e95015e3a580d5244d009e013811b00ae11a47b2405780ae3d920d1c4e900863d7c0028061005a003c06e81b929ea452c78a87570c4a1e34400872f059a3d6c068837f03ae4a24759417d995200b43a589991336437c6ba4027804e3d92094c0e5005a00f43a587590eba1d8c3d3808f26060ee424984dc800306f4072802d1032206c000875b0f4e1d2ca85874d1aea0bec78990df1ea1001e7b4841f195200b4868875b0e9601d46ba80071332266c43d862505d243f2013cf63004e32a4095802d02523d7476e811b087605e46288d7503263acc03d81b702f904a608d846700af42242ab40279ec6046c21d802d001e068c7ae805708b232a47af81cf108a04a48248f6701ee39542a480270431073e7b18ca901c23d7c01681790336062c6ba8eb3007a1d2c3ab87590f1a1d8c047930309263d84a43891701ee39540df84df02b653dc7b341a3995204ac0168179033631446ba417d81ca00b40078ca900be010ca9590e90eae1d741d087a703e213fc40082cd05fe0c5c7a8411b8aaa3d92086cad129da0b343508f6b0e5e4fda064c10f021a0f745d780c880db1d9c06e805f00f6124c0078f130fa220b413283391aea3d447b584b925a60c4c69382cd232501562748522805b3d940368d751952035402f8079005a3d8c02a8edd001e175c08d8207108a06d40e781cd1ece3d6c72a817d087611a422e84631ed23d7c7548f5d0a920f5c21390d121aa0b4c16c8f510eee09720bec0551dba003c0168f630bae046c65382068237015476e802d1ec6175c0368d75195200f406a800f02f205f470285250a3a033c26784e709ca13ac249858b1ebe3d847b5808f07b61d943b090d10fce046c23d8f69272e0a347a28626833b53bc7af417d805a3d8c23480551dba175c654880f1ea23aac710406d995200b47b180551dba01b40cd8de9028e39547b28eab0ea901b60168f6300aa3b74007806d040e02962eb8f6480db0294654402d995205f403680551dba003c01682070ba23d92016c02d014b015476e81cd014a39520bec00f00da015476e817d033a08120bec05502fa3b720cec19d00da00b402a8edd03f632a40d190ad1ee237a400f8147028639520d1cbaf001e015476e802d00da06740fd874523ca040c15d940a833b015476e800f00da081c0bec1cd1caa00b465480a5828e0292036c02d00aa3b74007819b1bd232a40a38e55039a01b40acceab041901b601680551dba3d940d081a3001e2ebc2ec872900da3d74029919109824ba4a05406d805a015476e818d1d6632a47b285c71ece17642d8806d1ec21584773406d80aa3b7401681a3175e06843948ca901c2066c6f4818d1d6603ec0bc806d1ebe134c03284b316463b1c7a5940b0f7648847ad411389e202fe3508f6a80db00b402a8edd00da02968d08de880db32a40368f5d00aa3b740a38e551eca044c8988035014a11847b480bf1846064205fc0551dba32a40a38e551eca01b47ae8113226200d405284611ed22ebc72f9249032102965d78e5f089610d4927815480db00b402a8edd175e0f748d08de9028e39547b2811308b2397c86490ab1ed641943558f68805b00b405f80551dba48841a0402d814a3d7402a8edd175e32a40be802d039a050c01a801f0a7a182c20c402d817e32a40368f5f00aa3b748978de91aea306c759817f039a050c016800f1ed205647b0811703231aac7b5417d80da3d7c02a8edd225e37a46ba8c1b1d6605fc05f81cd028600b40528f5d001e3d942338f690ce205647b081170c4a1944557870b190e398a0acc663108501b602a8edd225e37a46ba8c1b1d6605fc0e6814301ee02947ae806d024f11647b2406da3fa416c7b3806d1ec1045e17484f1203902fe05f8f6481b34d444ae40bfa81602fc0528f5d19523d4406c8f6107be203c02c84670c2a08fc20b8d19273d036605f81791aea02947ae8ca91ea2036c98187650d5e26648688f6b08ce185419c867f1ebe188c8b340bf814a3d746548f5109f21abc3588f6b1ed20ce43148f6508ce02fc72a81471bd235cc30a940a817f119c48b82851bd102961c18d7509360fbc27c80551dba029406c80c1244202fc88740d980aa3b740468ca900be126c06d8079175e48847ad80d90526495c3b58763103a229c2d88e21078e0efc08b87f5036a07343b78e5505b2051c1548de9033e1ca208bc0551dba0efc1e3829324ae1d847ad808d175e07dc50b811705b20b841548f6b0e524b9c50984f10322) (ReplayFast.packedGroup 6 0x23476e80e31eba009c6f4802d001e03dc7b180e502b6033426784ef1ece01b40de85b303e205e40bd80a31d6632a400f952b02e21d5c2af815c82b7056c07b8f63011a3b740138de9020205b47af903927aa157c759817d914632a20b6cca901ee3d8c080815b011a3b740138de902da16c422b877b1d6505b601680f71ec6038c7ae952b0eba1e9c269806502b6023476e80e5010e009c6f4800f03260344166816d1d6615cc246416d80f606dc0bd8f2482b7023476e80f71ec60394016800f1ece06f42d9806d03e205e412e406d81c63d74016806c8203038c7ae843b087a416c7af40f7811a3b740f38f64811b3d94007815b1aea023427284a9051102360718f5d1eca021c016800f1ec632a407080b101ee3d7c276927320b611847b481011caa023406881b52681044e2af8490811b003c01680871eca3d8c07b8f5f09da49cc82d8461020239540718f5d195254ac3ad80cb1ec632a4070805f001e044c7ad81c502da02344aa8e131e9505b67b4833b1ec5044e7b48f6305ea0642080c101203903de01680e31eba32a4a9587570fe21d6c070805f001e0a5407b8e5502520734759807b0226070c0e08f671eb60e74252411389a6021c00790d5059a044c06840f789a63d94058802d01c63d74654952b0eae1dfc3ad80e100be003c10c8f670b8e115c2528eb3059a01ec0df90d48163009c6f480f701f202c20adc0e302b610ec82d939882b7009c0718de902b63acc0bf8ca91eba0134016805709260a6a0adc0791eca009c6f4802d0252395407c816d1ece071c0ad83f1059a05f47af8ea90a92073c3b8417da6223d920adcf65025239540b68f67038e009c6f480f900c201e40718f5d005a003c7b1800901b605e40ad84d51ebe13b482d8acb0876118416690af02f9056e21e84d3022f08642a487890ff64842071cf65004e37a401680e31aea0b8c7af81171ec6002406d818102fe3b747598ca90c52360c3ab81291caa137c0b68f668253044489841179eca139423182a881c7038c7b292d308ce118c7b18f6909e20642071c4af22a5013e2e58522808b009c6f481cd03a6038c76e4009801226640048f5119520bf40948059005a1854022889705260a5c641404593be18a2004c2fd02b60a4c004843b0c520f748b8906c8013056c1498ca905fa04a402c80271bd2013c07d8eb3010603e472a800901ee3d8c06d8045005a003c02b874b0926125c3ad8f6107be283478c821f1ece3d2c26a822b1dba045c91d8f6b1eb607246454129a81604a40adcca9004e37a402780f91caa03ec75981d301ee0bf4044802d112e10ec31483dd20da44c48b88e451f5a34dc1bc8ab0809f013c7b2412985260224007940b262a0a62027c2fd1ec6009c6f48045005a32a40278f61092e015c21d8629089e263c7b4833900863ffc2a9404f99520bf47b180db004e37a40228089005a0b8c7af86291e0e015c3ab875909261dfc3c69059024a04a476e8503009e3d9c10c8e552262306c08a824d1bce400a027c027005a036c04482e31ebe3c1c3af881d09a60f7c04385c7009e115c0ad41299ec6009c6f482fd07de08ac0948f670b62115c83f86c91d650bf67b18f5d005a314465442f9808615520adc55f02b63aca171c45920b508862eb82211db90aa625181e7140e3b72115c0271bd206042d9812882b7009c6f4817f01f61d5c3ac878d0ec608ac0ad429b804e37a4759817f195200b40078f5d18a23d8c7b284e50513175c291422b804e37a40bf800f038607047b38f5b09de2564496822a849b07340acc00f02b1079e65484e5004e37a400780dd03ce1d743d3824d02f206046ba825d8146008c245424d89ca003c2918221805a16c42e181f1037a3d9a0f3c0dd004e37a401f84e5005a003c03a843b0a4106964ab8d7483371524414404380860f7409390ab0d8641b20c9c0271bd200b40ed81d103ae395476e8eb302f622aa021c5b11ec6009c6f4802d1eba3d940c981b5195254ac07080c90eba3d843d3905b08c2010c26a8f670b8e075c76e8eb302f607c2021cf69005a3d8c654952b0ebe20742d880c91ec2229c35884931ea2010c81c41939eca3d742d88f63005a003c65480c91ec2021c276905b24e60344230810183ce2662064d52b22b63b5a027c4ef1e1a4f842498d7501b61432021c5a5222500f62de85c523c9009e09580270b6200b40bc803d1aea066c0c98edd1d6606dc0278f5d00863d8c07281f100db1e943ad952b1951010e0278f5d007a35d40cd8edd03263acc0db81a5004e05e42d8802d001e2ebc654804301ba07c43d2875b00ea10ec9cc8f6509ce148425e88ae809f00f46ba819b1dba064c75981b7034a013c0bc802700da53bc65485b1005a2ebc06e81f10f4e032478982651ea23d945bc88ae819346e425c8baf19620ab45cf8f511e963aa41b5406d807a35d40cd8edd03263acc0db807b02f2009c2d8802d1ec603940f887a50f521d6c40e806d1ebe019426990b7195218a4a8580a505fa3c4c18c8f5080db32a401e8d7503363b740c98eb3036e009c2d8802d02f23d8c07281f10f5220743d2875b034a1624007806d2a163c4c8c88e4f014a0c644cc845b2459029624984af0bb61432036c3dd007a35d40cd8edd03263acc0db80270b6200b40bc8f6301ca07c43d381a5009e020421d8221089e)) (q (ReplayFast.packedGroup 6 0x5c0138de91d661584364879710161efc1fa817c80af009c6f4800d1eba013400b80011ec200b402b8eb301f605ec2b0808d0249015e07b80a500ae39547b285cf0b6201140138de9001a3d7402680011ec2005c26d81bd0b1e01fc0168ca900be3c9486a81790eb638bc03a8577273214d48f740579eca02942e785d50b6201140138de9001a3d7402680011ec2005c26d81bd00fe00b40078baf01f22bec02b877102f235d42a48f5f23de00d401183e702ea028c1d480a0814b01140008f61001a3d741ec80271bd2013400b84db037a01fc007851d0a4a124c2738f5f00ca03dc86a87ed27321002046c77d0d91011665480ad004e37a40068f5d009a00047b0801709b600b405f843b00ea1d5c0528f5f1e2a137c7b28e5508d202340228f691ea200140378624817f00347ae8baf017e11349cc8f6909ce10dc31e8f6b100e0b8416d828e817f00347b280ad004e37a47ae804d005a01d43ae87a70aaa08840bc8284808b00047b081d308fa0112052c45d1ec9023600782d3059e0b547ad8f4b1ed602148d5400d802e06f40138de9005a02340068e55014a53543c187a501fa0b3405680be81fb005c0068e55014a009c6f480f900023d8426d81bd00fe00b407b8770814b15240ce400d814a10ec04680011ec2005c26d81bd00fe00b45d78ca900be037407e8eb303a603fc7b48f6529de00347af855f07b638bc0bb81011e4a2b442d8859121a210b431186810dfe128428e41018106003c16680d109d63dac17082db15da3d6a006d4ef1ebe03f475981df001a00047b080a51952037402f843b011a005c26d81bd00fe00b4792876f0b62200c3ef84930a39003608881d30106009c00782cd01a213ac7b582d505c20b6c7a88f5b1e9648dc1b0932306ee003455840ff888e067207ecca901ba009c6f4805f011a00047b0801709b606f403f802d0ac21b243c9878d23261e8416680bf83de0e8417d92371ea1029604680a51d66020c05f81d3195200047b0801709b606f40138de9005a003c02f803f01ba01d43ab875d0fe21f9c08287a7059a07c406884eb09ce3dac7af83db1ae253b42c886a308fd02fe00b80271bd200b472a8ca9007e037403a875709be0672052c01700023d840138de90ac205f2046c0271bd205e40c085bb1ae901b60bc80a524f9015e24c88f2802f3d947b38057011a18a47b3806d001e005a046cf6700da009c6f4802d001e0234654803f01ba01d43ac8763017e13a42e1851f092612e40d240bf805a009c6f48ca9007e037403a87570efe02fc72a80f90372439a05fcf67011a00246ba8053010201b453280571ebe00047b084d907b600b40138de9195200fc06e80750eae1fc421486f300ca01fc0078baf175a2ec40ed80bf036e1ce40dd8eb31eb604444708f6b07c618ac01c82110e8e03f407f86d529cd02fe04080011ec213641ed87f10852019403f800f10020b3406884f7017d00260138de90302002207bc0dd19510236007808d09d201b407b8524811b00047b080571ebe13641ed806d1eba03dc04681010852019403f8f6301ca0aac31182cd0d424a6c7b5410180da00047b080571ebe0f6c26c87f321a2206404685b10b863d8c07284950a1902363f580271bd201340008f61001e02347b184e90a3e124c10b408d8fd6125410b406d811a01b404680f79eba00047b0802d0b62170c7b180e3819232a2046c43b00023d8402b8f5f07b6136403280271bd200b4007846308ce3d8c6548f6901ca00fc03a8005000e1d5c3f8877f085218944708f5b0376384c7a5801903ae076c7598e5501f6439a036c43b00023d8402b8f5f09b2019403f80271bd200b40078f5d00da13a42348ca91ed2037478a914b000a18943ab89d710020b3406881d703b63acc72a817b034501b67ae843b00023d8402b8f5f07b613640168f6301ca1254654952b1e2a1d5c3ad86230fe21f9c2e4847b0abe1a6c7b5872b09ee1db4086405780023d84016800f131e3d741ec80571ec6039424a806d087611846548f69010f19aca27406d801e0be402bc4f30b86453a000c0271bd23d940468edd000235d40c08009262200046ba808d1dba009c6f481810012038c7ae804d1eca00b40f3849319524e6402b4001811a3b740438f67037a03dc2548f63010e01b40bc80f709523d8c0468edd010e3d9c2d984d501ca124c080850d000232a2043c0871ebe023476e80271bd2416c65f843b1d6632a4451855f20f501b60468edd01ca00b47b3806d0b6607c2043c08d1dba03dc2548f63004e37a40718f5d005a05ac759807b01f606dc0bd812302da05740ad8087001e0b3406881dd1eb60b641698f51054e3714145416d804e37a40468edd02d63acc0bd81b701f601ec0ae815b01ee12a47b184b101c63d74043802d001e30cc0d6837302460b3406881dd1eb60b8416c87731ed5048e269806501ca01344008779024505ae0ae80f7096612c47b28baf02d6065c39485c508ad05ae0ad800f010e05740eb80d10ae630d452e801f01420e640b5415d81ee12a47b180e31eba10f4269808d1dba039424980271bd200b47b3806d037a16cc0f8850d02f6206475990d103361e2a0adc0f709523d8c0718f5d087a134c0468edd01ca124c0138de9005a13bc2418f6700da06f42d981f10a1a05e40bd88151d66137c7178e5481ef) (q (ReplayFast.packedGroup 6 0xc9459185ee80eb272c752871100ea02341d340878e1e021c4e5408d83d63a944e28af103be1c44450889d104e213443a8075138e167c843811d07de023404dc5f913850236388889d00ea1cec43a87130f964b8c4d8808d09f23cdc74d408da5c626c42ce80890b26047a043c8a11076209c83f936f07de04742c8911b201245cc0a8847509f212540d489c3013602542c58eda80eb274c338845313a501b63888a8307f622844139087151d009e8b88026809714b402540658ce21bf202bc5871c9d01561cb8366809b0d145fa404582ca19da020c041008a0154365804c808327ec183804100ca0112020c31100da015c21d804d00aa01143788e311982135c37b888b1cfe0c441a38e6f1f422f2c33e846708c2188c6658f991f36380c020860107ae10a43f98237046a239c3a481350a66399c4408c1b020e3b1202bc05506221a0c02b406d868e3e7a032c237144d011651a80550622011433e8057868e3e82022ca35009a015437e88950fca01144fd83ab0622188c1a38fa11f3e1a0c233846108d23e647cd8f9d19961fa42698d811ac6052c0a48df92242399a022ca35047e011202ac6710099013e26b90b6809b28dc11f8e9d008b0c441a38f2280870bd41cf80d0807f242c01cc5a30ea20bd43ed402d8aae303a013c73f0626285493d4017871a0f3a009c73f11e9003e3ca88dd001e004c68d82651e91004e13582671945003e7dd8cdb04d23cca006d48d1969001e05d82e92a7d00067b28007087632a400680011ec200b422e846108b23d8c7b48f5d01c212541ec8086800f004c7b18017000e3b7400791651ec9004e0008f6100263d741ec8ca9005a0384225849518ae513a00bc0131eba32a400680011ec200b427384f31ec63d9c225952b019229943ab859116b5004e08d801300860032009d4ef001b3d9400680071dba00240008f61004e37a40079131025204544228eb31ece15fc2b084a6801b001c76e8009039a00047b080271bd200b40bc8ca9007e3d9405881291d6600342e385d71ece3d8c31481c30ac20384705400d800e056476e40099caa3d7c0008f61004e37a40168ca9007e003400480131ae1002600680271bd232a401f80091caa03e40008f611ebe0f6c26c8065000e3b7403f802d087618a42238f651ed20d5c7b580171ece071c10c91e90f021e2410888030ff611ec21693970d461dc406f80d51ea235d4153919e802f001c8218edc801b00e465480091caa3d7c0038edd0a923d9c7b2800d0876410c314400d800e3b742e381d1004e37a401f80011ec23d7c1ed84d9005a00347b180e100ea1d5c3f887e729da1f7c00b847a801b3d7c0038edd00023d84016904f001a157c25c87df1aea20143ad874a8073009c6f48ca9007e002472a80f900023d847af83db09b2001c76e802d1eba4e6408b8f671eca171c01c8f63209e157c3ef880521a21fb4a7684030cba17fc7b4846902a900e60038edd03a200047b084d9005a54ac07087571e2a1f9c3db85c9002f1a6c2af93811ed500360038edd0b8e003c02a4009804e37a472a80f900023d847af84d9000e3b74016800f092600247b1800d1eba4e6408b8f6709d2013a009c7f70ff641a43af80ab0275003672a80091ec6124c0038edd1eca118c9234009892600047b080071dba125c24a8d751eba014c27e8eb300120384654400989f2009c6f4802d195218a401f8075040e1d5a003c8ad002e00347b185b301ca00047b084db037a01fc0138de9005a001c00990d50ede42dc3d0878321ba05e40bd81f51d66029400680091aea01147ae800f1986014c0508f630002005c2c78bad17620f7401c8e5500ae3d947b5927f0d5e03347a8902f24aa086c15c8a228073003c00680091aea01147ae805301420a4c04081111c5e497401c896506920d8410891191e95001e0228f5d000e013472a808d014a2c247b582d500da3d42052c00d0c521d6c0068f6301ca009c6f4802d293a32a2046c00d001235d40228f5d00a6020400b8f630b6603940de858f0002009c6f4802d001e1e940f881f502f205ec17f80a119863acc7a882a7056a04447178c2927ea15da026c2cd001a005c7b185b301ca06f4016800f009a3d440368f6b00ae1e0c3d28d6680af009c6f480f9008a3d740038017005a015a036c2cd001a00246ba80451eba014c0078baf05c20b6c7ad8f4b264a0a9c26084bf04e60c52026c00d1ec61abc0268f6a80af08645848f5e809b009c6f480f9008a3d7400b800d1ec616cc07281bd005a1ac417f8f6903ea0ce43d28f5f0f060862003c017001a3d8c2d980011ec200b400380e31eb9001e00381271ebd001e0228f5d000e3d92022c0011ec2005c0068f630b6600b40714007887600340048d75002e3d8c2d980e5037a00b40078467000e1e9440c806d03e1003600b81bd00023d840138de9005a00347ae804d008a3d9402b843b08ba32a47af80dd00ea1d6c5684057808a00347ae801700023d840138de900ae35d406b849912ae1d84456810480af003402b8f5f2732029202bc057011a3d92052c045004e37a40068f5d009a005c0de80011ec200b407b8ad10eb601d4654408d8002003c5d7808c814750bc23c408da3de0f9c011803509ce023498984bb12fe1c6c0cb8175255e0282046c4bd07864b5202bc05700023d840068f5d07b2) (ReplayFast.packedGroup 6 0xb0408386970c2207845728ab514722b1456e8ad915bd041e2c085a30aee1b840bc85510dd616c42af84930d9a13140aa920719d2309c01d808f0ec21f9c41e859b038e1b4c3ef8e70820b254451b8df881cb365c2c0873d0b4622dc38988850f9e219c0728aab1a2a04140b48b27217a33340fc4105823e2934a4b827c81cb365c45b8883104622743ee8a8b122629c454a908707de551c1e685151866297ca5d9427145d02b654f8a95020e29fa033c06701422732033c05d021a019c4e940a180ba028463f81108143017404386910dda3a9439f89cf0142274c71a888d015a160c9d982df137902b64e780a113a638d44468ea5297e2722050c0a100ba22e4181810481433a94056805d014203944de8711139e198c45c8e8d020b26c45fa834500b903964e7866300ba021c34886ed0e7e191c9d9827f0b0626c44e4870f1d1902b67bb805c8143274c4e780759a82047a02ec08700ba274c0828a2080bb017405089cc80bb017439d89bf010e4e742a888b7026a049a02ec9c1137e021c183805d139601d428384730c42267a02ec087137e270402e83070236273c4e28ea5015a1cec3758587138e361421180e5137a0ea40ad831117a5039604388b90b0e0c1c3888123139241fc05283ef0e06083c0f0405d8236273c4e28ea5015a021c4e0805d139a1a444df8117138e06242118c0502b6039474b854d1361039604389c70a56270402e89cd0d22015c2c380ad0e7626fc1bd8f0f049e03941f7830718ea20c20adc087138e161c39d86eb075220ac4d841179d4a270404380750c42045a08dc9c100ba046c4e64135a17a01d2056c67313810176334805c810f021c4e6810d13a6028602e80ad0cad021e08689d3026a270c04380a102b3422439d832901570cb41988c3a810f04344e98087023502864e78e510e8626fc331830702b626f4388815906fa02ac4e08551014105665bb869902b21ad20adc397063a04ec5bb88cf068502ae4df887d015505663a992db138904ee7da8397063a22c408a8602826b04344e98675139e19ec4e089c30a0219544e287ff138d04a639f9418824f3a9464889ca823727044e3811b13863a944e292c7104622dc441411b8cea504433a88b9053a00f204dc6750e09017608689d300ce046c02e810d13a6049c2a8809a824f26fc2c38129060e049a094c70f11322722093c10d13a61b9c052c71325ae1f9427c83ab03be4cd204dc10d13a6026c08689d3138e270405289c48237043408d89d2822f272c4cf89bf116e291202ec05d013702b44e7405d8dce045c4e0809b136201742a88899139208dc387884e80bb01744e1409b9386026c02ec05d13a5026e08b89c11cee195404d4117937e196c4e18a9d10aa21d4055c5010df5019e1a288f100ce1cec1c68eab1b825252033c5ff00ce270c33580aa80cf019c4e089c7138a14aca2a89cb0dce045c4d88e970792267c4e4870f0b22092c1fe9384822f19ac18440678876045c2ff865b0dd604a44d8812700cd04a6149812880cf019c4e541298bfe271c379811f0d360374319412786ea02ac43189c281371b9c08f88b70136049c4cf872d106604d434c8fff0ea204a44e44135823e4f241188a6f07de22dc373889d10ea1cb442f85ed26c629ac46d86b30d6a13e4138847513860bdc94191a482531cec375858f138e14bca898cc7138626f42c383a8824f026c2f688b90b123a5c4e389c3024a1a6477089c10aa2351c44c858f0ac62722092c8bb1ffe2ddc3a885a7073a0e5c4b1412391722a4c3a885a306fa1a646a383a513821f8433988788237047c04dc9cb0dce1c3408d81230d3223c45bb89bf06fa2274774884910ea267c04d873b0dd6234c78141238bda1b9c03a89bd11720d145fa8a6b04ee26c208dc9cb023e17b438686e7072e0444375873b15762ddc73d89bf0d32163c6488397063a047c7f392cb29ca0c6c4e4815122ae270a086c11f0e1a19c4a2e89c680bb01741fd89c48157273408880ab01ba271408d810d139e51541a989ca815704444e680ab138a0fec47886090d32215443a87010056272a055c111139a124c4e083f7138a02ac209811b047e19fc79e411b821a045e05589ce822338544e9410d8bd61cfc1ba83fb0c5e216408689bd07161ccc34c908110d6047a086c711253d041ea89811e820b19bc32f86671382273c71989cc807b39dc84486eb0be61f1401e85f5020a187462d908506520eea082cdab215214e477f90ce81f717cca4280fb19e100f63e285f315ae39dc844873d0e0a22ec3758efb0d26312c62d832d1dfe39ec10592c519a200f46e5410180422d2207fc2850f86108c4e340fd828a319a07dd4a90c3503e618e8aee81ef517453240e585660e1a071c3931f55037673789cc81af3a7479d40d5840607ec1c786c301a103262248c46817f15d480540b18dda305a056c9c5010e047c4e0866910ca271a03ac9bf00ea26f2043c67928aa271c3a18087137d02ae4e080ab1396019c46b89cc8157271463f89cd138e2704336852b0156270c42d811e815719b437585870be239bc6bb406780ce2712052c73b104902861d089c70142155c4e98d0d068e2fb2050c9c7010f1bac4e58ea50e76021c046c8b7074d021e03a89bd1d4a271445c81df15e2021c1b989c9282a50ac0b485851cd24ed43da81af0066))))) (q (q (q (ReplayFast.packedGroup 6 0x145438e8cf900ae06dc0e881e70e3a1cf458b867d0d5a2fbc1a3838d0406056c5c9823f174a2d040a580dc83cf1cf40688b170cfa2fbc1a393a9071a23c42e38ae283a31cf42d48db31c7d06de28a85870e7a17742d3867d029d015e28a873d0dd639dc2a880571b72079c371846b07c606dc11481d083cf015c2a88039261a3a9c0e8c7090d2a002c11f8c9e839f03c462741c78c7a47ec7ff41c385d2362a0e0ceb121c106f638888a08317062c09541bb837626744d981e9137506ee4fa8a3313e506e66c6800104be337a0dbc6eb0cf617f437141ad860e292a07bc671116e03da0d2ca0503470fdc72e419d873a30ea0cdc5891a29064e2a8939c83231b6413d418d86f237820adc74502b5062601c8ae0830317ec57f417f8be63bea0bec1d506bd05d6374853a82db52cc266416b840207f20b4c6d71265057e1948dea82bb01644a2415b81723322093c5512301048e33a861c807b19d401e406d860e0292026c11f02460114492804d0dca1c34961404d809a2a9a022c11f008a01b4550866b02b901b652c807500da2a8c183873b0dd6048c3498c4b07de019c54181270fba15945018379282a41fc54b412782461a4c0368aa300ea312c54186e907de14ea03ace15154d012e410883500950116022806d154619cc3358a691c662a82022ca5914422a9c183812714b20114091406d8cc600fe03a803f154e1bbc0b4403f824600fc550806d14ee031c5018075149229640ad8a971506533c033412794921c4454186e91f22411ca93406d80ea29240368a59060e29a42808711024e1aea01fc6e700ea2924388905f00da29a401f8d3a80eb048c1b88623023e04dc63b8aa680db01b45538a59060e01d2036ca590c46048c0368aa10cf61a4c5418a8f0dd21bcc29588b7026e292418393190c32047c2f481672a4e0d2c80f406d8bd6188c091806d026f1cec72d406d94b222dc18380670dce048c524806d113a4d9c53b87dd0a2e159450141359b2a3262091c15f154e048c52c88d502d628ac1818134824705ac515811f02462a8c3318ad9078a29247f38af08247047c515816b0c622a840b6867314d238cc53b870d15061ba49a584fb1106208c96d87c9151e048c09b9087021a3f9c9558277149105b608f8a2b02d618c4550815f154e19d41d0831106061c345ee8e8c82d7047c0af8aa714561a6434d8aa30e761f143998aa106fa09e43358a492a4a0e2c42e82eb14b1057e338811f0e1a057a0b4ca490dee538c445415b8e76160c37586910e52249414e8aa3151e056c52c837706de1d0c74f8345157e23c41e484850ab629a4515842306061f547cd415b924a0a74551811f0d36056c09b415f82be1be20aec15d14ed057e3788a8e82bb36d4541415b95061ba4386815b269e3a5c515415b874219543398a6902b619ac550415b818e38cc44f8fe7145636b4551823102be292209bca8314062a3c45b84b5139504d645b86b5024f21d47c88a82824722dc03384b5150501161cb8b770d320c7408f88b7060e1cec492837106ca45f4138828715d2048c3ee887507561ad43358673154229a457886930089048e434868b0d7a227208dc6ed289104161b7838b11820c74080d32706cd03962f2954a813b38b42258e1880b7332c3818cd8807f0fe454140398202168c39e873506fa0c3c9ba80390ce23b7c7128e9080730404072805b007e00e43a886a70b461cf439a88990d860c3c9ba809d2196075406889e1023652ec48c8951020a35ac140837b048e00cc00f8d8f048a23ec51741059ad604042d1809d0e7a00e43a886a726ea1cd486581d50d86039401f895101a2046c637805b0e9e4d9492688b4813b00fc44c8127020a1564080853700724dd428a809d297644c40914105824e039402d803f00721d44353873d0d860c3c9ba81350a16034408d8104826b14a4072803f12a229344b38a8a824f00fc1878346820335bc072c03f01c9016e01c87510d4e4dd445d805b118e0402091c2531179040601f85591131016e01c8ab9025500fe01c86c326ea048c01f812b00721d4436185a30e7a1bac44c855126ea1a9c45d80d102361cd4091853f123200fc6378d6f053a3b7c242805b0d2a1f0490393090201016e01c93750d86048c01f85a30e7a35bc14e858111763b7c2a08c6f0ea21a9c48c87350a7e1bac187824706f608fc09b84ad1bbe016c56341238072226409186750ea218fc38188bb26ea160435394bb13c21b0c2d180d1023639842bb8ee51bba502a091c0390b461cf43a886a711764dd4a5d89e1125e22642a885810dd61cd48448327065a2c0c327411b81de03cca5d403980722c02083cb41180611045fd4039a6ea168c39e8581020e046c0ff818b0af600e4406803e823704ac08341179c2a29fa086c0db03e5041e083810d01cb3854072410d8b461cf476f8c72820f4dd42c088990072175c3a885a30e7a3b7c45d8c730d5207fc278857b031e063455b85811c9e168c3a880390d5213c445d88990e7a3b7c639947102861544549830f020e3a4c196810d1d2e1b34088c23f0f2904366c2810d192a0552086cd15021a185c3ca410d84ea29946578a61111e21fc2a48eb519ae3ee2083c5811c9e168c3a880390d5213c42bb86e11176226439e8edf18e651c40a184cf0aa2361418786550e0644fc6948d4f266e) (ReplayFast.packedGroup 6 0x1cec4f289db13ce27ac4ea852b060e108c9978f9b13c6443c8cc92370016161c24085e2811b065401f843b0119065663f80a5868a0e340cb40a1950200fc1fc8669116e1b3a046c743068a4ea41c688f10cfe18fc707404f909221d42dc81df0d6e0bdc094403f807e011670a8a9e807f299c012819914ad00960468a990cd60c1c1d08a810dd2011433c8a9b032a04dc5618a471bae29d474b8a01004a00fc2a885870149011654c83a115021ba439d8e7700ce01140f582c5148e013c5148408811b0e8454086e90326028402281eb011906661c68743068a19e40cbc73b0e6a37047538e0e832b1a1c9b38a5680b7016c66a418786e6520a0c2c507252210843f1416183d23cfa098d3b5025503a6074825f04d63e12074cde31f6d036e8e2910a819f19c44a8407f99423d1c2228f4280fb13a46f84019917623c41c693a9157e1d141b792e5063a45f400c815b055d01ee439870080f31a3496d88f70ea64ad203bca7f1416022c51740658e4a1304a8e8e4303650056032888b023e1c34136801480cb019400a406383c6019a00ac07b00fe00543cc883300ee018c48f4015802a04c44834015802a01ec03c88d9030a061c0f188c480ef4a2c2b4852f12e1018e49d8015026200e446c8907009a4a4c0f4879d0fc64a94949879f10a239ec2c794b8802b24ec09881e5002a033c7f34015819e1cec06d920900c6005473d94d71b760e7c03b80d100f601f43478eb901d60cb416e401580c6036c067807b00fa05843478015032a3a840748da90949065603e807b1d7601ec03e83111d6e0e8c18188ec802b01ec03e8063019e036c0b0868f002a3afc3978ec303ba482403b85af0b0a06542be809501a20b9c3578eb6832b3344375807b00fa1b8c1938eb882c31cec6dd40638e76033c6dd80db02c20a7c22b92090e761bac03c807d1cf607546bd832f1a863924a0a8195031e000c0318d6081b7033c39d807b00fe01f406d8dbb1d79036e06780db02c31cec37581970332080a06dc73b00fe01e403e8dbb1af9033e03f807900fa081c06d8161019e08446be8d211cf6535c8f39284842f1a4c6254211a412033c06d82070dd608443478e971cf605f42444211819e058406d86bf1ffd033e0b080db040e01ec03c807d019e075c0ee8d211aa21afc5bb40cf81b6058410393dd019d082e1938b76819f1bac69090a725ee18b401986e30b5e01e403f807d1afa033c27b84f31696082c49541618c42036c0b083ed091e0fac7da4161840e01e406d807f00fa35f4690836102c2506a105cd9304ae35e206dc3790dd61cec06d420786f21bac39d80db040e245448f807b00fe1c3c945883b0dce2282103c9270416081c04f850f0e7601ec03f807d24160bb475e420b8e76081c04f86eb00ee01ec03f807d0422482c75e8b8117060ab4105817f1256059c4b592a11319082e03b86eb040e1cec108807b00fe01f410589810a9e2642108c09301320de428588cb06020ac42d5836907320342105c09f0dce01ec03f807d24162e0c44d8d0f106625d49458984840f1cec0cc83790dd6080e14f872883cb080c0f242058072482a101c379040507960988907053e239ca4183731202245438886e900f201f4a024131826224ec48a86eb03ca0a7c61688d884070a7ca4141e5830e1e6c41180672722246a0c3c07b00f2061c0dec12100cd04c60de893b123e245414f883700ce048446c837703ca24442c5813083cb01fc03d8ded07ea3e4c4878e9f124d06f6026893b0dd61cfc14f8e2b11b201ec03c807d00ce07940c287990f3a1f3455d890106aa1b040de41fd8c7e525206dc29f2829028e2c185f08123036c24b80a3012107ee6de8d2e83f32bcc16141f7a2660b2a0fad46104590176026805d15e207944fc41f3940a08dc4f8407183ee01c20f8d12307a507be5b2872883cf296c92b41bf843a32f20dbcddd1879053e0a791fa83431bac6dc414fa8a24812093c12b2216234c6d540e7817644e2069c617047d0186468910a80af24b455e404f86e2425c1cb90811dbe075c7138732804f161c28a843b09261cf401c85b103a2015c36d86df018a009c39a87310d8e178c0be9221064e0bd458b867d1d963e8473c8fdb1fc23a0c073806109aa000428682d119662052013c0570a2a1cf42d38027029e19f4093804f01760c9c574404f80ae14542c385a7004e1cf457c814f0cfa049c19481d10072013c06984c50986468c2358919047e48140118f7121e6002c64f40d380ae161c28a85a703a2009c39e8af9029e19f40938405081a034c39289d901824dfc8608ae881a7161c67c89d8809f49cc2a2846a804f169c2e380570aa21cf42c385150db6074436f80c5162e19f40698327009e009c0a2c0c115d1034e0698e08804f1b6c1a383290be208fc013879481a739e477c8063828a019a027c6db0e7a00e42d880bb01a63a0c57486a900c605f44488ec1064e39e47048fdb00023b2c77c8fe3037e05140bd82d7009d015e28a8057036e4e0c36381e70e4a00e40d0848083cf06dc093805727060ef42c385150e4a1b1c0e88039040a03a424041b78b0e145402b872103a239ac39e8039187606741c68e8328cd015e2c3851503a21cf402b81b719a61a547358041071a30ea0dbc0570a2a161c39e81b70b4e2c5c33e87350bc644d45f741b78b0e)) (q (ReplayFast.packedGroup 6 0x155a06dc671000a195438f86ed0dae1b6c375951b2216036c3278343021606345578c21008713ac021410d805a032c003845d167609ac5ec402d819600b422f845d181d00b6065843b00de1c7c39087150e3a0434098846f02f21ab40168b7f0662074a0edcb07047d074e00380df81be2f7a0bcc00717be1bb4a8d80df84be2f0a016c00717be037c6018147293a1d5c26f8c130b8600b2098c0cb087601bc00386ed0db61c8438a86eb08d24d44468867d0c4604c40998347221605e40e981f119dd074e36d83b3143e23ba0bccc0116d2051c6918c0c826301bc065846916fa001c1988bbd04be2f62086c0cb168211a459d40cb81ee54dc06586ed09ce041e6ee906c810b016400386ed0e421c7411f8ddd24da106c25c81f680df1bb43758b3100de2fbc341846917d501be003826b1791001e0378085000e1bb437586f5168102160868007010a54dca778106810b001c086905b0e3e1c7409880851b6d04c603780070dda104c083410d800e54dc00386eb021a1564607410d800e03dc37584470ab23002083c00701ee1bac2ac8bf9089a303a065c10701960d6c59a40cb887e111c59940859832130a037d537000f001c00e8085005e020466e9348800f01bc0038a3d01de4512003c06f000e032c0bc80ef0dd6444c1a38c1d041a461c5f8810d16aa54e45ce825b220a0002086c6eb068e2fac2d8843b08c211a423385c718862fa40868be481971bac1e080ca80df01bc0ed81d31652019c5c28131052d074e003806f0dd61bb470a8e9d00ce074c00386eb03de19545458a9514fe1b442f6811e83df1bb43758aaa83a714449718b8f1676074c0a48b7c83b71c7c39095391e4101be037812b0dd62c7c0a0ce1512a101be037806702561c7c39087150e3a05045ae81ef029205561988b588283051c0a58155171501be033812b0dd605040378557171e052c5b441418db61bac6429125068d01be003871f0e2a04ac03785e708c2178c37686eb03b644dc0a08033003e49b41a3827d09ee285c70a8951043109f637686d70dd63522037c0070e3e1bb436b87150dd611a42f08c4f03b601bc2cc41d38e3e1c8460d850882832e2c38f87210e2a1c74598827d029645a40f7402d8dd600b2065c201187d001e70a86db000e032c066911305020f041da912b067904c65c2871f0e42052c1458b6103a605040984281800e0a04142c6ed0dd64b82140c6eb00ce1c7c39087150e3a2e4c1448b7f03a605049da812b12a21ab2003c6eb051e1bb40038e9d0502034455f8316800f1bac14786ed000e0a0418b828507824b845f74285800e0a14140c6eb05ca0c2c1a38280850b1bac033828f0e3e1bb439080d1052243f4468910b1e42050c1428951050d0a4638f86ed0e2a1bac5d28ba3162e155c2178f0b1edd001e003828f8dd61bb405c80bd01de0a44186828f1c2a019c74e8b8516520a5e145814b22d22d82148c0ef0172019c3758347171630740a5827d22d2309213fc64f162d001e37686d70dd645848b8831304fe001c58b428f8dda4d4450b823e85171bb40a5814916b201845b7427d84fa2dd2144c14916810a1e58f814916b90a163758b7f019e2d62140c6db228109fe37686eb1e1109f65988149171509ce3758b1684333a745b0415586622db207bc0f704e60864536815504f700e401e427381ee055439d82730aaa026a139c21914d909b6932940d0fb9086610c8a4f01ee0c1c33188b71d124e9481742679d62353210cc0f70c46029207bc0f714e1068e6388b3f043101ce2a88155150a00e4050870f0dd60e8439e8067060e01cc13381a32a6a0d8a0d1c15511a6104c0d18cde84cf075c4ff425d82563cd40d28dda82bf0dc469a815f00a9094e1b8929c849f1c44521424b994a2b9405789a2836f161c72c851519f105ae00c812882031c3c2c8824b1286167a00cc0190201046e18e8af482034ea41238557071653041b788f107a20c747778367020239940b5856d02be18fc324896d023606dc6d3424d8826015e02b8274848f02949d482470e8618fc4784247868a0e3470740d7847e035a122c1af278e06ca11bc73509ee1cca11ac73f07224584038415b8d860e3c1c58e1711fa056c6fd4229942e0c34114422b8d860e3c28c89e1045316a451d42218e7e1b1210dc5ad1c2d021e04389fd024229ca10cce1d1892113c71140e9873e454439a400d81d200320fdc39f17b6180a07ec1fb129a3224227844301fa3122108c1e1115e339a103c6ed1989080e1988ce6802b00543e941e5802a1dba0ebc6e715cd07567d48cce8333367c12b41958b4e06c2046c7070e2e4b7a02dc1d503ae39ea02bc70303c1006e6d7930d0521002e005805b007e0284339808d159e260c39d83112226391402b817b0dd600fc21d89e900e632340f18a1b0b123a5c1bc8b0f040a23ac15d81b3110e006a02dc0a1011a002c5678307007e19cc4f4807300b505ee0378a2c801700f4046873b007e10ec6c2800b032a276c46489e713d6108c33981990622391402b819b026e26a4649817b0e0604ac71d8e2282f726a47828ecf02f604ac70f4199807e19cc1838198832b065454d41998ace3ec20cac03f001610ec6c28a8d007e01cc33084231a061c0c683400b807e10ec6c2800b151a2a6c211807319c1002e0468197073a0e5c01f843b1b0a) (q (ReplayFast.packedGroup 6 0x9d62a887411e0203dc33f8d7f04e90a1e1948c9e824b0a1c5088ad50b52169c145828902490a3e1b8855c8517246406880ed26690a1e508828683ab10ec0ea8fa901fe3102143cad50b52169c3a08709050e03b40688c9b05130bcc64f428799ea179a0d8c741036203dca2882c12686327a142c7231bed06c645d803903620e5c4088371026e2ddc805811a83630b0421d82810b4e00e445d81b10176006a140c5df1ffd09fe01c800a8003000485c411b8002046a051c0010145006e000801a84fb000459041278002049a0fcc00103f107d600081f481cb0004072400f8002003a07dc00101f509ce0008efe84c7000476842618002320212fc0011cd5096e000950684ab000474140d980020362116c0010459089e0008dde843300041dd4211800223aa106c0011e9d07de0008c2c818b000406241ef8002334a0f3c0010be10796000838483c3000421241db8002201a09fc001027d074e000924c839300049b241c5800229020dfc0012359061600088d282f300049034155800214f20a4c0012485051e0009480827b000472b413380024f4a098c001204d04be00092ae82070004081410d800241c2085c00127650386000822681bf00041f440cf80024792065c00107c502de000905c8143000481a409f800240da042c0010e5101f600086e280e327444fb406f809a282c52694e11529017e00088af0422185468e40458b06002a01fc001185a0804032402580021d14469401583c203da005c015008a002c490826e8017295c01f8a9b01422a6402280250016235a01fc11f060e198c34d86b510ee215c01f80b7151900ee33080f68017002c022402d8ec60792014c50101ed0056022800b002a295c0268029009a00fc1838185135100a601f8507060e11ca00ac2470089001e27a91ea800300ec0388015005a001c37687210dd61c74014823f058e02140008b3916562cb40378b410d0610ec311884b0f661fec3578b450c7a01f2000c71d000e1c84376823f160e00841638ddd11a2188c375805f2a8209ac12f8bbb178600045d48683013e01841a38b630296051c5de8b8716e2119c23083b3226e2ed45db8bb31782134c14a81c91631027e21d8bc30c46027c5da952b0eae1fc414a8bb70c7a1abc5e2409f8dda277c6158c3d176e2ee404f9167025e1fec0658b62810b00ec00386ed002a01c401686eb17ae2f1c5d5806f17be1a0c04280cf179d032e3af949c810b188c003808517a20a5409e87f8810b001c06f403b802a00b400386ed0dd6021411f821f224e0a4c936803b00b2032c5eb8b2f17562d445e7806f24ae126c2258bdf054603dc5e880df88c22f62065c085043e49b402c803b0dda08fc149912700e2005401686eb019609ac12f8bbb169a2ed45e1925709361a0c1518bb70d5e18f42308c10819700b40429127043e49b402c803b0dda08fc1498071002a1bac59c8b2b16362ccc03786af24ae126c5a08b45054618f459a4085802a00a203ecb3529da0a5459b402980fa00a4594825f172900a6132802880fb001c5978b9904b62eaa038c015000e1bb4375867d162e037c5a04015800e1bb437580150cfa2c5c9a18b4117be01c400386ed0e421c7410e81da802b0214142802d02160a1408680e100fa021401680cb0029038601686ed0dd610ec341954881971bb411f80cb0c7e01c2065c0f70dda08fc36b864b08ce03843578c10802b1bac376810d00fa08fc04282850c4600b4098863f0d06032c21d801517fd04c6aa4846d01ed04360428285005a19043248c090d5e305203ec085050a00b403e810b96822ce431f86af168901f60428285005a01f45ff8c030c7e1abc603407d810a0a14016810b0c7e552407b846d00fa01c2085c293010a188c01686ed0dae1bac32586830876042c00a810d17fa0a543f9876324ae09945ab81bf174d04363578084802b001caa08c0b17ee0b5400a8be9065a0cc45f981c516f5042e03e80cb01c309945d040cb8d5e09945d34085850a188c016800717be2f5c59786410c7e03845e88be3088a032c5a88bc9065a0cc45e68b7305c2071400a88a9010a2f3a065c00717be2f5c0658b990dda1c84375871d01120b2c06dce151d39033e2338bd88197001c37686eb00fa1f5c0df823f179e00ec5a8829303cd02166158bd480fb01643eb402d819e021437686eb0dea00b400387210e3a1174065807d01b613ac08582cb058603b436d87210e2a1cd41cd8d4e8217021401680070dda1bac70a8e9d173209ac59440db88ba021432a86ed0dae1bac06d407d88ba021432a86ed0dae1bac03e80db8c962c5a03ec45d01960214002802d000e1bb436d87210e2a1bac38e872f05e623bc1e7804105960b0c076822500fa391a065c0850caa1bb436b86eb04fd021604280cf08d2032a042c02d000e1bb437580db0d06021206dc6ed0dd61a0c5a040cf805a2e8c0038b3b04ca2f62065c02d000e2d04042cbdf00e309945d2402d810a00b2037c00704c60984597402d805a195403786ed0dae043403880cb019e193ca8d8154819f042c01640cb80de00b408680710196195423786ed0dae036c0988b1e80e3001432a80070dda1b5c38a86eb162e033c7b7864f09d60cb412a8347105e01c40684131aa36193c085c6ed04e5036e0998067028e052408580db0255042e3758b5d0bae) (ReplayFast.packedGroup 6 0x16fc6ee81430f6201cc4688655001602bc0644073800a01547ff801b230239440368ddd00e600e4003904f0b7e2ddc19686952706132c33f92f50bf6194a036c00700aa3ffc2df85a716ee0014728801b0d261854036851929662c2a036c0550036001c7ff85bf0e82066c01c8693025e324c0c980f7000a026c7fc8e510c2a413c2d38b7723021954384800b0e1e1484197812b039e368c752806d13410156003801b000a394401c874100aa02cc2df80c30136064c349819b0c1a18540978c9303ca03dc7fc84eb23021c2435480bb0a42132c09e82070656313c6d181d5060e2682064c1710191030e00d88d11bba00e4061905301b1030e00d8005016616a4468814300aa02d6627806681670154002800709d61c243a087db0bc21c8c39381830166146c58540b3800a01543a085e1000e39448c087db248a006c0598ddd11a2545c33f88911a560722059c0050e82001c275809b16190156002800709d6006c3a085cb0ba6535c56a935101361aa2003c055000a006c728805f1bba01cc0038ffe80e71d040a7405f8e82026c0c98d8480ab001401e801b00b200147288615048600e4131403d842611ac07b4005807a170c7ff84eb00be006c01e85d70b9e1d0406780af025600e42a885c300aa3ffc27580f7016a00143818f1b01661484079890500e63b7c6498da3143206e2059c0b3007902d620980b38d2a06dc10740af86f23c82002c03d0aa203dc0028a050cd204ac2e187db21120cbc2eb8093929a019a002c12b0036154401e85c300aa03dc0028c531c3211047114005800a00f42e187db0aa2083c844832d02560014a6d817b116901567ff8d8529de47bc76c8643143a377201ec551007a361436191e3042e006c2a8803d1b0a1b0c083403d803600e4131855101ee1d0401e85d10b8e033c3ed8055075e0de44a080570126017e13d8b0c80ab00f400d87410ba2033c01c82630aa203dc1c380ae807b006c3a0803d0b120de40678f20807b006c2a880f70e8200f415f80cf00a20af415a82ad0b0e16f459280bd049a1f6c2a880f70036015c02f8f1f02920cb44618b0c807b006c01c82630aa203dc02a8057007a024a02ac01b0072098c2a880f700aa02be02b8093882601646d085870d2a39d202ac12b0036154407b829300ae185430790891912068c3e18661003a253407f8e8724ea366200ec8bb0189006e01c801b003a02f407980eb00aa161c34a8547037d015602a85510036007407580f301de02f405c80931b0a478c82d906d241a05fc01a8e69015e162465540af8aa203dc01c8171015e1c0c12540af8072002c04e8a05034a19a468b8d550249024e02a855101ee006c00e80eb01e603bc18680b90e82015c2099251210a521c0bf819b1412050c00481a30f860cdc34d90fe801303dc3818949026a002405780ff1dd9015600d801d01d603cc07780bd017202d40e18741083a4cd458287270592024ca28872700a9024e0498d8523c6040a049c0f7266a1d0457c803900161c3c109908529a254640a188f9189e268c4d28b89134d007600d81c3003a1c2418b401d8036007439187270b7a35a47ff8093019a2ada049c7230e4e35a40e18a3b2226034200ec01d0e82030c06685a7046e05ec04985e3075e0de44a0401d8aa203dc0e180b3003a00c4836818d082a148402b418d83ce0c5a059c1c301a208a48894093a9ae3ffc3ed8741010a154404980d101660f0c71f40939ffe1f6c3a080cd24423c2a00dc0390e82284404982c1050a06340c88d470b423ffca6b80f7032a13ac27a801b0bc6152c70b8267049906565088093050a0b040c681910b421f6c6a3828b12b238fc1078520832300e42d48194831b06c428d818d1ca2024c1608a11050a02ec05c80bd23022b540c881370072006a0c8c741040a0854397832d032207d210acb770c6e18fc0628342840b00e418f832708724fca0d8c18d142202ec20e80930361063604980390502154407b8093058200e4005818d0bae171c0ff87db1ffe0854102829121123b646748c790ac23f4c67184451f8d063605e80b901260a14160803901ea170c3ed83ad031a0a64148c70305210a660958fff001642246528b0d02fe18dc09280c5015d0a46844832d0f2901ce0398a52850314646fa854b069d04964d789ab134a0ffc4d140c982561da462789af135626948df89a28127032404987230e4e0b0c2c485871422010c45d81250516169c7ff8e410501049604987230e4e161c16180c9024a02ec02ac0392686015400d428b81a2251c9ff404381da16fc3ed80431ffd04963a094550d86026c20988e50207515407b86c31ca2084c31e86390c822ddc0c8889100f9032604985870e4616f42e794d70192154407b80390e8235fc12a805700a6104c14b94ae8193024c2e785510b0e1d04361817f08260a4204ec09d11be0324626409d813a314a049c12514221d04049828b0d2a025c10781d10206178c2d380d1053237f464d42998e063c0458581968517284409280930aa21d0414481d10516178c2d3829100a6104c928869302fe52bc75382978e06502a148c0f700ae361454480f700ae36140ed8291114a0a56381864128150a46354863d188a1e52145c24712f10a262a885c301da3abc29040938aa21d040cd80931d2e104c13a85c30bae1484a6b86c31c35)))) (q (q (ReplayFast.packedGroup 6 0x3e0048027003e006c2a880f700ae003c01891fa801f070c01385a90b4e034407580090036171c00f855101ee001402b920323f600dc01a80231cd2010c0d4800f00da08f4091400f8036009c2a88009003e03dc02b91fb1cd2480c00780050e0619d46f7823f03e60972004c005001e002499d80bb00390026004800f00361544a659085004e171c02181a8803b006c0078551082649440048f17004e532c2de85c70b4e16a400f800500721d04068801d062203d4029814904f608f45748ea702fa4cc4392829706d9007600d800f0aa2002478b826e8013006c0138551001e421489b94cb0826263c2e3801f000a00e43a0801d017600fc02a90a9001101569cd8b46807f02ec9cd84132996483c07a8311001331fc12a800900d6422200ec01b0aa2003c78b80270b4e16a4068801b004e003c2a88005210a00e42d481710322169c060801d007e0e3c052403f81c60dea00ec00f0036009c2a89085226e104c4c785bd0b8e007c07b81bf0c22017a007c01b004e171c00f8551000a1d0402a80bb001e00744c781ab007e41443488da1226e0e74a6480f712e6017a01fc01d004e00e42a2401d801e015400d801f0aa2009c2de85c70b4e03dc01c8741007e0074261403f817603dc392855d1926007409580f71db6008c8368056801f015405d801b003e1544634800f007e1a4413a403f801e006c00f855101ee31ec00ed05b00ad003e00d802700aa02ec00f855118d216f42d380050e8200fc0328053001e106458e8b0b1e02326c34c82f31c1e1c0c19b400f80aa02ec3a0801b003e154463480270b4e16a400281c316163a047808c9b032e067434c8703003a050c08a8223001d019600d80270b8e16f4032801f0072120202ac01b003e154463480270b7a171c2d385a90072034402a809500e601942404073812a1314676859c80ab006c00f855118d2009c2d485a701a20154039801b0e06009c2d3801f0aa203dc002823f00fe480c93f905b098a03ac14a407f847e04ac09a81f3129101ce02a801b0256009c00f855101ee001411f806d131e068c50281f30cda01fa036c23f0256027450281f30cda3d1c650844b1e79017e09580fd00cd0156348805500be4224208800500721d0407d825500d6098c11e406b8f2a2ba41d8831080bf006c013898f0256171c00f8551007219d430a860b003a095400440558d22006c013801f0aa203dc625920300ad009e7ff87db003e006c2a880f7004e015c3ed8055065a006c381805f0aa21d04a6b801f000a088c03584130b0e178c81f879480d7006c02a87db071a0cb4381800500be088c7ff86df0dba1a64927833680ab017ca6b8fff00724224061806b0c160152035c05f0dbe006c2a8913f1b42015202fc01b0aa21f6c7ff838d29ae001401c805500be42240ae83110186502a02fc703064e01f410c8605210a355c6d040558036154400f80f70fb63ffc02b80279db24324844832701bd007e00d80050072170c3ed8fff00aa007c7349053004e051c03e910b064e0ccca0540278036170c3ed8039003e39a482980051ffe015427586df004e017c31b81d30221017e00d85c31ffe13ac58640278dbe493c586401f803e006c2e194d70fb6175c035805f0036170c7ff84eb003e009c00287db00aa173c2eb855101ee00e4005870f0e820a2476f81b303521c940bb8189210a01b40398c8512461c0c51a866b129901ce4dc89b7171226d202fc05f00cd01b66258b0c80bf006c2e1801f29ae1f6c2eb805f00d701ac040820e80d706a4035808313c1017e00d85c31ffe13ac00f80050fb601542e785d70aa200e41448521036606a41d6837302ee06246d5883e804f4dcc51d80ed24cd007e00d85c30fb6175c2a880f7003e422419780670ce6253200fc01b0b863ffc2a880050e063b6400f802680ab0e343ba402781ee07946c68e0d067d007e00d85c30e063ffc2758551000a009c0ae801f08320234586401f80361c0c2e18fff0aa2008400f40279ffe00dca78801f83ca07f4a05401ba302394402a88bb00da2ddc00d916902860314195801f006a182c31b8179004e106a00dc0050e1201b41888e7b00aa22ec00d80b300e6027c2c385bf2736394407a805e80e702cc0368b771ca21c2401c87d900e6030e31f825480e746040368b77186201ca059c06d16ee460472888bb0036162404f8c3103fe017e64f8b7727f618fc02f409f80da2ddc8c0805500361c2400280390e82179c3ba809f1d6a3cbc06e809b193e02861798ae8813f327c6278cff04e501ce00d8c9e80db00143849181065a006c1888c9e80ab4604728874100aa01cc0368d7e80e7015400287090622460400d874128a20a1c0d04055800a1c2418888bb00361d0401e805501ee514428d851300be327a036c6c30c7a082c0ed405f9d4e09449db4055a302394464f8203065a0ca410a8c3a808700e402d9519031234e40b8401b9ca2001411f86150036017c01e401b800a39448c0823f032603dc38483110c2a184c3a0809b215248fc552801b0142027ca4187db237a0cbc003401b9ca20014384823f0622064c07b861521521d0404d923f154a36ac9b480390e4e2b542d4904f0286001c82981e0800f313c75a40058e82006c00380050102010c067400580360014728806d11a201547ff8b7703ba00e4003904f0b1e) (q (ReplayFast.packedGroup 6 0x1542c7936f103e20cc332815102a623fc01840b1806a0d24013827f0dce1c4444d885f01b6163c71e825902a211d4058869901c6331c848803081c7169c2d4873d00be326c06840db8692009c373816101632bac08f401d806a0d2401380b100fe1cf46c7805f00e636ec06d801d06f5036e2f9869104fe161c1a4805f045617040a081d10062081c07181531b6102c61a48d97023e01cc0b34047807e365c450884d092601bc0588f79011e011c01a8e9b093a4d2a023c4930162365c44188230d26011c0b98d6c811b018c02140818b1202443878d970e261f9444287530e32036c0408a5315063cdc87a408181221c3c0468d97113620cc0408d2d023d036e2c480910e1e365c44d88330102023406d8164816302c402641658a062a0a06dd239092a41fa046c58b022d02062c4809100aa16440264079914220ec03c402b801e3f9a014c0811ab1006e0b28fd28013006c00480db047e00d41818e7322e21f54478401b80363ddc047807f162e036c96e867d10aa21d411f803506064eec739802900562c5c8b0814100ce036c0468de5078245a46ea401b8036005e6cb8016828305c4002814082e7198c03f40298052045a0b8c11d0402499c0b880eb044105c61c6801b04021d141bb83cf062643cc0fb41659fb215847644163826a3f6a0aec5871271018e0ae81650062018c0b141658e1e09fa0b1c0171e7e00d20b0c27f0e1e1cf434c83f30e6d057645b8017006a00c40b0804c802f00c40ad8117023e005c007804100d2238a00bc00f008200c400b8043269a1f7413f88090099005e0ad800f0082005c9a68849022e4ea4037c27f19f6013200bc15b022e003c020803102a601bc01f811f06ea1cfc02f8477202220e443393a100fe1b0c06a8229002d01be00780410e22226c419806e82b7003c02087110062226c419815b03ce011401f815311d24c2a0adc00f0082056c018934d0fba0134404804282b7003c02087110062017c2c3873d04fe002402180550a5e331c2c787db11764aa41be89e10d1103de22880f682af10f407b4149888603da09ec44101ed04d622280f6825f112c07b4129889e03da092c44701ed044622480f6821b10fc07b4107889a03da081c50701ed03fe21180f681fb19cc07b40fb8abe163207cc55f0a7103be2af848c81c7157c0b940d98abe429a005c5790015035e2bd800a819315bc00540c38b5a002a060c56b0015028e2b8800a813b14dc00540918b0a002a041c4d1012101ee33c81c680db006c11a40658e760682027c0050955012e0ad85428073001456d402d85e2096a00cc32104c1003e1b888b7001e027402680190146010c01f802d006207a4a9e402d801e006401f88b718aa04742cf80548033002c01f8d9706e2003c04e804d00aa16440808031009621242da93d709f2077c12492e308ea0474714400f801e0154016804d0032023c08b803f00da1ee2007c117005a013400c8e7f116e047c02f84770016003c0218607259600c2016c117023e00e400584770032023c0ab811f0032045c01c800b1cfe4bbc02a858f231d006608b811f00321a64027804d007200b4977800b106601542c79512809f01ec03f80190d32045c349804f1042011a027c5030026010c03285f30d26017c3ee8875018606b4779865501ee3e2c50e864d0c960594196842f121249fc7eb402d916e365c44d40198d260dc400c804d042200b200cc11700be140c060873f00320e2c70b8129046e163c50b804f043620d404140c1822e140c03d807f0d26019435b887510420302061c043101200c2060c117008f015401f92c7008d01ee08b811f0cc61a6c3118371072e0c74840825304e21cf4900807b009902ce281804c80f3402402a4047a10e32ec07b402780f21a644788079023e1a7c34e829300e60104388804d0926015c02183051b2e1c4c80b868d0fca011c74d8161222e0e040f6802680f30a4c039811f00821c446cb803f060609e403c808f022e1a4480b8e8d17c208c432a948500fd02c62818116801f0dbc39f821b0716006400783ce815b08b40fc40a58b5a14e204fc52b00a9027634a81ee811f3854555406f9c2a01ba046ce1501ad01de70a807681073854056407f9c2a2aba039ce15292d01b670a954680d7385451b40699c2a2c4a032ce1528d5017e70a893c80af385449b40559c2a2a52021ce1514bd010670a8a4c807f385454540359c2a28ba018ce15141500b61cb8d0511761cf401c831d27de0a3c07c900b03a62ba2013c02d011d009663580f6804715dc005401d8d862b5c45d80390b123c0448589e10039006e2c480b104020884013830d061616241008377021a0aec0d7803124ce351401580251ab6385400d80671556521c22a866b0f5a008c68b4031a6e6058c24388c70ae21f1a013c02700620d142c48377004e08043a2803503e2033c3418794806b009c15d81f68063162403482bb0219009e002802506ee162410087451c2a104c9b981af06a2351403386f50d0622fc0a18d1680473854aa38aaa803f0e84020401d812a151c122401b8e8a16241c4812e801f1cfc11b8a1680131a542c3810c800b006c2a880f7003e002402b800f0036009c2a8800523f600dc011801d211208f43ca8d9d065a2dda00ec01b004e15448fd8023006e480c00780050e0619d432082412815) (ReplayFast.packedGroup 6 0x361c7368ef1027237fa040c2390582089464f4023804e0084019812d0172050c627803f006e00bc05d867f147e071407c8079017a10cc01e83ef12e6494404a804502de021404080970ed2269c02689a5004626b204ac0c7012a017c07a40bb805e00cc01085cd017602e4062812d039e019a05dc037024a01a405e906d02d500a605e80b9017600a491e4125817a00dc8368180804f03c4045802700d204940b5c91d0079049605e8d52804f022c077803f01e202f405d8037086619fc01e861500da008401b802f13b201e492880c7051a470c1968ae8803f0494013801e824b33dc7f981251fd1005e443860b002d059e348867e82cb047c06e8f2c806b00d44fc4163806a29f2004c471001105860e18008800f00d4003415d83f600220adc0350475016e02d800882b3065c0044157806a4d4a0a7c14f001101ee03d80088137026c0044153806a0704004406580ca00220a8d4510011017601a805c829b204c0044123824600220a5c035037505260ac8008827704ec004414782fe00220a0c6030011013e0048035009d04f601a8e20826f00d48cc4135806a0cda098c035056d04be01a8e4482533a5c004411f806a3ad208bcb0d001104567588008822300d4889410d9d4e0022085c0351551042601a8934820f00d46ec4105806a51da081c0350549040601a814c81ff00d455940398072002207ec03513f503de96f800881df460400440e5806a4f8a070d3fb00110336904800881534e7400440a7806a473204fc035237502667ff8008811f39ec004408d806a443a045ce510011022601a923681072ddc0044081806a0dea03fc705001101e639d800880ef1d040044075806a294a039c03514a101be01a831680db00d410440698cea0022031c6790011017e01a831080af19ec00440558e060022025d0450011011e07081988087024400dc379030a06cc042809925d1005601a8a54800b00144ff400b8016019a009c03f0aa9002e67280430016119400a905b0116521c44380130c16051a00ac0151dee002c2328fd7033e011c2e3818b0036035a023c0430aaa3f5a005c0151dee073460d8143022a3f5c004832100fa005477b80430aaa3a4c2e385d10016006c82d808b0c16368200ac04319ca052c24f8e07122e00548b480cd1cd241b2021c03519ca010c77b814b093e381c084910b22d23ce488982651f39010e0048035008607340a18fd70aa236a47108f9d008200240198046808700d400484651fae15446d48e2123f23e7402180478cf2095c7f24043801200d46728fd70aa238847ce826b1fb501068448008800b00d40048a53060e019c2b280410fc629cc4268005006a294c95c8a82808300d45298041150a22dc0eb4041808203f43318e8e8083002401a8a53060e15943ee81e30082064c33d820917223842020c035001203f452983070e76001454181e91012040c3f087e30ea6213435c94330b7100fe0028008806b091c00440238206008a018c059000100ae8d3851c804f041c0868d00803b00740948111029233ca00ec01d19fa055c683401f9ffa04f4689401d825e04d47f640138106004c7e74017828e521a009c1291f91003e004818702621472004c043007e00d46cb801f001e0074020801300561a6402a8031001201340808045002e1a4408f808f25c214c200ec01d004e023a021c01f001e079c6cb858b02b5007e021801f1b2e018a00fc00f00560104021801f0e22365c4508827113a1f7401f804704622b3408e90a300a9011e063804707de30cc27c8d9725c235b2023c08f25c2418200fc01f003a023a01dc11901f1008e84387fd0075005e39f810a8013003c2c3873d0216012c3488008801f365c0078711113a212408b8017004623a4494403b81fe00ec07b4023801e1c4400b85b1022e010c01f8023013e011a011c023001e1c4400b8d9700f1008e08b8475004611dc08f4023801e1c4400b85b11b2e02340408043022e2284426806f008e14a4011401780ae013408f8017011e39fc007811704fe11dc388889b11b620cc34c8068802f1cf40cd801680af015c02f807480d71c94931405f808609fc08f811708ee003c1a48073006a1cf43888d9711ee38e474d4057809a003c08f827f006a09dc08b80570062054c6e14057823e003c13b827f06921624100806d0606015c43787cb05420224072405784fe047c08b8477001e09dc39f83490f0e406403f86990d8634146dd80ef1f1a0ec47c4401f803e010a007c00f0082045c082802b00d60c441cb805f006a010c02a8057006201dc11980a9009a02340f480a6815322dc13f8d050fb614bc34c858f01521af42b1811e81533a6c58a934b1c7a409428284fb0cb1017e035831100be2e6c5cb8035183e00c202fc31100d602a401a803100ee2d3c02f406b85ee05ac03540e5aa02351406c400f801e010204ec6930dba02744f792c480d31cf43988069251d038e11b924a8107020c092814919c9020e0b18cea809337246e68dcf00920f6404140db801e0c741b8873b026e204484083970e6a1ccc07285f30c8a23445df40d58d2a01140b640b180660c8c841821f1d9a53ca045cfc319ca04f47e4405f81160c440358b53183d007e2ff801e804f00fc2ff80350692017c013858704fe1cf403480b10086050400486c304560e3c06a81d102ba))) (q (ReplayFast.packedGroup 6 0x1a54468824301f2060402280cf0019006601f813d02c204dc0d44011800200fc2aa84590042000c00c801100990086005805900f202dc00f82430042183c203807d038a0c9c0a240198072036a008c00100ce0fbc008801380ea29cc0f5926512de240a008c5291a163c3a001c00b0002015401f807900be00c40698223047e36ac85493690a521b845b380f9027e05740a08555001e024409d814306fa116420580850042019c62e804d0006077c2c78d0b0b6e4e1442891b10211000e00580990d320154000805f007e003c04883ef18ba01340ef818f01ae11d400180131e1e0044127401380ea289433183c4802305d4424890280072a1c53d87b9152100060058055007e01e400980350006017c0078039002236ac854910b00321c8c392846d02063424037800b047e1a4401f805500be003c6d5910b0e461c943d5805b00f22a24236802d215205340238001011e0df4017806703be246443f80630dd229ca000c00b00aa36ac885805f007e003c3d590a9029a163c316800100a2019c43f8041060e01ca020c96100e500669b4823f00820062008c00b00aa004c001805f006a004200ac03f01ba03f41e5953a802311b40378794801f01b4095800e800701e4001815f072e3b7c1ca837127e2020c01280a30235000e01f801500ba002c009803500aa000c50e86df0be6019400c40038016012c0098015025600fc0368293006a015403c8ddd00fe058409b82b3026211b40428011029a03ec0388049000501fe0058231025600fc0368055129e28143358e528097002c0098015006a01540254077807e0172038c03f009a01c45028711281a2124043805d1205012e01f806d08da01bc015c05d130d00560058035007e004c02a837908da00aca03806f0f2a058409b813d009606cc08e800b006a0154009846d00de1e5401f813d130e013403381eb002a01d407f859e809700fc09e816106f21c8c0488163009601e48fc82ec80df002c1968c450105012e005803f025e04440b08137004a492c0d4832715a6026408c822700c900ae005803500260154236803f014e012c09e811102c204dc09880af0082024403088d10055012e005803500260154236837900f2061401f804b019e34540578ed500c2077c081806710fe29e40398d0b04d9018e43f80731a1646ca025c03f06f2029c03c8723012201046ee88d101f202b2020c9310cee019201ac00b00aa00fc03c8153008200d40958039009606141bc87bd00c61e548858061021e345411681a72a2d018e005812b00720cb400f808f004a043c31680c12769012e00591f9023a010427c805510da1e54196810d011e048c2c78e7d008e019c97e800980ea2b040044047807e013201ac00b0082004c0a984f9007e00d4196801f01c2020c04786dd05e6163c0238039020a18b40d480ed0a46034401380c31cfa1c3c8b9804c808f002c0208035065a023c2c7801f0dba0ca40a98055007e179400793ef143a0174005804102a6015401f894f009a01c450287112911003e00789f10296253a020c161011100d6005815300aa00fc4cb803500ba002c02a879502a6010407080470352306c02d8343004a024479080af0e4a264a023c03f01da0144291812900010106005832f005d00d636e86e102ba0314017cc5d00cd00b635284f30131009601f80790069007e005832d04e6020a007c00f02560a4c01f800b00da01746e8805500be253a007c02500ce43fc386800f007e4d7c026401d801600f402a801d003d009e02b8c9c8033002c01e805508d9002e033802d001601040138063008e00bc642801924a5011e020802700c605641cf805704bd00b60058041004e018c0ac839d073e00fc0728918801700b4023806700160104013806302b20e741cb803f0e22292418381eb179602345c6404780ce002c020802700c605641be80571cfa00fc8d981eb0099002e03980ef0082009c234800b007e02ca016c041004e018c0778159073e00fc2348467098a03340168037a496045a016c041004e018c077815908d2119c2628037005a0e741cf805701aa017c11f940a806f0334020802700c61b741f5801901f2032408b400d808a132400680cd022d00d6071808e805f010431d8168804f00fc013402b81b206a200cc03302aa529400c40278aaa03ba012c035037a01d2003c5f7006e009403f87171a66433c01b8435000d009601b800700d210d2010c0692805001e03c809b01de001c01b8033005e00840128251065a011c070808f014a0342012c007007a008c012808a80470584037400d806e00cc07c80c101921322003c00d017619fc00680bd006e02ec2198033005e008451f8023007a001c30f8167007e1472003c03f000d003e3748004800f008c05e8037017610cc01e800d0c26001c013800f0a3a012c0158e990042044c08b80c90001012e39380b10089009e74c8021005e00cc51f80bd01721c5c38c871b00ee187c0159083220e3f9c05f402380f2008c05d800700960084017803712be02aa011c023001a009630a8c9e8047003400380bd006e02ec21980f301d600f448e86150c22017c1b88fd4801b008c7c5805f017600dc01292510066008c017895b043a0032011c0bb006e2474012400781160084019812d017619fc01f80270172050c01180f301da14742498081000e) (q (ReplayFast.packedGroup 5 0xfc09e81df00060004002803f009a004c59e8d110dd208bc0044005800a003c02780f1007e04f40018001011601e40c28c9f047e36ac02b8613000e0a0a007c00d000a000c0008c4f1836006464f800b065e023c03c81d90002022c89b8a0f01890016005800d000200fc0368005065e02d2002c079010600141778ae8800b003c0478011002a3184002401580060c8410683428023038400180790dbe03a41a1813304be0004045803f00f2015c3058ae901ce00f2002c03f00da00340008067000a01747758dd11d5a3bf40908526801f000c000808b063a0e5c09d80e101060d0c36e81c91112072a006c001001a02a4030807902a239a48fc80030bfa09f409d948724a60bb400782c1025e05840448117029e00f2007c001001a02a402f800300c2327a006ce69007e000c000808b00f2005c006801d021614740938c9e801b0004045807900f63422004c50300e5000e005832d0002022c041863f00f20282000c00b00aa00fc00080030aaa00440068009113e101c00a8795065a052400f8025028e03dc01d80b92746003a00ac03f00be04bc0888147006d002600580550002000c008800d003600fc2aa8463004200247348b6727a2007c726805f0f290036005803f027a04543ca832d00490026005805500020fbc00180110036008401c8e7d007e155422c846300f20034041808f004a163c0da811100b61e540d494b50652007c06580f9083600cc81684af021a34f43118047002a317c011907f0011008e0b2811f1e523cac4548c96801b002c196839d001a1e54393858b026e465c5694021807e01b409580208037002c03c832f03b20092008c00b000200fc2aa800300aa004400d813d0046007c4c3805d0016006c0b08137007e04f402f80550002000c2aa801100f206141bc8091232e521c0d94023822200fc09e805f00f21b745b380c5008600860108a050cd6024a010c0771ba630e41348dbe8037002c02a8001000600fc2aa801108c61e541968329003e0384041808f01962d9c17980a301820324061801b020e0344010806d01ea37d4029841a80430de404f401b8016000c00080550f2a0cb4047858f01060bcc01f8555003e2d9c19480cb01c20cc473e8463001e00e4082809f1686034439294b10836011c02994b503be019c9c2883f14610046005803f113e103c0088795065a052400f808f028e03dc5b380a3018201ac0074011807e01e402f813d02ae008c0a386931f16027400f813502be0bb44c3802902021a6c0ad400d801600fc03c832d0f2a017c09e801b0055000e00580030002016402a803f00f21554231845900421b741f08011004e) (ReplayFast.packedGroup 2 0xf200fc000808b001a00140348151000e019c0018009189e01b402780f10252366a004c00b000a00040458079065e076404186370189000e000808b000a01a4001823f00be327a003c00b00020014045807b0c7a037c1938082800b019c007804f01e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36917 : (runProg 6 (evenMask 217) (s36917,get4 s36917 0) p36917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h44 h46 h54 h56 h64 h68 h76 h84 h90 h91 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36917 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,Z7834,(R u1 Z4 1)⟩,⟨Z800,(R (R Z4944 u26 26) u90 90),Z800,Z800⟩,⟨Z1734,(R Z6638 u44 44),Z1734,Z1734⟩,⟨Z2570,Z7126,Z2570,Z2570⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3835,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1047,(R (R (R Z5374 u26 26) u90 90) u106 106),Z1047,Z1047⟩,⟨Z1898,(R Z6780 u68 68),Z1898,Z1898⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7268 u44 44),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4259 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u20 Z1193 20),Z5693,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u56 Z2042 56),(R Z6864 u68 68),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3116,Z7466,Z3116,Z3116⟩⟩,⟨⟨Z663,Z4627,Z663,Z663⟩,⟨Z1556,Z6269,Z1556,Z1556⟩,⟨(R u126 Z2377 126),(R Z6982 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3424,(R Z7623 u44 44),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R (R Z5195 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1770,(R Z6718 u68 68),Z1770,Z1770⟩,⟨Z2612,Z7155,Z2612,Z2612⟩⟩,⟨⟨Z294,Z3876,Z294,Z294⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5397 u26 26) u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6804 u68 68),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u56 Z2832 56),Z7295,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z453,(R (R Z4284 u26 26) u90 90),Z453,Z453⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5959 u68 68),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2079 u120 120),Z6886,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3206 126),(R Z7508 u44 44),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z692,(R Z4738 u76 76),Z692,Z692⟩,⟨Z1606,Z6382,Z1606,Z1606⟩,⟨Z2429,Z7041,Z2429,Z2429⟩,⟨Z3469,(R Z7695 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3753,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z913 u84 84),(R (R Z5328 u26 26) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1822,(R Z6737 u68 68),Z1822,Z1822⟩,⟨Z2649,Z7194,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z325 71),(R Z4006 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1123,(R (R Z5547 u106 106) u117 117),Z1123,Z1123⟩,⟨Z1969,(R Z6821 u68 68),Z1969,Z1969⟩,⟨(R u57 Z2937 57),Z7341,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u91 Z531 91),Z4400,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z6022 u68 68),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R (R Z2162 u44 44) u46 46),Z6904,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u126 Z3302 126),(R Z7548 u44 44),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4787 u26 26) u76 76) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1649,Z6438,Z1649,Z1649⟩,⟨Z2484,Z7069,Z2484,Z2484⟩,⟨Z3524,(R Z7742 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3786,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z977 20),(R (R Z5352 u26 26) u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1852,(R Z6753 u68 68),Z1852,Z1852⟩,⟨(R u56 Z2672 56),Z7227,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u7 Z341 7),Z4094,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),Z5661,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1996 7),(R (R Z6841 u28 28) u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),Z7416,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z628,Z4496,Z628,Z628⟩,⟨Z1487,Z6114,Z1487,Z1487⟩,⟨Z2310,Z6934,Z2310,Z2310⟩,⟨Z3372,(R Z7591 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z768,(R (R Z4840 u76 76) u107 107),Z768,Z768⟩,⟨(R u65 Z1694 65),Z6527,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2503,(R Z7091 u44 44),Z2503,Z2503⟩,⟨Z3617,(R Z7766 u28 28),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3668,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z807 u76 76),(R (R (R Z4948 u26 26) u90 90) u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1744,Z6682,Z1744,Z1744⟩,⟨(R Z2586 u54 54),(R Z7135 u28 28),(R Z2586 u54 54),(R Z2586 u54 54)⟩⟩,⟨⟨Z247,Z3858,Z247,Z247⟩,⟨Z1070,(R (R (R (R Z5378 u26 26) u90 90) u106 106) u117 117),Z1070,Z1070⟩,⟨Z1919,(R Z6786 u68 68),Z1919,Z1919⟩,⟨(R Z2740 u54 54),Z7275,(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4264 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u56 Z1202 56),Z5700,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u56 Z2049 56),(R Z6868 u68 68),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R Z3120 u123 123),(R Z7479 u44 44),(R Z3120 u123 123),(R Z3120 u123 123)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4654,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u91 Z1580 91),Z6305,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u126 Z2390 126),(R Z6993 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3430,Z7637,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3715,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),(R (R Z5200 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,(R Z6723 u68 68),Z1788,Z1788⟩,⟨Z2623,Z7161,Z2623,Z2623⟩⟩,⟨⟨Z298,Z3881,Z298,Z298⟩,⟨Z1106,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1106,Z1106⟩,⟨Z1954,(R (R Z6808 u28 28) u68 68),Z1954,Z1954⟩,⟨(R (R Z2874 u117 117) u120 120),Z7300,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4294 u26 26) u90 90),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u91 Z1369 91),(R Z5974 u68 68),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2083,Z6890,Z2083,Z2083⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7515,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z699,(R Z4743 u76 76),Z699,Z699⟩,⟨(R (R Z1630 u30 30) u64 64),Z6402,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u127 Z2437 127),Z7048,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3475,(R Z7708 u44 44),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,(R (R Z5333 u26 26) u90 90),Z917,Z917⟩,⟨Z1830,(R Z6741 u68 68),Z1830,Z1830⟩,⟨Z2658,Z7200,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z329 71),(R Z4020 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1127,(R Z5589 u107 107),Z1127,Z1127⟩,⟨Z1974,(R Z6827 u68 68),Z1974,Z1974⟩,⟨(R u57 Z2941 57),(R Z7357 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z551,(R Z4430 u106 106),Z551,Z551⟩,⟨Z1447,Z6030,Z1447,Z1447⟩,⟨Z2207,Z6910,Z2207,Z2207⟩,⟨Z3319,Z7566,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4791 u26 26) u76 76) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1653,(R Z6494 u28 28),Z1653,Z1653⟩,⟨Z2488,Z7074,Z2488,Z2488⟩,⟨Z3531,(R Z7749 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3803,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z986 20),(R (R Z5356 u26 26) u90 90),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1861,(R Z6758 u68 68),Z1861,Z1861⟩,⟨(R u56 Z2678 56),Z7240,(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4192 u26 26) u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1165 71),(R Z5666 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2012 71),(R (R Z6845 u28 28) u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7427,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z635,Z4536,Z635,Z635⟩,⟨(R Z1497 u125 125),(R Z6154 u44 44),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2320 u46 46),Z6939,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3378,(R Z7595 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z774,(R Z4877 u76 76),Z774,Z774⟩,⟨(R u65 Z1701 65),(R Z6550 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,(R Z7097 u28 28),Z2507,Z2507⟩,⟨Z3632,Z7798,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3675,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,(R Z4987 u117 117),Z811,Z811⟩,⟨Z1757,(R Z6698 u44 44),Z1757,Z1757⟩,⟨Z2598,Z7146,Z2598,Z2598⟩⟩,⟨⟨Z270,Z3862,Z270,Z270⟩,⟨(R Z1075 u117 117),(R (R (R Z5385 u26 26) u90 90) u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1923 u117 117),(R Z6791 u68 68),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z2815 126),Z7281,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4271 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5741,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2058,(R (R Z6874 u44 44) u68 68),Z2058,Z2058⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7490,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z682,(R Z4679 u117 117),Z682,Z682⟩,⟨(R u127 Z1589 127),Z6341,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2402,Z7009,Z2402,Z2402⟩,⟨Z3445,Z7668,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3722,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z864,(R Z5231 u117 117),Z864,Z864⟩,⟨(R Z1813 u107 107),(R (R Z6727 u44 44) u68 68),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2633,(R Z7169 u44 44),Z2633,Z2633⟩⟩,⟨⟨(R u7 Z314 7),(R Z3939 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1112,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1112,Z1112⟩,⟨Z1959,(R Z6812 u68 68),Z1959,Z1959⟩,⟨(R u56 Z2897 56),Z7320,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z4298 u26 26) u90 90) u117 117),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u91 Z1375 91),(R (R Z5990 u28 28) u68 68),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u57 Z2097 57),Z6894,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z7520,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨Z703,(R (R (R Z4768 u26 26) u76 76) u90 90),Z703,Z703⟩,⟨Z1637,(R Z6411 u28 28),Z1637,Z1637⟩,⟨Z2454,Z7056,Z2454,Z2454⟩,⟨Z3505,Z7716,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3764,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z954 91),(R (R Z5341 u26 26) u90 90),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1839 u44 44),(R Z6745 u68 68),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2664 u123 123),(R Z7211 u44 44),(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4042 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1135 7),Z5633,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1981 7),(R Z6833 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2946 57),Z7398,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z599,Z4464,Z599,Z599⟩,⟨(R Z1470 u30 30),Z6058,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2285,Z6920,Z2285,Z2285⟩,⟨Z3328,(R Z7578 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1657,Z6506,Z1657,Z1657⟩,⟨Z2493,(R Z7078 u44 44),Z2493,Z2493⟩,⟨Z3606,(R Z7753 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3823,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1023,(R (R Z5361 u26 26) u90 90),Z1023,Z1023⟩,⟨(R Z1869 u68 68),(R Z6762 u68 68),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z7250 u28 28),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4214 u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1172 71),(R Z5673 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2019 71),(R (R Z6852 u44 44) u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),(R Z7440 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z647,(R (R Z4555 u106 106) u107 107),Z647,Z647⟩,⟨(R u126 Z1535 126),Z6182,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2334,Z6952,Z2334,Z2334⟩,⟨Z3385,(R Z7608 u44 44),Z3385,Z3385⟩⟩,⟨⟨Z780,(R (R Z4921 u26 26) u90 90),Z780,Z780⟩,⟨Z1713,(R Z6566 u28 28),Z1713,Z1713⟩,⟨(R u57 Z2524 57),Z7104,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3642,Z7809,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z825 1),Z5006,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1762 u106 106),(R Z6714 u68 68),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2607,Z7150,Z2607,Z2607⟩⟩,⟨⟨Z290,Z3868,Z290,Z290⟩,⟨Z1082,(R (R Z5391 u26 26) u90 90),Z1082,Z1082⟩,⟨Z1931,(R (R Z6796 u28 28) u68 68),Z1931,Z1931⟩,⟨Z2825,(R Z7288 u44 44),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5858 u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2071,(R Z6881 u68 68),Z2071,Z2071⟩,⟨(R u126 Z3202 126),Z7499,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z687,Z4704,Z687,Z687⟩,⟨(R u127 Z1594 127),Z6358,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2423,Z7020,Z2423,Z2423⟩,⟨Z3451,(R Z7689 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3738,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z897,Z5247,Z897,Z897⟩,⟨(R Z1817 u107 107),(R Z6733 u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2642,Z7183,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z3988 u26 26) u76 76) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1116,Z5524,Z1116,Z1116⟩,⟨Z1963,(R Z6816 u68 68),Z1963,Z1963⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z7333 u28 28),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4306 u26 26) u90 90),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1384 91),(R Z6010 u68 68),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6898,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7526 u28 28),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4775 u76 76) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1642,Z6426,Z1642,Z1642⟩,⟨(R (R Z2478 u46 46) u64 64),Z7063,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3517,Z7730,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3780,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z971 20),(R (R Z5345 u26 26) u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1846,(R Z6749 u68 68),Z1846,Z1846⟩,⟨Z2668,Z7222,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4059 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),Z5655,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),(R Z6837 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),Z7409,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z620,Z4489,Z620,Z620⟩,⟨Z1476,Z6102,Z1476,Z1476⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6926,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3352,Z7586,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z748 71),(R Z4826 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),(R Z6518 u44 44),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2499,Z7084,Z2499,Z2499⟩,⟨Z3611,(R Z7760 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3829,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1038,(R (R Z5367 u26 26) u90 90),Z1038,Z1038⟩,⟨Z1893,(R (R Z6769 u28 28) u68 68),Z1893,Z1893⟩,⟨Z2700,(R Z7255 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z389 1),Z4232,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u20 Z1183 20),Z5681,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2030,(R (R Z6859 u44 44) u68 68),Z2030,Z2030⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7451 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z652,(R Z4590 u107 107),Z652,Z652⟩,⟨(R u126 Z1546 126),Z6206,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2344 u125 125),Z6965,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3412,(R Z7614 u44 44),Z3412,Z3412⟩⟩,⟨⟨Z788,(R (R Z4939 u26 26) u90 90),Z788,Z788⟩,⟨Z1726,(R Z6614 u44 44),Z1726,Z1726⟩,⟨(R u121 Z2547 121),(R Z7118 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3649,Z7822,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R Z7843 u44 44),(R u1 Z5 1)⟩,⟨Z804,(R (R Z4945 u26 26) u90 90),Z804,Z804⟩,⟨Z1735,Z6646,Z1735,Z1735⟩,⟨(R Z2581 u54 54),(R Z7129 u28 28),(R Z2581 u54 54),(R Z2581 u54 54)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3839,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1049,(R (R (R Z5375 u26 26) u90 90) u106 106),Z1049,Z1049⟩,⟨Z1899,(R Z6782 u68 68),Z1899,Z1899⟩,⟨(R (R Z2718 u84 84) u120 120),Z7270,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4260 u26 26) u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5694 u117 117),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u56 Z2044 56),(R (R Z6865 u44 44) u68 68),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3117,Z7469,Z3117,Z3117⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4628,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1574 u27 27),Z6271,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u126 Z2382 126),Z6984,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3425,(R Z7627 u44 44),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3710,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R (R Z5196 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1773,(R Z6719 u68 68),Z1773,Z1773⟩,⟨Z2613,Z7156,Z2613,Z2613⟩⟩,⟨⟨Z295,Z3877,Z295,Z295⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5398 u26 26) u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1951,(R Z6805 u68 68),Z1951,Z1951⟩,⟨Z2838,Z7296,Z2838,Z2838⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4286 u26 26) u90 90),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u121 Z1279 121),(R Z5961 u68 68),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2080 u120 120),Z6887,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3207 126),(R Z7512 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z693,(R Z4740 u76 76),Z693,Z693⟩,⟨Z1614,(R Z6386 u44 44),Z1614,Z1614⟩,⟨(R u127 Z2430 127),Z7042,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3470,Z7698,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3754,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5329 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1824,(R (R Z6738 u28 28) u68 68),Z1824,Z1824⟩,⟨Z2651,Z7195,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4010 u76 76) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1124,(R Z5562 u117 117),Z1124,Z1124⟩,⟨Z1971,(R Z6822 u68 68),Z1971,Z1971⟩,⟨(R u57 Z2938 57),Z7342,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4408 u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z6023 u68 68),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2200,Z6905,Z2200,Z2200⟩,⟨(R u126 Z3303 126),Z7550,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4788 u26 26) u76 76) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1650,Z6442,Z1650,Z1650⟩,⟨Z2485,Z7070,Z2485,Z2485⟩,⟨Z3527,(R Z7743 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3787,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z980 20),(R (R (R Z5353 u26 26) u90 90) u106 106),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1855,(R (R Z6754 u28 28) u68 68),Z1855,Z1855⟩,⟨(R u56 (R u20 Z2673 20) 56),Z7231,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨(R u7 Z342 7),Z4104,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),(R (R Z5663 u106 106) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1997 7),(R (R Z6842 u28 28) u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7418,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z629,(R Z4498 u117 117),Z629,Z629⟩,⟨Z1490,Z6118,Z1490,Z1490⟩,⟨(R Z2316 u46 46),Z6935,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3373,(R Z7592 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z770,(R Z4851 u76 76),Z770,Z770⟩,⟨(R u65 Z1695 65),Z6530,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2504,Z7092,Z2504,Z2504⟩,⟨Z3618,(R Z7768 u28 28),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3670,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z808,(R (R Z4950 u26 26) u90 90),Z808,Z808⟩,⟨Z1750,Z6686,Z1750,Z1750⟩,⟨Z2589,Z7138,Z2589,Z2589⟩⟩,⟨⟨Z267,Z3859,Z267,Z267⟩,⟨(R Z1072 u117 117),(R (R (R Z5380 u26 26) u90 90) u106 106),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1920 u117 117),(R Z6788 u68 68),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2741 u54 54),Z7276,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4265 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1210,(R Z5703 u117 117),Z1210,Z1210⟩,⟨(R u56 Z2050 56),(R Z6869 u68 68),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3123,Z7481,Z3123,Z3123⟩⟩,⟨⟨Z679,Z4656,Z679,Z679⟩,⟨(R u127 Z1583 127),(R Z6310 u28 28),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u126 Z2394 126),(R Z6994 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3434,(R Z7639 u44 44),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3716,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z854 65),(R (R Z5201 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1790,(R Z6724 u68 68),Z1790,Z1790⟩,⟨Z2625,(R Z7163 u44 44),Z2625,Z2625⟩⟩,⟨⟨(R u7 Z304 7),(R Z3895 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1107,(R (R Z5406 u26 26) u90 90),Z1107,Z1107⟩,⟨Z1955,(R Z6809 u68 68),Z1955,Z1955⟩,⟨(R u56 Z2884 56),Z7302,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z4295 u26 26) u90 90),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u91 Z1370 91),(R Z5978 u68 68),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u57 Z2086 57),(R Z6891 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 Z3245 127),Z7516,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z700,(R Z4745 u76 76),Z700,Z700⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6406,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2441 127),(R Z7049 u44 44),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3500,Z7709,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z918 20),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1831,(R Z6742 u68 68),Z1831,Z1831⟩,⟨(R Z2660 u123 123),Z7203,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4022 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1128,Z5591,Z1128,Z1128⟩,⟨Z1975,(R (R Z6829 u28 28) u68 68),Z1975,Z1975⟩,⟨(R u57 Z2942 57),(R Z7360 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z557,(R Z4434 u107 107),Z557,Z557⟩,⟨Z1458,Z6031,Z1458,Z1458⟩,⟨Z2209,Z6911,Z2209,Z2209⟩,⟨Z3321,(R Z7568 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4792 u26 26) u76 76) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1654,(R Z6495 u28 28),Z1654,Z1654⟩,⟨Z2489,Z7075,Z2489,Z2489⟩,⟨Z3534,(R (R Z7750 u28 28) u44 44),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3805,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z989 20),(R (R Z5357 u26 26) u90 90),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1866 u68 68),(R Z6759 u68 68),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u56 (R u20 Z2679 20) 56),Z7243,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨(R u71 Z363 71),Z4200,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),(R (R Z5668 u106 106) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2013 71),(R (R Z6846 u28 28) u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7430 u44 44),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z637,(R Z4539 u117 117),Z637,Z637⟩,⟨(R Z1498 u125 125),Z6162,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2322,Z6941,Z2322,Z2322⟩,⟨Z3380,(R Z7596 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z777,(R Z4878 u76 76),Z777,Z777⟩,⟨(R u65 Z1703 65),(R (R Z6554 u28 28) u44 44),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),Z7100,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3633,(R Z7799 u44 44),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3677,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),(R Z4993 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1759 u106 106),Z6702,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2599,Z7147,Z2599,Z2599⟩⟩,⟨⟨Z287,Z3863,Z287,Z287⟩,⟨Z1076,(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),Z1076,Z1076⟩,⟨Z1924,(R Z6793 u68 68),Z1924,Z1924⟩,⟨(R u126 Z2816 126),(R Z7283 u44 44),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4274 u26 26) u90 90) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5759 u106 106) u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2061,(R Z6876 u68 68),Z2061,Z2061⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R Z7491 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨Z683,(R Z4680 u117 117),Z683,Z683⟩,⟨(R u91 Z1590 91),Z6342,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2403,Z7016,Z2403,Z2403⟩,⟨Z3446,(R Z7669 u44 44),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z865 20),Z5240,(R u20 Z865 20),(R u20 Z865 20)⟩,⟨Z1814,(R Z6729 u68 68),Z1814,Z1814⟩,⟨Z2634,Z7170,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z317 7),(R Z3974 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1113,(R Z5517 u117 117),Z1113,Z1113⟩,⟨Z1960,(R Z6813 u68 68),Z1960,Z1960⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R Z7322 u28 28),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩⟩,⟨⟨Z493,(R (R (R Z4299 u26 26) u90 90) u117 117),Z493,Z493⟩,⟨(R u91 Z1378 91),(R Z5998 u68 68),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u57 Z2099 57),Z6895,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),Z7521,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨Z704,(R Z4771 u76 76),Z704,Z704⟩,⟨Z1638,Z6414,Z1638,Z1638⟩,⟨Z2463,(R Z7058 u28 28),Z2463,Z2463⟩,⟨Z3506,(R Z7723 u44 44),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3775,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z958 91),(R (R (R Z5342 u26 26) u90 90) u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1843 u44 44),(R Z6746 u68 68),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z2665 u123 123),Z7213,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z334,Z4054,Z334,Z334⟩,⟨(R u7 Z1137 7),(R Z5634 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1984 7),(R Z6834 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2947 57),Z7400,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z609,(R Z4473 u106 106),Z609,Z609⟩,⟨(R Z1471 u30 30),Z6059,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z6922 u28 28),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3335,Z7581,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4797 u26 26) u76 76) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1658,Z6507,Z1658,Z1658⟩,⟨Z2495,Z7080,Z2495,Z2495⟩,⟨Z3608,(R Z7754 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3826,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1025,(R (R (R Z5363 u26 26) u90 90) u106 106),Z1025,Z1025⟩,⟨(R Z1870 u68 68),(R Z6764 u68 68),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z7251 u28 28),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4218 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),(R Z5674 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2021 71),(R Z6856 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3032 57),Z7442,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z649,(R Z4562 u106 106),Z649,Z649⟩,⟨(R u126 Z1536 126),Z6190,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2336,(R Z6955 u44 44),Z2336,Z2336⟩,⟨Z3386,Z7609,Z3386,Z3386⟩⟩,⟨⟨Z782,Z4924,Z782,Z782⟩,⟨Z1718,Z6582,Z1718,Z1718⟩,⟨(R u121 Z2535 121),Z7105,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3644,Z7810,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3692,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z827 1),Z5030,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1763 u106 106),(R Z6715 u68 68),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2608,Z7152,Z2608,Z2608⟩⟩,⟨⟨Z291,Z3873,Z291,Z291⟩,⟨Z1088,(R (R Z5392 u26 26) u90 90),Z1088,Z1088⟩,⟨Z1937,(R Z6798 u68 68),Z1937,Z1937⟩,⟨(R u56 Z2826 56),(R Z7289 u44 44),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z436,(R (R (R Z4279 u26 26) u90 90) u107 107),Z436,Z436⟩,⟨Z1235,(R Z5954 u68 68),Z1235,Z1235⟩,⟨Z2074,(R Z6883 u68 68),Z2074,Z2074⟩,⟨(R u126 Z3203 126),Z7500,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z689,(R Z4716 u117 117),Z689,Z689⟩,⟨(R u127 Z1595 127),Z6359,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2425 u63 63),Z7026,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3454,(R Z7690 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3739,Z35,Z35⟩,⟨Z909,(R Z5249 u107 107),Z909,Z909⟩,⟨Z1818,(R Z6734 u68 68),Z1818,Z1818⟩,⟨Z2643,Z7189,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z321 71),(R Z3994 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1118,Z5526,Z1118,Z1118⟩,⟨Z1965,(R Z6817 u68 68),Z1965,Z1965⟩,⟨(R (R u56 (R Z2904 u54 54) 56) u64 64),Z7334,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R u56 (R Z2904 u54 54) 56) u64 64)⟩⟩,⟨⟨Z515,(R (R Z4307 u26 26) u90 90),Z515,Z515⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z6014 u44 44) u68 68),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6899,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7529 u28 28),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4777 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1643,Z6430,Z1643,Z1643⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7064 u44 44),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3519,Z7732,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3782,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u20 Z973 20),(R (R Z5346 u26 26) u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1847,(R Z6750 u68 68),Z1847,Z1847⟩,⟨Z2669,(R Z7223 u44 44),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4060 u26 26) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),Z5657,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1992 7),(R Z6838 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),Z7412,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z621,Z4490,Z621,Z621⟩,⟨Z1481,Z6107,Z1481,Z1481⟩,⟨(R (R Z2293 u76 76) u107 107),Z6927,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3353,(R Z7588 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z749 71),(R Z4830 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),(R Z6519 u44 44),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2500,(R Z7085 u28 28),Z2500,Z2500⟩,⟨Z3613,(R Z7761 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3830,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1041,(R (R Z5368 u26 26) u90 90),Z1041,Z1041⟩,⟨Z1894,(R Z6772 u68 68),Z1894,Z1894⟩,⟨Z2706,Z7265,Z2706,Z2706⟩⟩,⟨⟨(R u1 Z392 1),Z4236,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u20 Z1187 20),(R Z5683 u117 117),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u56 Z2033 56),(R Z6860 u68 68),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7454,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z653,(R Z4594 u107 107),Z653,Z653⟩,⟨(R Z1547 u90 90),Z6214,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2345 u125 125),(R Z6972 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3413,Z7616,Z3413,Z3413⟩⟩,⟨⟨Z794,(R (R Z4940 u26 26) u90 90),Z794,Z794⟩,⟨Z1729,Z6622,Z1729,Z1729⟩,⟨(R u121 Z2548 121),Z7121,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3651,(R Z7823 u44 44),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,(R Z7844 u44 44),(R u1 Z6 1)⟩,⟨(R Z805 u76 76),(R (R Z4946 u26 26) u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1739,Z6647,Z1739,Z1739⟩,⟨(R Z2582 u54 54),(R Z7130 u28 28),(R Z2582 u54 54),(R Z2582 u54 54)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3840,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1051,(R (R (R Z5376 u26 26) u90 90) u106 106),Z1051,Z1051⟩,⟨Z1902,(R (R Z6783 u28 28) u68 68),Z1902,Z1902⟩,⟨Z2735,Z7273,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4262 u26 26) u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u56 Z1197 56),Z5696,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u56 Z2046 56),(R Z6866 u68 68),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R Z3118 u123 123),(R Z7470 u44 44),(R Z3118 u123 123),(R Z3118 u123 123)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4635 u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1578 u27 27) u63 63),Z6294,(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨(R u126 Z2384 126),Z6985,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3427,(R Z7628 u44 44),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3712,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5198 u26 26) u90 90) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1779,(R Z6720 u68 68),Z1779,Z1779⟩,⟨Z2619,Z7158,Z2619,Z2619⟩⟩,⟨⟨Z296,Z3878,Z296,Z296⟩,⟨Z1103,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1103,Z1103⟩,⟨Z1952,(R Z6806 u68 68),Z1952,Z1952⟩,⟨(R u127 Z2868 127),(R Z7297 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z462,(R (R Z4288 u26 26) u90 90),Z462,Z462⟩,⟨(R u121 Z1280 121),(R Z5962 u68 68),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2081 u120 120),Z6888,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3208 126),Z7513,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z695,(R (R Z4741 u76 76) u106 106),Z695,Z695⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6394,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2431,(R Z7043 u28 28),Z2431,Z2431⟩,⟨Z3471,Z7705,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z915 u90 90),(R (R (R Z5330 u26 26) u90 90) u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1825,(R Z6739 u68 68),Z1825,Z1825⟩,⟨Z2652,Z7197,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4011 u76 76) u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1125,Z5587,Z1125,Z1125⟩,⟨Z1972,(R (R Z6825 u44 44) u68 68),Z1972,Z1972⟩,⟨(R u57 Z2939 57),(R Z7343 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z547,Z4416,Z547,Z547⟩,⟨(R u91 Z1427 91),(R Z6026 u68 68),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2204,Z6906,Z2204,Z2204⟩,⟨(R u126 Z3306 126),(R Z7557 u44 44),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z4789 u26 26) u76 76) u90 90) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1651,Z6446,Z1651,Z1651⟩,⟨Z2486,Z7071,Z2486,Z2486⟩,⟨Z3528,(R (R Z7744 u28 28) u44 44),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3789,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z982 20),(R (R (R Z5354 u26 26) u90 90) u107 107),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1856,(R Z6756 u68 68),Z1856,Z1856⟩,⟨(R u20 Z2676 20),(R Z7234 u44 44),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4190 u26 26) u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),(R Z5664 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2007 71),(R (R Z6843 u28 28) u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7419 u44 44),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z631,Z4508,Z631,Z631⟩,⟨(R Z1495 u125 125),(R Z6130 u28 28),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2318 u46 46),(R Z6936 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3375,(R (R Z7593 u28 28) u44 44),Z3375,Z3375⟩⟩,⟨⟨Z771,(R (R Z4860 u76 76) u106 106),Z771,Z771⟩,⟨(R u65 Z1698 65),(R Z6538 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2505,Z7093,Z2505,Z2505⟩,⟨Z3619,Z7773,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3671,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z809 u76 76),Z4979,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1751,(R Z6690 u44 44),Z1751,Z1751⟩,⟨Z2590,Z7143,Z2590,Z2590⟩⟩,⟨⟨Z268,Z3860,Z268,Z268⟩,⟨(R Z1073 u117 117),(R (R (R Z5382 u26 26) u90 90) u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1921 u117 117),(R (R Z6789 u44 44) u68 68),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2743 u54 54),Z7278,(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4266 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1222,(R Z5715 u106 106),Z1222,Z1222⟩,⟨Z2052,(R (R Z6870 u44 44) u68 68),Z2052,Z2052⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7483 u44 44),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z680,(R Z4659 u117 117),Z680,Z680⟩,⟨(R u127 (R u91 Z1586 91) 127),(R Z6311 u28 28),(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨(R Z2396 u106 106),(R Z6995 u28 28),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3441,(R Z7646 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3718,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z856 65),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1791,(R Z6725 u68 68),Z1791,Z1791⟩,⟨Z2629,Z7165,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z305 7),Z3907,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1108,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1108,Z1108⟩,⟨Z1956,(R Z6810 u68 68),Z1956,Z1956⟩,⟨(R u56 Z2885 56),(R Z7303 u44 44),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z4296 u26 26) u90 90),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u91 Z1372 91),(R Z5982 u68 68),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u57 Z2089 57),Z6892,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 Z3247 127),Z7517,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z701,(R Z4746 u76 76),Z701,Z701⟩,⟨Z1634,(R Z6409 u28 28),Z1634,Z1634⟩,⟨(R u127 Z2443 127),Z7051,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3501,Z7713,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z921 20),(R (R Z5338 u26 26) u90 90),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1834,(R Z6743 u68 68),Z1834,Z1834⟩,⟨(R Z2661 u123 123),Z7204,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4026 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1129,Z5592,Z1129,Z1129⟩,⟨Z1976,(R Z6831 u68 68),Z1976,Z1976⟩,⟨(R u57 Z2943 57),Z7378,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4442,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1461,Z6050,Z1461,Z1461⟩,⟨(R Z2210 u44 44),Z6912,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3323,Z7571,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4793 u26 26) u76 76) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1655,Z6498,Z1655,Z1655⟩,⟨Z2490,Z7076,Z2490,Z2490⟩,⟨Z3589,(R Z7751 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3806,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R (R u20 Z995 20) u28 28),(R (R Z5358 u26 26) u90 90),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R Z1867 u68 68),(R (R Z6760 u44 44) u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u20 Z2682 20),(R Z7244 u44 44),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 Z364 71),Z4203,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),(R Z5670 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2016 71),(R (R Z6847 u28 28) u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7436,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z644,Z4548,Z644,Z644⟩,⟨(R Z1499 u125 125),Z6174,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2325,(R Z6942 u44 44),Z2325,Z2325⟩,⟨Z3382,Z7605,Z3382,Z3382⟩⟩,⟨⟨Z778,(R Z4884 u76 76),Z778,Z778⟩,⟨(R u65 Z1704 65),(R (R Z6555 u28 28) u44 44),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),Z7102,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3635,Z7801,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3689,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z817 1),Z4995,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1760 u106 106),Z6710,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2602,(R Z7148 u44 44),Z2602,Z2602⟩⟩,⟨⟨Z288,Z3864,Z288,Z288⟩,⟨Z1077,(R (R (R Z5388 u26 26) u90 90) u107 107),Z1077,Z1077⟩,⟨Z1925,(R Z6794 u68 68),Z1925,Z1925⟩,⟨(R u126 Z2818 126),Z7285,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4275 u26 26) u90 90) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1232 u120 120),(R Z5777 u106 106),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2067,(R (R Z6878 u44 44) u68 68),Z2067,Z2067⟩,⟨(R u126 Z3200 126),Z7494,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z684,Z4686,Z684,Z684⟩,⟨(R u91 Z1591 91),Z6350,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2408,Z7017,Z2408,Z2408⟩,⟨Z3447,Z7672,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z868 20),Z5241,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R Z1815 u107 107),(R Z6731 u68 68),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2635,Z7180,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z318 71),(R Z3976 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1114,Z5521,Z1114,Z1114⟩,⟨Z1961,(R (R Z6814 u44 44) u68 68),Z1961,Z1961⟩,⟨(R (R u56 (R Z2900 u54 54) 56) u64 64),Z7325,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R u56 (R Z2900 u54 54) 56) u64 64)⟩⟩,⟨⟨Z497,(R (R (R Z4300 u26 26) u90 90) u117 117),Z497,Z497⟩,⟨(R u91 Z1379 91),(R Z6002 u68 68),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u121 Z2126 121),Z6896,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),(R Z7523 u28 28),(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨Z705,(R Z4773 u76 76),Z705,Z705⟩,⟨Z1640,Z6418,Z1640,Z1640⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7060,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3508,(R Z7727 u44 44),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3776,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z961 91),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1844 u44 44),(R Z6747 u68 68),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2666,(R Z7217 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z335 7),Z4056,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R Z5653 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1986 7),(R (R Z6835 u44 44) u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2948 57),Z7404,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z615,(R Z4475 u106 106),Z615,Z615⟩,⟨(R Z1472 u30 30),(R Z6062 u28 28),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6924,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3337,(R Z7584 u44 44),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z745 71),(R Z4818 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,Z6510,Z1659,Z1659⟩,⟨Z2497,Z7082,Z2497,Z2497⟩,⟨Z3609,(R Z7757 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z163,Z3827,Z163,Z163⟩,⟨Z1030,(R (R Z5365 u26 26) u90 90),Z1030,Z1030⟩,⟨Z1871,(R Z6766 u68 68),Z1871,Z1871⟩,⟨Z2694,(R Z7252 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R Z386 u68 68),Z4226,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u71 Z1175 71),(R (R Z5676 u107 107) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2022 71),(R Z6857 u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3071,(R Z7446 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z650,(R (R Z4575 u106 106) u117 117),Z650,Z650⟩,⟨(R u126 Z1541 126),(R Z6194 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2339,(R Z6961 u28 28),Z2339,Z2339⟩,⟨Z3388,Z7612,Z3388,Z3388⟩⟩,⟨⟨Z783,Z4930,Z783,Z783⟩,⟨Z1723,Z6602,Z1723,Z1723⟩,⟨(R u121 Z2541 121),Z7107,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3645,(R Z7812 u44 44),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),Z5037,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1764 u106 106),(R Z6716 u68 68),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2610,Z7153,Z2610,Z2610⟩⟩,⟨⟨Z292,Z3874,Z292,Z292⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5393 u26 26) u90 90) u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6799 u68 68),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u56 Z2828 56),Z7290,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z440,(R (R (R Z4280 u26 26) u90 90) u107 107),Z440,Z440⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5957 u68 68),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2077 u120 120),Z6884,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3204 126),Z7501,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z690,(R Z4734 u76 76),Z690,Z690⟩,⟨(R u127 (R u91 Z1597 91) 127),(R Z6362 u28 28),(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,⟨(R Z2426 u63 63),Z7039,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3456,(R Z7692 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3750,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5251,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1819,(R Z6735 u68 68),Z1819,Z1819⟩,⟨Z2645,Z7191,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z322 71),(R Z3998 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1119,(R Z5528 u117 117),Z1119,Z1119⟩,⟨Z1966,(R Z6818 u68 68),Z1966,Z1966⟩,⟨(R u57 Z2935 57),Z7337,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4308 u26 26) u90 90),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R (R u91 Z1390 91) u123 123),(R (R Z6015 u44 44) u68 68),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6900,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7544,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4785 u26 26) u76 76) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1644,(R Z6434 u44 44),Z1644,Z1644⟩,⟨Z2481,Z7066,Z2481,Z2481⟩,⟨Z3521,(R Z7739 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z88,Z3783,Z88,Z88⟩,⟨(R u20 Z974 20),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1849,(R Z6751 u68 68),Z1849,Z1849⟩,⟨(R u20 Z2670 20),Z7224,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u7 Z339 7),Z4068,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),Z5658,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1993 7),(R (R Z6839 u28 28) u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),(R Z7413 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z623,Z4491,Z623,Z623⟩,⟨Z1484,Z6110,Z1484,Z1484⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6928 u44 44),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3355,(R Z7589 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z751 71),(R Z4833 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),Z6525,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2501,Z7088,Z2501,Z2501⟩,⟨Z3615,(R (R Z7763 u28 28) u44 44),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3832,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,(R (R (R Z5369 u26 26) u90 90) u117 117),Z1044,Z1044⟩,⟨Z1895,(R (R Z6775 u44 44) u68 68),Z1895,Z1895⟩,⟨(R (R Z2714 u84 84) u120 120),Z7266,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z395 1),Z4248,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z5685,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u56 Z2036 56),(R Z6861 u68 68),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7457 u44 44),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z654,(R Z4598 u107 107),Z654,Z654⟩,⟨Z1553,(R Z6218 u44 44),Z1553,Z1553⟩,⟨(R Z2346 u125 125),Z6976,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3415,Z7617,Z3415,Z3415⟩⟩,⟨⟨Z798,(R (R Z4941 u26 26) u90 90),Z798,Z798⟩,⟨Z1730,Z6626,Z1730,Z1730⟩,⟨(R Z2556 u117 117),Z7123,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3653,Z7825,Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3666,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z806 u76 76),(R (R Z4947 u26 26) u90 90),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1741,Z6650,Z1741,Z1741⟩,⟨Z2584,(R Z7132 u28 28),Z2584,Z2584⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3854,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1054,(R (R (R Z5377 u26 26) u90 90) u106 106),Z1054,Z1054⟩,⟨Z1908,(R Z6785 u68 68),Z1908,Z1908⟩,⟨Z2738,(R Z7274 u44 44),Z2738,Z2738⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4263 u26 26) u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5698 u117 117),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u56 Z2047 56),(R Z6867 u68 68),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z3119 u123 123),Z7472,(R Z3119 u123 123),(R Z3119 u123 123)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4644,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1579 u27 27) u63 63),Z6298,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R u126 Z2388 126),(R Z6988 u44 44),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3428,Z7632,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3713,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,(R (R Z6721 u28 28) u68 68),Z1787,Z1787⟩,⟨Z2620,(R Z7159 u44 44),Z2620,Z2620⟩⟩,⟨⟨Z297,Z3879,Z297,Z297⟩,⟨Z1105,(R (R Z5401 u26 26) u90 90),Z1105,Z1105⟩,⟨Z1953,(R Z6807 u68 68),Z1953,Z1953⟩,⟨(R u127 Z2869 127),Z7299,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4291 u26 26) u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1368 91),(R Z5963 u68 68),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2082 u120 120),Z6889,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3209 126),Z7514,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z696,(R (R Z4742 u76 76) u107 107),Z696,Z696⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6398,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2435 127),Z7046,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3472,Z7707,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3757,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5332 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1828,(R Z6740 u68 68),Z1828,Z1828⟩,⟨Z2655,(R Z7198 u44 44),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4014 u76 76) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1126,(R Z5588 u106 106),Z1126,Z1126⟩,⟨Z1973,(R Z6826 u68 68),Z1973,Z1973⟩,⟨(R u57 Z2940 57),(R Z7355 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z548,Z4422,Z548,Z548⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z6029,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2206,Z6909,Z2206,Z2206⟩,⟨Z3317,Z7559,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1652,Z6450,Z1652,Z1652⟩,⟨Z2487,(R Z7072 u28 28),Z2487,Z2487⟩,⟨Z3530,(R Z7748 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3801,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z983 20),(R (R Z5355 u26 26) u90 90),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1858,(R Z6757 u68 68),Z1858,Z1858⟩,⟨(R u56 Z2677 56),(R Z7238 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4191 u26 26) u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),(R Z5665 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2010 71),(R (R (R Z6844 u28 28) u44 44) u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7421,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z632,(R Z4518 u107 107),Z632,Z632⟩,⟨(R Z1496 u125 125),Z6138,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2319 u46 46),Z6938,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3376,(R Z7594 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z773,(R (R Z4868 u76 76) u107 107),Z773,Z773⟩,⟨(R u65 Z1700 65),(R Z6542 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2506,Z7096,Z2506,Z2506⟩,⟨Z3620,Z7797,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3672,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z810 u76 76),Z4986,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1754,(R Z6694 u44 44),Z1754,Z1754⟩,⟨Z2596,Z7145,Z2596,Z2596⟩⟩,⟨⟨Z269,Z3861,Z269,Z269⟩,⟨(R Z1074 u117 117),(R (R (R Z5383 u26 26) u90 90) u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1922 u117 117),(R Z6790 u68 68),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R Z2744 u54 54),(R Z7279 u44 44),(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4267 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1229 u84 84),Z5726,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2057,(R Z6872 u68 68),Z2057,Z2057⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7484 u44 44),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z681,Z4666,Z681,Z681⟩,⟨(R u127 Z1588 127),(R Z6334 u44 44),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2401,(R Z6996 u28 28),Z2401,Z2401⟩,⟨Z3443,(R Z7650 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z859,(R (R Z5206 u26 26) u90 90),Z859,Z859⟩,⟨Z1797,(R Z6726 u68 68),Z1797,Z1797⟩,⟨Z2632,(R Z7168 u44 44),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z306 7),Z3931,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1109,(R (R Z5410 u26 26) u90 90),Z1109,Z1109⟩,⟨Z1957,(R Z6811 u68 68),Z1957,Z1957⟩,⟨(R u56 Z2888 56),Z7309,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z4297 u26 26) u90 90) u117 117),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u91 Z1373 91),(R Z5986 u68 68),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u57 Z2095 57),Z6893,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 Z3257 127),(R Z7518 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z702,(R (R Z4747 u76 76) u117 117),Z702,Z702⟩,⟨Z1635,(R Z6410 u28 28),Z1635,Z1635⟩,⟨(R Z2449 u107 107),Z7055,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3503,(R Z7714 u44 44),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z943 u27 27),(R (R Z5340 u26 26) u90 90),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1837,(R (R Z6744 u44 44) u68 68),Z1837,Z1837⟩,⟨(R Z2663 u123 123),Z7210,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4030 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),Z5626,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1977,(R Z6832 u68 68),Z1977,Z1977⟩,⟨(R u57 Z2945 57),(R Z7379 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4452,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1469 u30 30),Z6057,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2212 u44 44),Z6915,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3326,Z7577,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4794 u26 26) u76 76) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1656,Z6502,Z1656,Z1656⟩,⟨Z2491,Z7077,Z2491,Z2491⟩,⟨Z3596,(R Z7752 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3809,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R (R Z5359 u26 26) u90 90) u117 117),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R Z1868 u68 68),(R Z6761 u68 68),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u56 Z2683 56),Z7245,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 Z368 71),Z4206,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),(R Z5672 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2018 71),(R Z6849 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),Z7437,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z646,(R (R Z4554 u106 106) u107 107),Z646,Z646⟩,⟨(R u126 Z1530 126),Z6178,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2332,Z6948,Z2332,Z2332⟩,⟨Z3384,Z7607,Z3384,Z3384⟩⟩,⟨⟨Z779,(R (R Z4885 u76 76) u117 117),Z779,Z779⟩,⟨Z1712,(R Z6562 u28 28),Z1712,Z1712⟩,⟨(R u57 Z2518 57),(R Z7103 u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3641,(R Z7808 u44 44),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3690,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),Z4996,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1761,(R Z6713 u68 68),Z1761,Z1761⟩,⟨Z2605,Z7149,Z2605,Z2605⟩⟩,⟨⟨Z289,Z3866,Z289,Z289⟩,⟨Z1079,(R (R Z5390 u26 26) u90 90),Z1079,Z1079⟩,⟨Z1928,(R Z6795 u68 68),Z1928,Z1928⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7287 u44 44),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4276 u26 26) u90 90) u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5855,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2069,(R (R Z6879 u44 44) u68 68),Z2069,Z2069⟩,⟨(R u126 Z3201 126),(R Z7497 u44 44),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z686,Z4688,Z686,Z686⟩,⟨(R u127 (R u91 Z1592 91) 127),Z6357,(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨Z2412,(R Z7018 u44 44),Z2412,Z2412⟩,⟨Z3449,Z7687,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3737,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z877 20),Z5245,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1816 u107 107),(R Z6732 u68 68),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2640,Z7181,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z3986 u26 26) u76 76) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1115,(R Z5522 u106 106),Z1115,Z1115⟩,⟨Z1962,(R Z6815 u68 68),Z1962,Z1962⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z7332,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨Z500,(R (R Z4305 u26 26) u90 90),Z500,Z500⟩,⟨(R u91 Z1381 91),(R Z6006 u68 68),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2128 121),(R Z6897 u44 44),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7524 u28 28),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4774 u76 76) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1641,Z6422,Z1641,Z1641⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7061,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3510,(R Z7728 u44 44),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3778,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R (R Z5344 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1845,(R Z6748 u68 68),Z1845,Z1845⟩,⟨(R u56 Z2667 56),Z7219,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4058 u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R Z5654 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1987 7),(R Z6836 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),(R Z7407 u44 44),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z618,Z4486,Z618,Z618⟩,⟨Z1475,Z6098,Z1475,Z1475⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6925,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3351,Z7585,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z746 71),(R Z4821 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),Z6514,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2498,Z7083,Z2498,Z2498⟩,⟨Z3610,(R (R Z7759 u28 28) u44 44),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z194,Z3828,Z194,Z194⟩,⟨Z1032,(R (R Z5366 u26 26) u90 90),Z1032,Z1032⟩,⟨Z1879,(R Z6767 u68 68),Z1879,Z1879⟩,⟨Z2695,(R (R Z7253 u28 28) u44 44),Z2695,Z2695⟩⟩,⟨⟨Z387,Z4230,Z387,Z387⟩,⟨Z1182,Z5680,Z1182,Z1182⟩,⟨(R u71 Z2023 71),(R Z6858 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7448 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z651,(R Z4584 u106 106),Z651,Z651⟩,⟨(R u126 Z1542 126),Z6202,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2342 u125 125),Z6964,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3390,Z7613,Z3390,Z3390⟩⟩,⟨⟨Z787,(R (R Z4938 u26 26) u90 90),Z787,Z787⟩,⟨Z1724,Z6610,Z1724,Z1724⟩,⟨(R u121 Z2542 121),(R Z7114 u44 44),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3647,(R Z7813 u44 44),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R Z5038 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,(R Z6717 u68 68),Z1765,Z1765⟩,⟨Z2611,(R Z7154 u44 44),Z2611,Z2611⟩⟩,⟨⟨Z293,Z3875,Z293,Z293⟩,⟨(R Z1099 u54 54),(R (R Z5395 u26 26) u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z6802 u44 44) u68 68),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u56 Z2829 56),Z7293,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z451,(R (R Z4283 u26 26) u90 90),Z451,Z451⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5958 u68 68),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2078,Z6885,Z2078,Z2078⟩,⟨(R u126 Z3205 126),Z7503,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z691,(R (R (R Z4735 u26 26) u76 76) u90 90),Z691,Z691⟩,⟨(R u127 (R u91 Z1598 91) 127),Z6374,(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨(R Z2427 u63 63),Z7040,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3458,(R (R Z7693 u28 28) u44 44),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3752,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5252,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1821,(R Z6736 u68 68),Z1821,Z1821⟩,⟨Z2646,(R Z7192 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z324 71),(R Z4002 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1121,Z5530,Z1121,Z1121⟩,⟨Z1968,(R (R Z6819 u28 28) u68 68),Z1968,Z1968⟩,⟨(R u57 Z2936 57),Z7338,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z519 u27 27),Z4380,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z6021 u68 68),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R Z2161 u46 46),Z6903,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z7547,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4786 u26 26) u76 76) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1646,(R Z6435 u44 44),Z1646,Z1646⟩,⟨Z2482,Z7068,Z2482,Z2482⟩,⟨Z3522,(R Z7741 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3784,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z976 20),(R (R Z5350 u26 26) u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1850,(R Z6752 u68 68),Z1850,Z1850⟩,⟨(R u56 Z2671 56),Z7225,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u7 Z340 7),Z4076,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R Z5659 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1995 7),(R (R Z6840 u28 28) u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),Z7415,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z625,Z4492,Z625,Z625⟩,⟨Z1485,Z6111,Z1485,Z1485⟩,⟨Z2295,Z6932,Z2295,Z2295⟩,⟨Z3359,(R Z7590 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z758,(R (R Z4834 u76 76) u117 117),Z758,Z758⟩,⟨(R u65 Z1692 65),Z6526,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2502,Z7090,Z2502,Z2502⟩,⟨Z3616,(R (R Z7764 u28 28) u44 44),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3833,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,(R (R Z5371 u26 26) u90 90),Z1046,Z1046⟩,⟨Z1897,(R Z6779 u68 68),Z1897,Z1897⟩,⟨(R (R Z2715 u84 84) u120 120),Z7267,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4258 u26 26) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u56 Z1191 56),Z5687,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u56 Z2038 56),(R Z6863 u68 68),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3114,Z7461,Z3114,Z3114⟩⟩,⟨⟨Z657,(R Z4614 u107 107),Z657,Z657⟩,⟨Z1555,Z6226,Z1555,Z1555⟩,⟨(R Z2347 u125 125),(R Z6978 u44 44),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3422,Z7622,Z3422,Z3422⟩⟩,⟨⟨Z799,(R (R (R Z4942 u26 26) u90 90) u106 106),Z799,Z799⟩,⟨Z1731,Z6634,Z1731,Z1731⟩,⟨Z2560,(R Z7124 u44 44),Z2560,Z2560⟩,⟨Z3656,(R Z7828 u44 44),Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36917 ok36917)
