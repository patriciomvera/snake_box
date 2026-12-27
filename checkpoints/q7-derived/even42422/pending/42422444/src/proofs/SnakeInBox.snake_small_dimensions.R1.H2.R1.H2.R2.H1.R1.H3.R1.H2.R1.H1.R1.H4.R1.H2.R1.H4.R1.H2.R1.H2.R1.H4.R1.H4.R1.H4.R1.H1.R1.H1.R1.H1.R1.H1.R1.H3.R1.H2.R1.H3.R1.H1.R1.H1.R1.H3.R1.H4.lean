import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s22969 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954863182198259752) (lf 57349) (lf 57349)) (node (lf 8707709976289488486540) (lf 15033172054) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232909905995) (lf 7453151215494289850380) (lf 52232909905995) (lf 52232909905995)) (lf 3375405)) (node (node (lf 647185) (lf 8264961094718503436332) (lf 647185) (lf 647185)) (node (lf 136352328261814) (lf 1103463281961631756) (lf 136352328261814) (lf 136352328261814)) (node (lf 1099008066820260004) (lf 738678302235164698) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3408225)) (node (node (lf 972878685320413320) (lf 1117015860944044084) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 117111478853827) (lf 1130514567882424352) (lf 117111478853827) (lf 117111478853827)) (node (lf 15973843120) (lf 972881985465417790) (lf 15973843120) (lf 15973843120)) (lf 109955995041803)) (node (node (lf 29139809902627) (lf 12885606464) (lf 29139809902627) (lf 29139809902627)) (node (lf 6375989319) (lf 1103492972534120516) (lf 6375989319) (lf 6375989319)) (lf 2007277) (lf 819740899860201500))) (node (node (node (lf 1597603) (lf 12885426216) (lf 1597603) (lf 1597603)) (node (lf 1369121227708629008) (lf 1117012562409242714) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14832853149) (lf 7231844329804901122060) (lf 14832853149) (lf 14832853149)) (lf 3408183)) (node (node (lf 945853788350218387) (lf 1116987273641639980) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12953559197) (lf 1130491477332590612) (lf 12953559197) (lf 12953559197)) (node (lf 135805726941383) (lf 7305658340891777351716) (lf 135805726941383) (lf 135805726941383)) (lf 3244399)) (node (node (lf 1279039888305586188) (lf 7379562420672666271798) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 98530627489893313900199942) (lf 1130500274633703462) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007219) (lf 7969903275824812474438) (lf 2007219) (lf 2007219)) (lf 12482723851)) (node (node (lf 10847144912192639614982) (lf 116561655005256) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 46734814781461) (lf 630578716367486984) (lf 46734814781461) (lf 46734814781461)) (lf 3514795) (lf 116558702215196))) (node (node (node (lf 11074117765) (lf 14227767336) (lf 11074117765) (lf 11074117765)) (node (lf 1387172460461703204) (lf 15435907174) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1843297) (lf 891794094777647124) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 954848892909928580) (lf 11543593004) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 175926223028272) (lf 1103478675795738646) (lf 175926223028272) (lf 175926223028272)) (node (lf 8121000009) (lf 7305703377987562766374) (lf 8121000009) (lf 8121000009)) (lf 3187075)) (node (node (lf 4228128799) (lf 123157516910646) (lf 4228128799) (lf 4228128799)) (node (lf 5973286981) (lf 1130514568553513002) (lf 5973286981) (lf 5973286981)) (lf 2040053) (lf 125351439925259)) (node (node (lf 10994520700901422022666) (lf 13422641224) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 52232775721031) (lf 828752500516749320) (lf 52232775721031) (lf 52232775721031)) (lf 3178773) (lf 1035913683316555804))) (node (node (node (lf 13490004101) (lf 126450951569448) (lf 13490004101) (lf 13490004101)) (node (lf 105015777091751) (lf 1130494775062216712) (lf 105015777091751) (lf 105015777091751)) (node (lf 7181492323) (lf 7010483406417541988374) (lf 7181492323) (lf 7181492323)) (lf 3539285)) (node (node (lf 14564139159) (lf 116554004594740) (lf 14564139159) (lf 14564139159)) (node (lf 13356277955) (lf 134703462531098) (lf 13356277955) (lf 13356277955)) (node (lf 893035) (lf 7969903258232626429990) (lf 893035) (lf 893035)) (lf 105557411561483)) (node (node (lf 12953329821) (lf 1116994970223034426) (lf 12953329821) (lf 12953329821)) (node (lf 58829979639883) (lf 138001461477438) (lf 58829979639883) (lf 58829979639883)) (lf 136905708437720) (lf 1026906483658653724)) (node (node (lf 59926403915789) (lf 1026937270387376212) (lf 59926403915789) (lf 59926403915789)) (node (lf 66526963769429) (lf 7305793433487435923464) (lf 66526963769429) (lf 66526963769429)) (lf 3490077) (lf 11543085096)))) (node (node (node (node (lf 548869) (lf 100062672109608) (lf 548869) (lf 548869)) (node (lf 1564849) (lf 15301640278) (lf 1564849) (lf 1564849)) (node (lf 12765696389844703002698) (lf 738667307118837772) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3522861)) (node (node (lf 2214731789) (lf 100067101294636) (lf 2214731789) (lf 2214731789)) (node (lf 11585104751532957909034) (lf 1130491476795719692) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1892455) (lf 882793492458504218) (lf 1892455) (lf 1892455)) (lf 3457381)) (node (node (lf 85231410240267290920763402) (lf 15301640244) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 117111478853765) (lf 1103473179177041956) (lf 117111478853765) (lf 117111478853765)) (node (lf 974899) (lf 1071965575314260038) (lf 974899) (lf 974899)) (lf 123151745187851)) (node (node (lf 55528894341157) (lf 123158187999296) (lf 55528894341157) (lf 55528894341157)) (node (lf 1835208) (lf 1103503967650562116) (lf 1835208) (lf 1835208)) (lf 1941693) (lf 100066027552796))) (node (node (node (lf 1409359877) (lf 1008916274136809512) (lf 1409359877) (lf 1409359877)) (node (lf 1581233) (lf 1026943867457142880) (lf 1581233) (lf 1581233)) (node (lf 1008927827197329564) (lf 7969732107153134878732) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3473723)) (node (node (lf 46731190509573) (lf 981879283881033772) (lf 46731190509573) (lf 46731190509573)) (node (lf 35738356244535) (lf 138001058529300) (lf 35738356244535) (lf 35738356244535)) (node (lf 1108016365720846534) (lf 855785095276511268) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3482023)) (node (node (lf 103914654638221) (lf 109963377180726) (lf 103914654638221) (lf 103914654638221)) (node (lf 13423403202) (lf 138001058676774) (lf 13423403202) (lf 13423403202)) (node (lf 2023603) (lf 8781650087062056714310) (lf 2023603) (lf 2023603)) (lf 1008916274136809483)) (node (node (lf 26940786663461) (lf 109958277021768) (lf 26940786663461) (lf 26940786663461)) (node (lf 12544308434414017740820) (lf 666607513386516488) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3227913) (lf 1116978477548617756))) (node (node (node (lf 13221798021) (lf 7114244136) (lf 13221798021) (lf 13221798021)) (node (lf 1499191) (lf 138001460928574) (lf 1499191) (lf 1499191)) (node (lf 193520556818464) (lf 828750302298767380) (lf 193520556818464) (lf 193520556818464)) (lf 3211591)) (node (node (lf 84023517546408279781031942) (lf 981884780365135924) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691389089) (lf 1130525562327777302) (lf 106115691389089) (lf 106115691389089)) (node (lf 1621351947657871400) (lf 891813892429758502) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3416479)) (node (node (lf 6375596059) (lf 9150620988537844842550) (lf 6375596059) (lf 6375596059)) (node (lf 13490512069) (lf 134702523875376) (lf 13490512069) (lf 13490512069)) (lf 8121147495) (lf 136347495776267)) (node (node (lf 12550774955) (lf 1026937269984608340) (lf 12550774955) (lf 12550774955)) (node (lf 52232641470487) (lf 7010510420318724866056) (lf 52232641470487) (lf 52232641470487)) (lf 3211543) (lf 10469851164))) (node (node (node (lf 352267) (lf 868392) (lf 352267) (lf 352267)) (node (lf 105015642841239) (lf 138001058430984) (lf 105015642841239) (lf 105015642841239)) (node (lf 7181459491) (lf 7969741119849947774998) (lf 7181459491) (lf 7181459491)) (lf 3277145)) (node (node (lf 12416360585) (lf 1117009263874179124) (lf 12416360585) (lf 12416360585)) (node (lf 13624729795) (lf 138003608223770) (lf 13624729795) (lf 13624729795)) (node (lf 892973) (lf 828759099868315690) (lf 892973) (lf 892973)) (lf 327691)) (node (node (lf 123158188531868) (lf 119859250413626) (lf 123158188531868) (lf 123158188531868)) (node (lf 14631395522) (lf 134704671424600) (lf 14631395522) (lf 14631395522)) (lf 136905573990584) (lf 774704901304713244)) (node (node (lf 11068532859376786243596) (lf 126458065109076) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12691900403601495457864) (lf 8191327221019652587528) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3244321) (lf 116553870114856)))) (node (node (node (node (lf 548883) (lf 981886979388424232) (lf 548883) (lf 548883)) (node (lf 1958059) (lf 16643981398) (lf 1958059) (lf 1958059)) (node (lf 122610379350219) (lf 882782497342177292) (lf 122610379350219) (lf 122610379350219)) (lf 3309873)) (node (node (lf 3288604689) (lf 954857684774584364) (lf 3288604689) (lf 3288604689)) (node (lf 1126004373065261234) (lf 1130496974353940492) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 7986798631) (lf 101166210138138) (lf 7986798631) (lf 7986798631)) (lf 3309929)) (node (node (lf 1286173) (lf 16643981364) (lf 1286173) (lf 1286173)) (node (lf 954873085387358340) (lf 101166076616740) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 811091) (lf 7969876249829001691198) (lf 811091) (lf 811091)) (lf 425995)) (node (node (lf 125355869642914) (lf 12885770304) (lf 125355869642914) (lf 125355869642914)) (node (lf 6107619411) (lf 1130525565549002822) (lf 6107619411) (lf 6107619411)) (lf 3195139) (lf 864776896133988380))) (node (node (node (lf 4630618117) (lf 13422362664) (lf 4630618117) (lf 4630618117)) (node (lf 3959857203) (lf 126458870415456) (lf 3959857203) (lf 3959857203)) (node (lf 105784551419033653416149022) (lf 7453250294686092181516) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277119)) (node (node (lf 10182981046450943836164) (lf 1008900881645305900) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1432179870104207390) (lf 1103500665894404116) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 1108016365720617126) (lf 8191210142822503530532) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3506547)) (node (node (lf 846764701413179532) (lf 116560447045686) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 15436669122) (lf 1130514568285077542) (lf 15436669122) (lf 15436669122)) (lf 1859795) (lf 14227767303)) (node (node (lf 3288670247) (lf 119860189937736) (lf 3288670247) (lf 3288670247)) (node (lf 121510599237829) (lf 7305586267904576503816) (lf 121510599237829) (lf 121510599237829)) (lf 3195149) (lf 119857237147676))) (node (node (node (lf 319495) (lf 1117012562409111592) (lf 319495) (lf 319495)) (node (lf 65425170161703) (lf 1103463281693196296) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101321377) (lf 7969714097152671875092) (lf 15101321377) (lf 15101321377)) (lf 3342663)) (node (node (lf 10134659209) (lf 12214255668) (lf 10134659209) (lf 10134659209)) (node (lf 869299194305118384) (lf 137999849668634) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 61030076801067) (lf 1071957877524906022) (lf 61030076801067) (lf 61030076801067)) (lf 3539325)) (node (node (lf 1318945) (lf 7379562422871689527354) (lf 1318945) (lf 1318945)) (node (lf 14564270277) (lf 1103490772168654896) (lf 14564270277) (lf 14564270277)) (lf 7986798647) (lf 774704900767809564)) (node (node (lf 1417261) (lf 8265123246295321624660) (lf 1417261) (lf 1417261)) (node (lf 1777753) (lf 7010555456314998652936) (lf 1777753) (lf 1777753)) (lf 3326231) (lf 900814488306286632))) (node (node (node (lf 3020136461) (lf 94563771777068) (lf 3020136461) (lf 3020136461)) (node (lf 9076653869361651925158) (lf 1103490769484300296) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15504007363) (lf 7305703369191469744150) (lf 15504007363) (lf 15504007363)) (lf 3440987)) (node (node (lf 14563942537) (lf 125351037157428) (lf 14563942537) (lf 14563942537)) (node (lf 15235375299) (lf 1130496975696117792) (lf 15235375299) (lf 15235375299)) (node (lf 1957999) (lf 972878686393663536) (lf 1957999) (lf 1957999)) (lf 954857684640038923)) (node (node (lf 2886000675) (lf 1035930175990972474) (lf 2886000675) (lf 2886000675)) (node (lf 7315431437) (lf 1130511271360757822) (lf 7315431437) (lf 7315431437)) (lf 1007675) (lf 94568469331996)) (node (node (lf 103915728511141) (lf 1008926169741606998) (lf 103915728511141) (lf 103915728511141)) (node (lf 136903762026697) (lf 6051198665889813790732) (lf 136903762026697) (lf 136903762026697)) (lf 3227943) (lf 125351036878888)))) (node (node (node (node (lf 1335429) (lf 954868679756480552) (lf 1335429) (lf 1335429)) (node (lf 1071961176731369638) (lf 125358956118106) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1126020867820241098) (lf 6051252709085342334988) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3473717)) (node (node (lf 1812127763) (lf 116559775957036) (lf 1812127763) (lf 1812127763)) (node (lf 12953559227) (lf 1130514566540247052) (lf 12953559227) (lf 12953559227)) (node (lf 61029808136231) (lf 6494001599448057430048) (lf 61029808136231) (lf 61029808136231)) (lf 3457387)) (node (node (lf 18143888187405) (lf 8486340043499488362550) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 1103500666968145956) (lf 1630279) (lf 1630279)) (node (lf 2023669) (lf 7969903271426765963326) (lf 2023669) (lf 2023669)) (lf 900822184887795723)) (node (node (lf 56628540153895) (lf 8412670170690432434248) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698569923) (lf 1130534361910591562) (lf 14698569923) (lf 14698569923)) (lf 3285391) (lf 9150485866255372320796))) (node (node (node (lf 10000343173) (lf 1026937269984591912) (lf 10000343173) (lf 10000343173)) (node (lf 12282388643) (lf 126459138850916) (lf 12282388643) (lf 12282388643)) (node (lf 15034212570) (lf 747678904554307604) (lf 15034212570) (lf 15034212570)) (lf 3408193)) (node (node (lf 10537312389) (lf 9150611975841031946284) (lf 10537312389) (lf 10537312389)) (node (lf 12819325111) (lf 1103472078725873686) (lf 12819325111) (lf 12819325111)) (node (lf 6913040425) (lf 828755801064947750) (lf 6913040425) (lf 6913040425)) (lf 3424633)) (node (node (lf 990895282651824268) (lf 12214517814) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 40136939708425) (lf 1130534359494672422) (lf 40136939708425) (lf 40136939708425)) (lf 991349) (lf 14630469643)) (node (node (lf 2751766537) (lf 9150611991234194735176) (lf 2751766537) (lf 2751766537)) (node (lf 9003002018649834406036) (lf 6125039683181291503624) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3244303) (lf 8486529180390187106332))) (node (node (node (lf 9740205138888510980100) (lf 15033172008) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11437512780695877238806) (lf 1103469878763061256) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1013431976714764448) (lf 7305766418486741418004) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3391829)) (node (node (lf 12416458903) (lf 12885426228) (lf 12416458903) (lf 12416458903)) (node (lf 869298094524989600) (lf 16845832218) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 109412288176133265261609002) (lf 8781505954281794551846) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 1116978477548142603)) (node (node (lf 53330676293649) (lf 105565599039546) (lf 53330676293649) (lf 53330676293649)) (node (lf 1663051) (lf 1103503966308384816) (lf 1663051) (lf 1663051)) (lf 16577781943) (lf 900805692213231644)) (node (node (lf 24741897609229) (lf 8486511196778003169364) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287348809) (lf 972878683709308936) (lf 53332287348809) (lf 53332287348809)) (lf 3277083) (lf 1026915279751708712))) (node (node (node (lf 11543879812) (lf 1116987273641361452) (lf 11543879812) (lf 11543879812)) (node (lf 12953526455) (lf 1130522262853320712) (lf 12953526455) (lf 12953526455)) (node (lf 6778560549) (lf 8191210135125922136086) (lf 6778560549) (lf 6778560549)) (lf 3211615)) (node (node (lf 972865490509791368) (lf 119853881704500) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 6778593349) (lf 1130507970812559392) (lf 6778593349) (lf 6778593349)) (node (lf 1958119) (lf 8191246178216592326704) (lf 1958119) (lf 1958119)) (lf 94565113888779)) (node (node (lf 15235063971) (lf 109964048269376) (lf 15235063971) (lf 15235063971)) (node (lf 182526178525196) (lf 1103503967247908926) (lf 182526178525196) (lf 182526178525196)) (lf 208915397509228) (lf 1116978477548339228)) (node (node (lf 130303739076749) (lf 1026943867054456918) (lf 130303739076749) (lf 130303739076749)) (node (lf 16711950553) (lf 828743704692031500) (lf 16711950553) (lf 16711950553)) (lf 3162411) (lf 426024))))) (node (node (node (node (node (lf 90117) (lf 1008906378532012072) (lf 90117) (lf 90117)) (node (lf 8707709976289488437388) (lf 1035953265466703958) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232909905947) (lf 7969660049559096819724) (lf 52232909905947) (lf 52232909905947)) (lf 3440941)) (node (node (lf 647199) (lf 8412535047308448284716) (lf 647199) (lf 647199)) (node (lf 1531963) (lf 1130484879725854732) (lf 1531963) (lf 1531963)) (node (lf 1099004218327990436) (lf 747685501624123418) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3490145)) (node (node (lf 50031738724379) (lf 15033172020) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907571876035) (lf 1103503965234642976) (lf 125907571876035) (lf 125907571876035)) (node (lf 1007735) (lf 999903583229689918) (lf 1007735) (lf 1007735)) (lf 116553870114827)) (node (node (lf 29140078370853) (lf 119859653066816) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449731143) (lf 1130514570298343492) (lf 7449731143) (lf 7449731143)) (lf 2007261) (lf 8412535038512355262492))) (node (node (node (lf 106663500726404) (lf 954873077803057192) (lf 106663500726404) (lf 106663500726404)) (node (lf 1369129474381414416) (lf 14630600794) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 15101305045) (lf 7305631306099873546252) (lf 15101305045) (lf 15101305045)) (lf 3359035)) (node (node (lf 1220629) (lf 11543429164) (lf 1220629) (lf 1220629)) (node (lf 12684992669) (lf 1103472078591655956) (lf 12684992669) (lf 12684992669)) (node (lf 135805726941351) (lf 8191102056431446442020) (lf 135805726941351) (lf 135805726941351)) (lf 3285391)) (node (node (lf 88521223348365) (lf 8265042165009354391606) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217785703672605851654) (lf 101166210785318) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056439) (lf 8191264204709729747014) (lf 2056439) (lf 2056439)) (lf 954868679756480523)) (node (node (lf 127005875298467) (lf 1008916274136924232) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933972254741) (lf 5903588682303826657288) (lf 48933972254741) (lf 48933972254741)) (lf 3383707) (lf 981870486714236956))) (node (node (node (lf 13221601413) (lf 123151745466408) (lf 13221601413) (lf 13221601413)) (node (lf 1387172460461703188) (lf 136354877866086) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332690018337) (lf 972858889278275604) (lf 53332690018337) (lf 53332690018337)) (lf 3178821)) (node (node (lf 1237015) (lf 136350985551916) (lf 1237015) (lf 1237015)) (node (lf 175926223028256) (lf 134702523662358) (lf 175926223028256) (lf 175926223028256)) (node (lf 8120999977) (lf 7969786164642314584102) (lf 8120999977) (lf 8120999977)) (lf 3219847)) (node (node (lf 6375612447) (lf 8486529194683838267446) (lf 6375612447) (lf 6375612447)) (node (lf 48933166948361) (lf 1130522265135022122) (lf 48933166948361) (lf 48933166948361)) (lf 2007269) (lf 1117018059967332363)) (node (node (lf 10994736873683535806474) (lf 136352864600136) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 52232775720983) (lf 8191093033839028895752) (lf 52232775720983) (lf 52232775720983)) (lf 3195157) (lf 9150620974244193681436))) (node (node (node (lf 13422895236) (lf 1117019159478976552) (lf 13422895236) (lf 13422895236)) (node (lf 105015777091735) (lf 1130496974085505032) (lf 105015777091735) (lf 105015777091735)) (node (lf 6913024067) (lf 828753600967917590) (lf 6913024067) (lf 6913024067)) (lf 3359063)) (node (node (lf 10805747849) (lf 1008922871206674484) (lf 10805747849) (lf 10805747849)) (node (lf 13624713411) (lf 138001997414426) (lf 13624713411) (lf 13624713411)) (node (lf 7315742765) (lf 8781559997477323096102) (lf 7315742765) (lf 7315742765)) (lf 125351036780555)) (node (node (lf 15100813469) (lf 12482953274) (lf 15100813469) (lf 15100813469)) (node (lf 14631395522) (lf 134703329247300) (lf 14631395522) (lf 14631395522)) (lf 136905708437688) (lf 85769020833820)) (node (node (lf 11068262641749675245580) (lf 9150611997831264501844) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 66526426865737) (lf 7969876220142187741192) (lf 66526426865737) (lf 66526426865737)) (lf 3522845) (lf 100059182432296)))) (node (node (node (node (lf 286731) (lf 12214255656) (lf 286731) (lf 286731)) (node (lf 1958065) (lf 1117019159478976598) (lf 1958065) (lf 1958065)) (node (lf 12765696389844703002650) (lf 747674506507796492) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3178801)) (node (node (lf 3288473613) (lf 900814489246040108) (lf 3288473613) (lf 3288473613)) (node (lf 11585104751532957909018) (lf 1103472078054785036) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6913024039) (lf 891800691847462938) (lf 6913024039) (lf 6913024039)) (lf 3506533)) (node (node (lf 85232590831888008332066826) (lf 15435874356) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907571875973) (lf 1130494776941264932) (lf 125907571875973) (lf 125907571875973)) (node (lf 1007715) (lf 972888582535184458) (lf 1007715) (lf 1007715)) (lf 125351036878859)) (node (node (lf 125905692565667) (lf 125357211287616) (lf 125905692565667) (lf 125905692565667)) (node (lf 1728595) (lf 1130525565414785092) (lf 1728595) (lf 1728595)) (lf 1810621) (lf 837755299711893532))) (node (node (node (lf 2483101701) (lf 1026930672914726952) (lf 2483101701) (lf 2483101701)) (node (lf 12953460909) (lf 9150612004428334268512) (lf 12953460909) (lf 12953460909)) (node (lf 1826911) (lf 6494001588452941152268) (lf 1826911) (lf 1826911)) (lf 3506491)) (node (node (lf 46732801187861) (lf 9150566939844758159404) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356244511) (lf 1103486372243030036) (lf 35738356244511) (lf 35738356244511)) (node (lf 1108016365720846502) (lf 882806693040783396) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359091)) (node (node (lf 121506840682637) (lf 8265096208204882935862) (lf 121506840682637) (lf 121506840682637)) (node (lf 126457260597442) (lf 1130507971215212582) (lf 126457260597442) (lf 126457260597442)) (lf 2056419) (lf 13422362635)) (node (node (lf 22542605918217) (lf 1117002666804428872) (lf 22542605918217) (lf 22542605918217)) (node (lf 12544308436063486509076) (lf 5903624711100845686792) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3260681) (lf 10469687324))) (node (node (node (lf 7231862348606289805445) (lf 136347495612456) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 34638307680295) (lf 138002266234954) (lf 34638307680295) (lf 34638307680295)) (node (lf 193520556769312) (lf 7010483405318030360596) (lf 193520556769312) (lf 193520556769312)) (lf 3227975)) (node (node (lf 12282159251) (lf 1008906378532012084) (lf 12282159251) (lf 12282159251)) (node (lf 106115557171377) (lf 1130534358420930582) (lf 106115557171377) (lf 106115557171377)) (node (lf 1621361843396739112) (lf 909828290939273254) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3441021)) (node (node (lf 4228112407) (lf 126456051843126) (lf 4228112407) (lf 4228112407)) (node (lf 119310502125765) (lf 1103486374122078256) (lf 119310502125765) (lf 119310502125765)) (lf 8121147479) (lf 868363)) (node (node (lf 102815948431523) (lf 1035944469373567060) (lf 102815948431523) (lf 102815948431523)) (node (lf 52232641372183) (lf 7305658325498614562824) (lf 52232641372183) (lf 52232641372183)) (lf 3227927) (lf 136349911810076))) (node (node (node (lf 614411) (lf 16643981352) (lf 614411) (lf 614411)) (node (lf 100617327796375) (lf 1130507969201946632) (lf 100617327796375) (lf 100617327796375)) (node (lf 15504023779) (lf 8191102048734865047574) (lf 15504023779) (lf 15504023779)) (lf 3342681)) (node (node (lf 14563844233) (lf 14227767348) (lf 14563844233) (lf 14563844233)) (node (lf 14161600707) (lf 138004682096666) (lf 14161600707) (lf 14161600707)) (node (lf 1941733) (lf 7453340383171314171946) (lf 1941733) (lf 1941733)) (lf 94561490010123)) (node (node (lf 1335331) (lf 9150593969139103825978) (lf 1335331) (lf 1335331)) (node (lf 14631395522) (lf 134705074077790) (lf 14631395522) (lf 14631395522)) (lf 2056315) (lf 7822194192156302082076)) (node (node (lf 97318390292645) (lf 1117009263874359380) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709622493385) (lf 5534689831825006821388) (lf 123709622493385) (lf 123709622493385)) (lf 3277089) (lf 5771788328)))) (node (node (node (node (lf 548899) (lf 102261695397928) (lf 548899) (lf 548899)) (node (lf 1564839) (lf 8412724223781565628506) (lf 1564839) (lf 1564839)) (node (lf 9224371956933029675210) (lf 891789696731136012) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3375413)) (node (node (lf 1204243) (lf 8265096202707324796972) (lf 1204243) (lf 1204243)) (node (lf 1126004373065261226) (lf 134702523580428) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 6912794663) (lf 999903577189629978) (lf 6912794663) (lf 6912794663)) (lf 3342697)) (node (node (lf 18143888236565) (lf 8043618185729653817398) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670170696942895236) (lf 1130507971080994852) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 811059) (lf 7969885257028256448574) (lf 811059) (lf 811059)) (lf 864791188308672523)) (node (node (lf 1026915284114751620) (lf 136352327729216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698586323) (lf 1103512763877933126) (lf 14698586323) (lf 14698586323)) (lf 3227907) (lf 864776897476165660))) (node (node (node (lf 2483200005) (lf 116554004594728) (lf 2483200005) (lf 2483200005)) (node (lf 3959873587) (lf 1117015860944126048) (lf 3959873587) (lf 3959873587)) (node (lf 12913153249393756454942) (lf 828759097855049740) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3309887)) (node (node (lf 10537312403) (lf 9150593961442522431532) (lf 10537312403) (lf 10537312403)) (node (lf 1432179320012849182) (lf 137998775828502) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 9076870067985174806694) (lf 8191246171619522560036) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3252619)) (node (node (lf 990879889489035404) (lf 981884780365398070) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1646665) (lf 1103500667102363686) (lf 1646665) (lf 1646665)) (lf 1859763) (lf 14227767307)) (node (node (lf 2751782921) (lf 8486511190180933402696) (lf 2751782921) (lf 2751782921)) (node (lf 119311307415701) (lf 720650709317664776) (lf 119311307415701) (lf 119311307415701)) (lf 3244301) (lf 8412724189696705167388))) (node (node (node (lf 581639) (lf 14630469672) (lf 581639) (lf 581639)) (node (lf 65425170161687) (lf 1103464381204840456) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101305049) (lf 6494001592850987663380) (lf 15101305049) (lf 15101305049)) (lf 3457357)) (node (node (lf 12416376981) (lf 12482723892) (lf 12416376981) (lf 12416376981)) (node (lf 869299194305118368) (lf 138000118136858) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 61030076604459) (lf 7305766428382346068006) (lf 61030076604459) (lf 61030076604459)) (lf 3383707)) (node (node (lf 53328528793629) (lf 864793388808405050) (lf 53328528793629) (lf 53328528793629)) (node (lf 13490495625) (lf 1130512369932877872) (lf 13490495625) (lf 13490495625)) (lf 7986667575) (lf 85765396955164)) (node (node (lf 26941055131685) (lf 9150566961834990714964) (lf 26941055131685) (lf 26941055131685)) (node (lf 53332287348821) (lf 7305703361494888349704) (lf 53332287348821) (lf 53332287348821)) (lf 3162395) (lf 954857684640038952))) (node (node (node (lf 80999653353768227677749252) (lf 981879282806980652) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9076653869361651925142) (lf 1130512367248523272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504007331) (lf 8191147084731138834454) (lf 15504007331) (lf 15504007331)) (lf 3473755)) (node (node (lf 14564139169) (lf 7114244148) (lf 14564139169) (lf 14564139169)) (node (lf 8338874188302428700867) (lf 1103478676466827296) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1648378493627318350) (lf 7305766433879904206896) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 94563771711499)) (node (node (lf 11208532131) (lf 126456320278586) (lf 11208532131) (lf 11208532131)) (node (lf 182526178574404) (lf 1130512370872401982) (lf 182526178574404) (lf 182526178574404)) (lf 2056411) (lf 819740897712701468)) (node (node (lf 97318390243469) (lf 119853881704534) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564368585) (lf 6124985642184786214924) (lf 14564368585) (lf 14564368585)) (lf 3260711) (lf 126450682724392)))) (node (node (node (node (lf 1597573) (lf 105558888153128) (lf 1597573) (lf 1597573)) (node (lf 1450033) (lf 1035947768177016922) (lf 1450033) (lf 1450033)) (node (lf 1126021967331868874) (lf 6125039685380314759180) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3506485)) (node (node (lf 10134659219) (lf 981879282807259180) (lf 10134659219) (lf 10134659219)) (node (lf 12685107373) (lf 972854493581082636) (lf 12685107373) (lf 12685107373)) (node (lf 131407143526599) (lf 828753601639006240) (lf 131407143526599) (lf 131407143526599)) (lf 3506539)) (node (node (lf 1279039888305635348) (lf 837769593363054646) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 56630151028807) (lf 1130525563267301412) (lf 56630151028807) (lf 56630151028807)) (node (lf 2056437) (lf 8191327250706466537534) (lf 2056437) (lf 2056437)) (lf 954865381221548043)) (node (node (lf 10846928731713944436742) (lf 8486457146985404858440) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14698569875) (lf 1103503968992739416) (lf 14698569875) (lf 14698569875)) (lf 3318163) (lf 8265096193911231774748))) (node (node (node (lf 11074084997) (lf 1035944469373550632) (lf 11074084997) (lf 11074084997)) (node (lf 12282388627) (lf 1117018059967381604) (lf 12282388627) (lf 12282388627)) (node (lf 15034212570) (lf 101165002080276) (lf 15034212570) (lf 15034212570)) (lf 3440961)) (node (node (lf 14295474325) (lf 125355869110316) (lf 14295474325) (lf 14295474325)) (node (lf 105565935583414) (lf 1103473178237517846) (lf 105565935583414) (lf 105565935583414)) (node (lf 8121016393) (lf 7453250308979743342630) (lf 8121016393) (lf 8121016393)) (lf 3449251)) (node (node (lf 8117414157133615890572) (lf 119858981978166) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5973286983) (lf 1130500274902138922) (lf 5973286983) (lf 5973286983)) (lf 958565) (lf 1026943867054456839)) (node (node (lf 3288670217) (lf 125357748158536) (lf 3288670217) (lf 3288670217)) (node (lf 9002984002601856041108) (lf 6493974564656153624584) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3260687) (lf 1026906484061798428))) (node (node (node (lf 79791760605864921497911300) (lf 125351439925288) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 105015777091763) (lf 1130491476527284232) (lf 105015777091763) (lf 105015777091763)) (node (lf 1859683) (lf 720658405899059222) (lf 1859683) (lf 1859683)) (lf 3424597)) (node (node (lf 14563942551) (lf 1026930672914726964) (lf 14563942551) (lf 14563942551)) (node (lf 4765294659) (lf 138001460477978) (lf 4765294659) (lf 4765294659)) (node (lf 109412288167125515646877738) (lf 7453376409769309945894) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 10469212171)) (node (node (lf 10625612834976808796176) (lf 109963645616186) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 6107553867) (lf 1130525564072607792) (lf 6107553867) (lf 6107553867)) (lf 136356019617974) (lf 85767678656540)) (node (node (lf 26941055082509) (lf 9150593983432754987092) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526963769431) (lf 7305766411889671651336) (lf 66526963769431) (lf 66526963769431)) (lf 3293467) (lf 1035922479140667432))) (node (node (node (lf 11544002701) (lf 11543150636) (lf 11544002701) (lf 11544002701)) (node (lf 136902151184567) (lf 1103503963624030216) (lf 136902151184567) (lf 136902151184567)) (node (lf 107598678076771388835266596) (lf 7453376400973216923670) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277151)) (node (node (lf 972878685320429716) (lf 1117012562409111604) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 55531042054213) (lf 1103489671583268896) (lf 55531042054213) (lf 55531042054213)) (node (lf 1958125) (lf 7969903263730184568880) (lf 1958125) (lf 1958125)) (lf 1116987273641295883)) (node (node (lf 12013887651) (lf 954868681233039424) (lf 12013887651) (lf 12013887651)) (node (lf 5302214727) (lf 1130525565012131902) (lf 5302214727) (lf 5302214727)) (lf 2056429) (lf 6863008536317934354460)) (node (node (lf 6936768500368374268044) (lf 1035951066443415638) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16711885001) (lf 7010429357724455305228) (lf 16711885001) (lf 16711885001)) (lf 3195179) (lf 837769590141796392))))) (node (node (node (node (node (lf 155653) (lf 1026920777309929512) (lf 155653) (lf 155653)) (node (lf 1450155) (lf 125351439925334) (lf 1450155) (lf 1450155)) (node (lf 52232909840411) (lf 8191020978444014092300) (lf 52232909840411) (lf 52232909840411)) (lf 3457325)) (node (node (lf 9961593097067841011718) (lf 819749697295401004) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 34638576115739) (lf 137998104739852) (lf 34638576115739) (lf 34638576115739)) (node (lf 9003074083391570215076) (lf 101165807435802) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3514795)) (node (node (lf 50031738740763) (lf 125351439925300) (lf 50031738740763) (lf 50031738740763)) (node (lf 125908377182403) (lf 1130525562998865952) (lf 125908377182403) (lf 125908377182403)) (node (lf 974947) (lf 909835988728627270) (lf 974947) (lf 974947)) (lf 5771788299)) (node (node (lf 55528357437477) (lf 8412724209487914467392) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449862223) (lf 1103500669115629636) (lf 7449862223) (lf 7449862223)) (lf 2007229) (lf 819740901202378780))) (node (node (node (lf 1089541) (lf 109956934729768) (lf 1089541) (lf 1089541)) (node (lf 1369129474381381648) (lf 136354072559706) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 15101304989) (lf 7969714092754625363980) (lf 15101304989) (lf 15101304989)) (lf 3391803)) (node (node (lf 46731190509587) (lf 8265123224305089069100) (lf 46731190509587) (lf 46731190509587)) (node (lf 864795044787617948) (lf 1103478675661520916) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 131407143297191) (lf 828755800930730020) (lf 131407143297191) (lf 131407143297191)) (lf 3309935)) (node (node (lf 103914654638229) (lf 8412616117599299239990) (lf 103914654638229) (lf 103914654638229)) (node (lf 98531217821732469624815622) (lf 134702523793446) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2023651) (lf 8781560015069509140550) (lf 2023651) (lf 2023651)) (lf 12885426187)) (node (node (lf 15503646887) (lf 1026930672914841672) (lf 15503646887) (lf 15503646887)) (node (lf 12544308436063486623812) (lf 6124949611188743929864) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3178761) (lf 1008892084881113116))) (node (node (node (lf 11074183301) (lf 125351037157416) (lf 11074183301) (lf 11074183301)) (node (lf 11363716796102272647188) (lf 16643981418) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 193520556818520) (lf 6051252713483388846100) (lf 193520556818520) (lf 193520556818520)) (lf 3195205)) (node (node (lf 10256632915856606773254) (lf 954863182198259764) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 175926222913568) (lf 1103490770423824406) (lf 175926222913568) (lf 175926222913568)) (node (lf 6778593321) (lf 855785095410728998) (lf 6778593321) (lf 6778593321)) (lf 3375485)) (node (node (lf 2080595991) (lf 1026920777712959542) (lf 2080595991) (lf 2080595991)) (node (lf 4899512329) (lf 1130525563669954602) (lf 4899512329) (lf 4899512329)) (lf 2007253) (lf 15301640199)) (node (node (lf 10994736881380184383498) (lf 981901273039814740) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 48934106488855) (lf 6494001586253917896712) (lf 48934106488855) (lf 48934106488855)) (lf 3227925) (lf 126454307012636))) (node (node (node (lf 106507) (lf 15435874344) (lf 106507) (lf 106507)) (node (lf 101717107859607) (lf 1130500272620437512) (lf 101717107859607) (lf 101717107859607)) (node (lf 6913024035) (lf 7010510428015306260502) (lf 6913024035) (lf 6913024035)) (lf 3424599)) (node (node (lf 12416458901) (lf 1026937269984591924) (lf 12416458901) (lf 12416458901)) (node (lf 14161584323) (lf 138002265882650) (lf 14161584323) (lf 14161584323)) (node (lf 893029) (lf 8191327237512327004198) (lf 893029) (lf 893029)) (lf 136347495235595)) (node (node (lf 123708011454621) (lf 8486484160886587736122) (lf 123708011454621) (lf 123708011454621)) (node (lf 1663170) (lf 134703463465030) (lf 1663170) (lf 1663170)) (lf 1121531563521802424) (lf 1116978477548240924)) (node (node (lf 11068532859376786292772) (lf 125358553464916) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 66526963769417) (lf 7969885227341442498568) (lf 66526963769417) (lf 66526963769417)) (lf 3178785) (lf 105557411659816)))) (node (node (node (node (lf 548875) (lf 900822184887795752) (lf 548875) (lf 548875)) (node (lf 1400999) (lf 15435874390) (lf 1400999) (lf 1400999)) (node (lf 12765696389844702937114) (lf 101164465209356) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3211569)) (node (node (lf 2214731785) (lf 8412616112101741101100) (lf 2214731785) (lf 2214731785)) (node (lf 11585104749883086422042) (lf 738667312957390860) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 7449927751) (lf 972865486348091418) (lf 7449927751) (lf 7449927751)) (lf 3539301)) (node (node (lf 85232590957989897477251082) (lf 136347495776308) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 125908377182341) (lf 1103478676735262756) (lf 125908377182341) (lf 125908377182341)) (node (lf 1007699) (lf 999917876880851032) (lf 1007699) (lf 1007699)) (lf 7113965579)) (node (node (lf 125905692565637) (lf 126456722931776) (lf 125905692565637) (lf 125905692565637)) (node (lf 5839167571) (lf 1130514570432561222) (lf 5839167571) (lf 5839167571)) (lf 1126034063100707004) (lf 9150422815860589019164))) (node (node (node (lf 4630585349) (lf 109958276907048) (lf 4630585349) (lf 4630585349)) (node (lf 1466419) (lf 125359358771296) (lf 1466419) (lf 1466419)) (node (lf 53332690034775) (lf 828753600296828940) (lf 53332690034775) (lf 53332690034775)) (lf 3522875)) (node (node (lf 46732801122309) (lf 119858310889516) (lf 46732801122309) (lf 46732801122309)) (node (lf 11732417495893935570974) (lf 1103489670777962516) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1071983720075411622) (lf 891813892295540772) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3391859)) (node (node (lf 103914386137229) (lf 8412670160794827784246) (lf 103914386137229) (lf 103914386137229)) (node (lf 126457260597442) (lf 1103490771497566246) (lf 126457260597442) (lf 126457260597442)) (lf 2056403) (lf 116554004594699)) (node (node (lf 2751782949) (lf 13422477384) (lf 2751782949) (lf 2751782949)) (node (lf 119311307530437) (lf 6124985639985762959368) (lf 119311307530437) (lf 119311307530437)) (lf 3293449) (lf 981870487788011548))) (node (node (node (lf 73735) (lf 704552) (lf 73735) (lf 73735)) (node (lf 34638307680279) (lf 138003608412254) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101321437) (lf 7231844334202947633172) (lf 15101321437) (lf 15101321437)) (lf 3260743)) (node (node (lf 12215050386) (lf 1026920777309929524) (lf 12215050386) (lf 12215050386)) (node (lf 106115557171361) (lf 137999446966298) (lf 106115557171361) (lf 106115557171361)) (node (lf 61030211084331) (lf 972878685722574886) (lf 61030211084331) (lf 61030211084331)) (lf 3473789)) (node (node (lf 6375596055) (lf 12214681654) (lf 6375596055) (lf 6375596055)) (node (lf 14564270279) (lf 1130507971886301232) (lf 14564270279) (lf 14564270279)) (lf 8121147447) (lf 16643981319)) (node (node (lf 12550758563) (lf 1117009263874195540) (lf 12550758563) (lf 12550758563)) (node (lf 103367511432038939215151174) (lf 8191102041038283653128) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3277079) (lf 94561490010152))) (node (node (node (lf 1155085) (lf 819749693805723692) (lf 1155085) (lf 1155085)) (node (lf 105015642742935) (lf 1103489669972656136) (lf 105015642742935) (lf 105015642742935)) (node (lf 15369789635) (lf 7453250300183650320406) (lf 15369789635) (lf 15369789635)) (lf 3359067)) (node (node (lf 14564139157) (lf 119852807929908) (lf 14564139157) (lf 14564139157)) (node (lf 15235342531) (lf 1103472079396962336) (lf 15235342531) (lf 15235342531)) (node (lf 1941677) (lf 855785096081817648) (lf 1941677) (lf 1941677)) (lf 819749693805658123)) (node (node (lf 2617548835) (lf 123157785346106) (lf 2617548835) (lf 2617548835)) (node (lf 7315480645) (lf 138003608961118) (lf 7315480645) (lf 7315480645)) (lf 1007723) (lf 8412490002516081475612)) (node (node (lf 97318390292621) (lf 14227947604) (lf 97318390292621) (lf 97318390292621)) (node (lf 136904298930389) (lf 666609712409772044) (lf 136904298930389) (lf 136904298930389)) (lf 3162407) (lf 119852807651368)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116994970222805032) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1958055) (lf 1008926170412744794) (lf 1958055) (lf 1958055)) (node (lf 1126021967399051474) (lf 909804095509053452) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3391797)) (node (node (lf 1543675923) (lf 954857686116761644) (lf 1543675923) (lf 1543675923)) (node (lf 1126003273486450858) (lf 101164466003980) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 61029808365607) (lf 972886377069330458) (lf 61029808365607) (lf 61029808365607)) (lf 3359083)) (node (node (lf 18143888236557) (lf 8264979114614571089974) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026937276495052932) (lf 1103490771363348516) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 679987) (lf 8191246185913173721150) (lf 679987) (lf 679987)) (lf 954863182198259723)) (node (node (lf 125355399856260) (lf 954873077937373256) (lf 125355399856260) (lf 125355399856260)) (node (lf 14295916739) (lf 1130534361642156102) (lf 14295916739) (lf 14295916739)) (lf 3252619) (lf 105563585773596))) (node (node (node (lf 4630683653) (lf 981901273039798312) (lf 4630683653) (lf 4630683653)) (node (lf 3959840787) (lf 15033253984) (lf 3959840787) (lf 3959840787)) (node (lf 12913148743045081579550) (lf 855785093665898508) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3350935)) (node (node (lf 14295408787) (lf 123156845821996) (lf 14295408787) (lf 14295408787)) (node (lf 106115691405495) (lf 1103469879702585366) (lf 106115691405495) (lf 106115691405495)) (node (lf 8121016421) (lf 8191264186018032074788) (lf 8121016421) (lf 8121016421)) (lf 3375481)) (node (node (lf 990895282853224596) (lf 1008906378532274230) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 48933166964805) (lf 1130525563401519142) (lf 48933166964805) (lf 48933166964805)) (lf 1728691) (lf 123151745466379)) (node (node (lf 26940786647049) (lf 9150593976835685220424) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510330671253) (lf 972852292208508936) (lf 121510330671253) (lf 121510330671253)) (lf 3162383) (lf 9150593952646429409308))) (node (node (node (lf 1122313) (lf 1026943867054456872) (lf 1122313) (lf 1122313)) (node (lf 11437512784544503578662) (lf 1130485978969063432) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101304993) (lf 828753600833699860) (lf 15101304993) (lf 15101304993)) (lf 3490125)) (node (node (lf 14563860629) (lf 1026926274868150324) (lf 14563860629) (lf 14563860629)) (node (lf 869299194305052832) (lf 138000520839194) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 58830516477995) (lf 7969849215037097885734) (lf 58830516477995) (lf 58830516477995)) (lf 864776894657298443)) (node (node (lf 53330676293663) (lf 8043645209526441345082) (lf 53330676293663) (lf 53330676293663)) (node (lf 14564270217) (lf 1130514568956166192) (lf 14564270217) (lf 14564270217)) (lf 16712130791) (lf 819740897712603164)) (node (node (lf 26941055131661) (lf 119860995244116) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106603593) (lf 855785093397463048) (lf 48934106603593) (lf 48934106603593)) (lf 3195163) (lf 94563771711528))) (node (node (node (lf 94568470126724) (lf 1008900880973856812) (lf 94568470126724) (lf 94568470126724)) (node (lf 9076626847213796245654) (lf 1130514566271811592) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1876069) (lf 7305766419586253045782) (lf 1876069) (lf 1876069)) (lf 3490139)) (node (node (lf 14564139145) (lf 136347495612468) (lf 14564139145) (lf 14564139145)) (node (lf 1613893) (lf 134702523744288) (lf 1613893) (lf 1613893)) (node (lf 201218077835342) (lf 7969849220534656024624) (lf 201218077835342) (lf 201218077835342)) (lf 1008900880973791243)) (node (node (lf 11476967587) (lf 12483117114) (lf 11476967587) (lf 11476967587)) (node (lf 182526178574348) (lf 1130514569895690302) (lf 182526178574348) (lf 182526178574348)) (lf 2056379) (lf 1026906483658752028)) (node (node (lf 130304007577741) (lf 1117012562409111638) (lf 130304007577741) (lf 130304007577741)) (node (lf 16711885013) (lf 6272559594774731063308) (lf 16711885013) (lf 16711885013)) (lf 3309863) (lf 7113965608)))) (node (node (node (node (lf 1335443) (lf 981890277923356712) (lf 1335443) (lf 1335443)) (node (lf 35737416605737) (lf 9150621008329054142554) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101305051) (lf 828750301761896460) (lf 15101305051) (lf 15101305051)) (lf 3522869)) (node (node (lf 12013723795) (lf 1008900880974135340) (lf 12013723795) (lf 12013723795)) (node (lf 12685107357) (lf 1130525561656688652) (lf 12685107357) (lf 12685107357)) (node (lf 131407143526567) (lf 6494001601647080685604) (lf 131407143526567) (lf 131407143526567)) (lf 3539307)) (node (node (lf 1279039888305635340) (lf 9150422830154240180278) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 56630687899719) (lf 1130534359360454692) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007267) (lf 7453376426261984362564) (lf 2007267) (lf 2007267)) (lf 102260353220619)) (node (node (lf 10847144904496058220550) (lf 954873079279550536) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 981901281160872082) (lf 1130534363252768862) (lf 981901281160872082) (lf 981901281160872082)) (lf 3416479) (lf 954848890023739420))) (node (node (node (lf 13221568645) (lf 116555346772008) (lf 13221568645) (lf 13221568645)) (node (lf 12550824099) (lf 15301689444) (lf 12550824099) (lf 12550824099)) (node (lf 1835231) (lf 855765297221812244) (lf 1835231) (lf 1835231)) (lf 3506497)) (node (node (lf 14295408773) (lf 126455380754476) (lf 14295408773) (lf 14295408773)) (node (lf 1581121) (lf 1103475377260806166) (lf 1581121) (lf 1581121)) (node (lf 8121016361) (lf 828759099599880230) (lf 8121016361) (lf 8121016361)) (lf 3506553)) (node (node (lf 2214846491) (lf 8412724203990356328502) (lf 2214846491) (lf 2214846491)) (node (lf 48933166964745) (lf 1130507971483648042) (lf 48933166964745) (lf 48933166964745)) (lf 958549) (lf 1026943867054456843)) (node (node (lf 1400875) (lf 126457259802696) (lf 1400875) (lf 1400875)) (node (lf 9003002017000365523092) (lf 6125057697579801018376) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293455) (lf 9150611967044938924060))) (node (node (node (lf 9740205152082650513412) (lf 1117018059967332392) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101717107957927) (lf 1103472077786349576) (lf 101717107957927) (lf 101717107957927)) (node (lf 6913040483) (lf 855766396733440022) (lf 6913040483) (lf 6913040483)) (lf 3473749)) (node (node (lf 12416376969) (lf 1117002666804314164) (lf 12416376969) (lf 12416376969)) (node (lf 5033730115) (lf 134703328296986) (lf 5033730115) (lf 5033730115)) (node (lf 1941613) (lf 7969885243834116915238) (lf 1941613) (lf 1941613)) (lf 94560953106443)) (node (node (lf 10625756950164884652048) (lf 9150539925943575281722) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 7181262915) (lf 1130534360165761072) (lf 7181262915) (lf 7181262915)) (lf 2039929) (lf 981870486713860124)) (node (node (lf 59926672416805) (lf 123159530176596) (lf 59926672416805) (lf 59926672416805)) (node (lf 66526426882121) (lf 7969849198544423469064) (lf 66526426882121) (lf 66526426882121)) (lf 3375389) (lf 94565113888808))) (node (node (node (lf 94568470126724) (lf 7379517379178834346028) (lf 94568470126724) (lf 94568470126724)) (node (lf 16711622839) (lf 1130525561388253192) (lf 16711622839) (lf 16711622839)) (node (lf 125909316706469) (lf 8781541974282720559126) (lf 125909316706469) (lf 125909316706469)) (lf 3318163)) (node (node (lf 972878684649324680) (lf 14630469684) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 6778691653) (lf 1103490771094913056) (lf 6778691653) (lf 6778691653)) (node (lf 1958065) (lf 882809992917844030) (lf 1958065) (lf 1958065)) (lf 11543085067)) (node (node (lf 8338730055520019054755) (lf 116561118134336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6375989323) (lf 1130534361105285182) (lf 6375989323) (lf 6375989323)) (lf 2056413) (lf 7379517370382741323804)) (node (node (lf 8707709976289488486564) (lf 123152416637014) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1117015867454554312) (lf 7231790286609372577804) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3309867) (lf 864791188308672552))))) (node (node (node (node (node (lf 286725) (lf 1035927976698888232) (lf 286725) (lf 286725)) (node (lf 1450151) (lf 1117018059967332438) (lf 1450151) (lf 1450151)) (node (lf 50033349713947) (lf 8781316788803793485836) (lf 50033349713947) (lf 50033349713947)) (lf 3506477)) (node (node (lf 1140957193) (lf 9150404810258172526636) (lf 1140957193) (lf 1140957193)) (node (lf 34638576050203) (lf 720652914447876108) (lf 34638576050203) (lf 34638576050203)) (node (lf 1099008066820014244) (lf 855771894291628058) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3424613)) (node (node (lf 50031738707987) (lf 1117018059967332404) (lf 50031738707987) (lf 50031738707987)) (node (lf 125908377215173) (lf 1130534359092019232) (lf 125908377215173) (lf 125908377215173)) (node (lf 974931) (lf 972886383511928902) (lf 974931) (lf 974931)) (lf 119852807651339)) (node (node (lf 55528894308389) (lf 9150593972437638709312) (lf 55528894308389) (lf 55528894308389)) (node (lf 1843401) (lf 972885279906660420) (lf 1843401) (lf 1843401)) (lf 1941725) (lf 9150404801462079504412))) (node (node (node (lf 872488965) (lf 981894675969933352) (lf 872488965) (lf 872488965)) (node (lf 1450157) (lf 8486529217773582450784) (lf 1450157) (lf 1450157)) (node (lf 14832803997) (lf 828752500785184780) (lf 14832803997) (lf 14832803997)) (lf 3440955)) (node (node (lf 46732801122323) (lf 8486484153190006341676) (lf 46732801122323) (lf 46732801122323)) (node (lf 1564735) (lf 134702523645972) (lf 1564735) (lf 1564735)) (node (lf 135805189808295) (lf 828759099465662500) (lf 135805189808295) (lf 135805189808295)) (lf 3342703)) (node (node (lf 121506840682645) (lf 9150485880549023481910) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217821735768159698950) (lf 101166210834470) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023635) (lf 8781623065464292442182) (lf 2023635) (lf 2023635)) (lf 954873077803057159)) (node (node (lf 126456052375714) (lf 1035937872303800392) (lf 126456052375714) (lf 126456052375714)) (node (lf 12544308436063486623764) (lf 6493884492663606050824) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3211529) (lf 85769021210652))) (node (node (node (lf 13221666949) (lf 126450683002920) (lf 13221666949) (lf 13221666949)) (node (lf 1387172460461588500) (lf 16845283354) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1585320401457315872) (lf 6125039689778361270292) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3162439)) (node (node (lf 10256777031044682629126) (lf 100061329932340) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115691421873) (lf 1130514567211335702) (lf 106115691421873) (lf 106115691421873)) (node (lf 8120770601) (lf 882806693175001126) (lf 8120770601) (lf 8120770601)) (lf 3391869)) (node (node (lf 4228112411) (lf 125356540198966) (lf 4228112411) (lf 4228112411)) (node (lf 5973286921) (lf 1130534359763107882) (lf 5973286921) (lf 5973286921)) (lf 2023543) (lf 15435874315)) (node (node (lf 10994736881380117200906) (lf 1008922871206690900) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 52232641470535) (lf 828753600028393480) (lf 52232641470535) (lf 52232641470535)) (lf 3162391) (lf 1116978477548781596))) (node (node (node (lf 221195) (lf 136347495776296) (lf 221195) (lf 221195)) (node (lf 135802102669463) (lf 134702523547656) (lf 135802102669463) (lf 135802102669463)) (node (lf 7181459523) (lf 7305658333195195957270) (lf 7181459523) (lf 7181459523)) (lf 3490135)) (node (node (lf 14563942549) (lf 116555346772020) (lf 14563942549) (lf 14563942549)) (node (lf 15235326147) (lf 138003205521434) (lf 15235326147) (lf 15235326147)) (node (lf 7315693613) (lf 8781650069469870669862) (lf 7315693613) (lf 7315693613)) (lf 327687)) (node (node (lf 15101075617) (lf 981886980462428218) (lf 15101075617) (lf 15101075617)) (node (lf 1786059) (lf 138002266783818) (lf 1786059) (lf 1786059)) (lf 1121531563521802424) (lf 10469310492)) (node (node (lf 11068532857727317475340) (lf 9150621005030519259220) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12691792317210438565960) (lf 7969903241739952013320) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3211553) (lf 109955995041832)))) (node (node (node (node (lf 286739) (lf 954865381221548072) (lf 286739) (lf 286739)) (node (lf 1564843) (lf 868438) (lf 1564843) (lf 1564843)) (node (lf 12765696388194831515674) (lf 855760899175301132) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3244337)) (node (node (lf 3288473609) (lf 900814490588217388) (lf 3288473609) (lf 3288473609)) (node (lf 9224227824150620029098) (lf 1130494775330652172) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7449927719) (lf 855774093314916378) (lf 7449927719) (lf 7449927719)) (lf 3211625)) (node (node (lf 85232590957989897410068490) (lf 868404) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1026937276696404162) (lf 134702523777060) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1007667) (lf 7305793463174249873470) (lf 1007667) (lf 1007667)) (lf 136347495333899)) (node (node (lf 94569074278532) (lf 1116998268758081600) (lf 94569074278532) (lf 94569074278532)) (node (lf 6107603027) (lf 1103500669249847366) (lf 6107603027) (lf 6107603027)) (lf 3187075) (lf 102265050841116))) (node (node (node (lf 1409392645) (lf 1117002666804314152) (lf 1409392645) (lf 1409392645)) (node (lf 3691421747) (lf 9150621011627589025888) (lf 3691421747) (lf 3691421747)) (node (lf 53332690034767) (lf 828755799320117260) (lf 53332690034767) (lf 53332690034767)) (lf 3244351)) (node (node (lf 10182836931262867980292) (lf 8412724198492798189612) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1432179870104240158) (lf 1103490770289606676) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1108012517094375590) (lf 7453340379872779288612) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3424627)) (node (node (lf 121506572181645) (lf 954863183674900534) (lf 121506572181645) (lf 121506572181645)) (node (lf 15436677319) (lf 1130512369261789222) (lf 15436677319) (lf 15436677319)) (lf 2056371) (lf 1117009263874179083)) (node (node (lf 26940786663433) (lf 9150566955237920948296) (lf 26940786663433) (lf 26940786663433)) (node (lf 117112149942421) (lf 6493920521460625080328) (lf 117112149942421) (lf 117112149942421)) (lf 3326217) (lf 9150566931048665137180))) (node (node (node (lf 188423) (lf 119853881704488) (lf 188423) (lf 188423)) (node (lf 34638307581975) (lf 1130480481410842632) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101321433) (lf 7305631310497920057364) (lf 15101321433) (lf 15101321433)) (lf 3293511)) (node (node (lf 10805764245) (lf 100062672109620) (lf 10805764245) (lf 10805764245)) (node (lf 106115557105825) (lf 137999715434522) (lf 106115557105825) (lf 106115557105825)) (node (lf 59930564976683) (lf 999900283486847014) (lf 59930564976683) (lf 59930564976683)) (lf 3506557)) (node (node (lf 6375858207) (lf 136351656640566) (lf 6375858207) (lf 6375858207)) (node (lf 13490512009) (lf 1103489672657010736) (lf 13490512009) (lf 13490512009)) (lf 7986798679) (lf 16643981323)) (node (node (lf 102266125508770) (lf 14227783764) (lf 102266125508770) (lf 102266125508770)) (node (lf 103367511405016791359471638) (lf 828759097586614280) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3293463) (lf 819749693805658152))) (node (node (node (lf 1946296333) (lf 954857684640104492) (lf 1946296333) (lf 1946296333)) (node (lf 135801968320663) (lf 1130511267736879112) (lf 135801968320663) (lf 135801968320663)) (node (lf 15369789603) (lf 7010555464011580047382) (lf 15369789603) (lf 15369789603)) (lf 3391835)) (node (node (lf 12416458889) (lf 123151745466420) (lf 12416458889) (lf 12416458889)) (node (lf 14161633475) (lf 1130494776672829472) (lf 14161633475) (lf 14161633475)) (node (lf 15906676909) (lf 882806693846089776) (lf 15906676909) (lf 15906676909)) (lf 864785690750451723)) (node (node (lf 2885984291) (lf 125356808634426) (lf 2885984291) (lf 2885984291)) (node (lf 5033730061) (lf 1103489673596534846) (lf 5033730061) (lf 5033730061)) (lf 1007707) (lf 9150359765465805717532)) (node (node (lf 95119232770189) (lf 136353669906516) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101272277) (lf 5903624713299868942348) (lf 15101272277) (lf 15101272277)) (lf 3211559) (lf 123151745187880)))) (node (node (node (node (lf 1204357) (lf 12482723880) (lf 1204357) (lf 1204357)) (node (lf 1958079) (lf 123159932829786) (lf 1958079) (lf 1958079)) (node (lf 1126021967399051466) (lf 972854491231764492) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3424565)) (node (node (lf 1812111379) (lf 9150539918246993887276) (lf 1812111379) (lf 1812111379)) (node (lf 1126004372998078634) (lf 1130507969470382092) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 65428391780391) (lf 6125057710773940551712) (lf 65428391780391) (lf 65428391780391)) (lf 3441003)) (node (node (lf 15944730714125) (lf 8412553067204515938358) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276696404100) (lf 1103492970386636836) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 111830139851395718072385586) (lf 8781541996272953114686) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1008906378532012043)) (node (node (lf 125355869642884) (lf 8265096218100487585864) (lf 125355869642884) (lf 125355869642884)) (node (lf 14295916691) (lf 1130525565817438282) (lf 14295916691) (lf 14295916691)) (lf 3260675) (lf 8486403079600620503068))) (node (node (node (lf 9463472261) (lf 1008922871206674472) (lf 9463472261) (lf 9463472261)) (node (lf 12550856883) (lf 136354475212896) (lf 12550856883) (lf 12550856883)) (node (lf 15034212570) (lf 738671705165348884) (lf 15034212570) (lf 15034212570)) (lf 3375425)) (node (node (lf 117108525670547) (lf 1026915280154820652) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953575607) (lf 1130491477466808342) (lf 12953575607) (lf 12953575607)) (node (lf 6913040457) (lf 8191327236412815376420) (lf 6913040457) (lf 6913040457)) (lf 3408249)) (node (node (lf 990895282853224588) (lf 1116992771199778870) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4899528773) (lf 1103512761730449446) (lf 4899528773) (lf 4899528773)) (lf 9224480056518695862450) (lf 704523)) (node (node (lf 3288670245) (lf 123158724870216) (lf 3288670245) (lf 3288670245)) (node (lf 9003002018649834406084) (lf 6051252706886319079432) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3211535) (lf 123155772080156))) (node (node (node (lf 9740061023700435124228) (lf 1117015860944044072) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11437512784544503578646) (lf 137997836304392) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101272225) (lf 882806691967041556) (lf 15101272225) (lf 15101272225)) (lf 3375445)) (node (node (lf 10805764233) (lf 105560230330420) (lf 10805764233) (lf 10805764233)) (node (lf 869299194036617376) (lf 16443179034) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 109412288176133265261609034) (lf 8191210143922015158310) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 1008892084880637963)) (node (node (lf 53330676293661) (lf 864793390150582330) (lf 53330676293661) (lf 53330676293661)) (node (lf 972888033719779464) (lf 1103500667773452336) (lf 972888033719779464) (lf 972888033719779464)) (lf 16712130743) (lf 837755296490520604)) (node (node (lf 59926672416811) (lf 8412724220483030745172) (lf 59926672416811) (lf 59926672416811)) (node (lf 66526426882133) (lf 882806691161735176) (lf 66526426882133) (lf 66526426882133)) (lf 3244315) (lf 981879282806915112))) (node (node (node (lf 10470137988) (lf 94565113954348) (lf 10470137988) (lf 10470137988)) (node (lf 9076653868811560468630) (lf 1103500665089097736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315693637) (lf 7969849206241004863510) (lf 7315693637) (lf 7315693637)) (lf 3539291)) (node (node (lf 828750302433935496) (lf 704564) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 5704851525) (lf 1103486373048336416) (lf 5704851525) (lf 5704851525)) (node (lf 201218077802574) (lf 7969885249331675054128) (lf 201218077802574) (lf 201218077802574)) (lf 1026915279751708683)) (node (node (lf 12013838499) (lf 136351925076026) (lf 12013838499) (lf 12013838499)) (node (lf 1495254454881517580) (lf 1103500668712976446) (lf 1495254454881517580) (lf 1495254454881517580)) (lf 1007725) (lf 85769020932124)) (node (node (lf 103915460010125) (lf 14630469718) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101272265) (lf 6493920523659648335884) (lf 15101272265) (lf 15101272265)) (lf 3326247) (lf 136347495333928)))) (node (node (node (node (lf 1597587) (lf 105560230330408) (lf 1597587) (lf 1597587)) (node (lf 26941055115281) (lf 126458467762266) (lf 26941055115281) (lf 26941055115281)) (node (lf 14832853205) (lf 7010483400919983849484) (lf 14832853205) (lf 14832853205)) (lf 3359031)) (node (node (lf 14161207443) (lf 94565114232876) (lf 14161207443) (lf 14161207443)) (node (lf 12953559213) (lf 137998641610772) (lf 12953559213) (lf 12953559213)) (node (lf 127008828350631) (lf 828753601907441700) (lf 127008828350631) (lf 127008828350631)) (lf 3162479)) (node (node (lf 1279038238836817932) (lf 102266795671606) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 56630687948871) (lf 1130496976098770982) (lf 56630687948871) (lf 56630687948871)) (node (lf 2007251) (lf 7969885260326791331908) (lf 2007251) (lf 2007251)) (lf 1116994970222805003)) (node (node (lf 10847144912192706764806) (lf 9150539933640156676168) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1744981) (lf 5460866824533992112136) (lf 1744981) (lf 1744981)) (lf 3449251) (lf 9150539909450900865052))) (node (node (node (lf 10000375941) (lf 1117009263874179112) (lf 10000375941) (lf 10000375941)) (node (lf 12550824083) (lf 136354743648356) (lf 12550824083) (lf 12550824083)) (node (lf 1827034) (lf 882786895388688404) (lf 1827034) (lf 1827034)) (lf 3522881)) (node (node (lf 117108525670533) (lf 1116987273641803820) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356162593) (lf 1130496975025029142) (lf 35738356162593) (lf 35738356162593)) (node (lf 6912811049) (lf 7010555472807673069606) (lf 6912811049) (lf 6912811049)) (lf 3539321)) (node (node (lf 2214846487) (lf 9150593966940080570422) (lf 2214846487) (lf 2214846487)) (node (lf 4899528713) (lf 1130512369530224682) (lf 4899528713) (lf 4899528713)) (lf 958517) (lf 15033171979)) (node (node (lf 58827831877675) (lf 1117002666804592712) (lf 58827831877675) (lf 58827831877675)) (node (lf 9003002018649834291348) (lf 6493992579054663139336) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3326223) (lf 125354795368476))) (node (node (node (lf 9740205152083120300038) (lf 15301640232) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 101717107957911) (lf 1130493675550572552) (lf 101717107957911) (lf 101717107957911)) (node (lf 7181475939) (lf 999881586956779542) (lf 7181475939) (lf 7181475939)) (lf 3490133)) (node (node (lf 14563860617) (lf 13422362676) (lf 14563860617) (lf 14563860617)) (node (lf 5033746499) (lf 138001863180314) (lf 5033746499) (lf 5033746499)) (node (lf 7315742821) (lf 8191246172719034187814) (lf 7315742821) (lf 7315742821)) (lf 3489988615)) (node (node (lf 10625756967207516225552) (lf 116560715481146) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 7181393995) (lf 134702926594110) (lf 7181393995) (lf 7181393995)) (lf 1693419988264583256) (lf 1008892084880736284)) (node (node (lf 59926672416781) (lf 8486529211176512684116) (lf 59926672416781) (lf 59926672416781)) (node (lf 53332287332425) (lf 8191210127429340741640) (lf 53332287332425) (lf 53332287332425)) (lf 3440925) (lf 1116987273641295912))) (node (node (node (lf 253969) (lf 819749695953223724) (lf 253969) (lf 253969)) (node (lf 16711688377) (lf 1130534357481406472) (lf 16711688377) (lf 16711688377)) (node (lf 1099008066820260036) (lf 8781623039076013375510) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3375457)) (node (node (lf 972878685320429704) (lf 1026943867054456884) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 97926681115941660810297348) (lf 1103492970118201376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941681) (lf 891817192172601406) (lf 1941681) (lf 1941681)) (lf 105557411659787)) (node (node (lf 1351717) (lf 105560230510656) (lf 1351717) (lf 1351717)) (node (lf 7449731147) (lf 1103490773510832196) (lf 7449731147) (lf 7449731147)) (lf 2056381) (lf 7822239228152575868956)) (node (node (lf 8707655931444491223180) (lf 1117015860944044118) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1794139) (lf 7305577262904345001996) (lf 1794139) (lf 1794139)) (lf 3326251) (lf 900819985864507432))))))
set_option maxRecDepth 524288 in
private def p22969 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b456c422395ce0d1c111426185c20ca2111c04d036a2a7c145824910d206e40d98ad9159e2b44022817304ca063c55980e503a207cc0f58df5159a2a145698dcf011a009c02c85a50d82171c2fc80c5001e070a0dac28b10d22b6413c81b501b203bc52b82231c2a06ec1038ad48447098410485a0836b06d456a857f0afa028c09a87c91512233c5678223040e0a2c56c827910d22b4470a81ab01ba295a111c66f036b15fc2be80a3026a2b341458ad904f221a42b58575036a1ddc3c9878b057e37e456d81a904c22b420dacacd0afe15f4051813505162b6413c851b0a5a2a240da83b904460afc56d826301f2235e01b8076844725ec46b41b581462a24566809105162b64124886901c203d45598ab714ae013c70481b5035e171c5678ad10d82010413081730c162b6c0c782bf03a2088a4bdc0ab12f5233e0f98dee8cdf082456a46378d7218ea2d0cad1035e2b52145c57f051605442be85a1026a1f242b98a23153e146c296890f015627b41dc83ef146a10e4507842d15d1188e2bc86b70d921b1a145cacd0b422a7c14585a11c26385c56c857d0a3614b40b087c901e6243c1dc80ab13d916861458e131c2e0a9c2bf85a105a2039416a45a185160a9c7098e170b422acc4a6828b049e081c56845a18afe034c06782d28b3b168432f428b8516355a2bdc4ab12e10a2e145894c85831b24337428b846621a42b5828b148a14e42a6859d121d0a2e145899104fe2b62145c8690a3614ac2b5857b0aea0af415d8a49058208cc14586230da6184c487824102fe061c2408a3c858315d415e82bb10d229242b588cf04620a2c31186d30c2618dc12081b705811ae635d86b89c3716f404246598d92196270cc53f0462090a709c2bd1c26355a70bc5751c26255a70acad115b614bc2918575156609dc127891b1c27253415489909b370b046cd86229c2308c41204e0f96ea0dfc5be4e0d868a00b402d459f8b3e15e22e1c5c30d86169a705cad309a62b926a8cd5114ad2cbe1c0837d165d2a8610b8da695132a245508a8302262a12550c119022a2a7a544caa1159a045c5444df98a7e08c46fc4ab79bea2acc09e8ab69c13031404c8095153d37160e180851b8a17ea6fec6c10bf116562b98b411ad62cfa2c7c051010a16e42ca85f10b6a163c30585751bfa36c2703c17109320682702c6b30be1380e047808b149d297e0d481af14bd38062f48dff8d6616a26fec24905760af41124b2f966235ac5974dfb81de29826fcc2411b120a2a6fbc6d30c4537d609f8145159918362fd860d044137ce2bd85009be32cc424c8b8c8b631b0c2d84daf9b5e088269fc5170af234fc3554def808201d26f6c6c30bf537ae0288ddc9bd315fc2be80d71bcf034409a4de58afe15f401b8039027137461bf83831719166e2f685f50b1e166c2d2864f1ba1378e2dc80848c9702142da85b90b1e16542d2864b1ba3374402d4de18d66192a6efc5f50cfa193a6eec1710339376e2b983669bb315cc21f4b538ae60dfc1c18b551ad62d4a6ebcd6b172137565718d6b15c9374e02b800501891836361860c8b33166404245cb8d66172a2ccc5990b7518462cd86109ba300241914dcf80ce01a45694dcd8d82171a6d6c0851b5a16922ecc6a30bb1173632385e48b3316642e680c49b97010403b4db99b7217b26e4c6c10bd9371e36185d48c8f1b043234dc58d8616da6e1c5e502b937066d685e49b7f173435185f29b7b031402b8dbb8b8e36e636085a49b6f1b0c2e14db58b3617d26d9c0ef14fd065e2fa80850b3616f20c8c1910032065a6d8c171033536be042860b1b5b1b042da4dab8ae60e041be8da9972a35ac5cc4da78af6369610485009b47006c6a5c021031d1b1601e8d4a8c4b1b142bc45a3887e2e722cec28b0c4618942d1859d0c26188412081ad04a936266c486229b430fd42a0827f0ac915862a083f10ac116862d086bc9b3f15142c646158d9218526cec5570a8209f42b143cd8a9e0c741e64d938aae150413e8564889315e42248d930d8d05e60bc80229b37168c31b4d998c6e187e369861e9b2f0fec6bf4d958cb2364e36486809b23055c1614d8f888e36360a88d8b817604d26c4c6d30c25357612186178af2357430b455f8a72157a6c3c22f03320952357c6af0a2d36162ef865b8d76196a336c66d0da617726c1c6571b031b4c3364d7f8a8215826bec3cd0cae198e36986629af71aec30b4d79854216326bbc54308fe161c1db4d758a7a0f541c683a49ae7005c00f83109ae305dc0ba8d669adf0a446b6c20f1acd35ae174836a8003001c000819d1ad308842f686c10c150a562ba829b0529359e2ba82949acb0a7c2c64d638c9a358635185cc9abf15e43438d5d8d761b2a0bcc17702f214da6adc5610aaa0cc22b3c5550acd356600f80c08ad315042b44d578aea25d26aac4550b19354e226858c9aa329d42028a7c86c70b8c1b14d4f86923536170832a9a970d4c0314d4988a210ea6a3c34f065535161a783289a5f15e416086c70d9218e22cfc6cb0b3e185c363859d0d6e34ba6a1c56f06be13846a0c4090af219b469fc6d30d8934f60f28d3b8af2181435486cc9a7315bc1af840e9a6f14c42938d35895e08542544d338a7215342af4d31872a0e5c0114d2f8abe14241204d2d8ae208cc15482889a5715bc21683910811) (q (ReplayFast.packedGroup 6 0xafc70a45d58ae6375a2dbc57f0ae6100c5a38b9d041a352459c82d5160e06bc15f881c8b2b2d4c5ae424d83820844126859506fa37645a2424d9bb6093224ac211167507060e08da7042e070624a8215038212562198df2838313342e38067009a07042db80850b6a1b042d285f916e62cac0d78171092a353c7068b708b6f16dc1088b3c8b6f13342e381d700ce01342978523010a16d4360860b04222c7c0d78225156e2a145c58af0899b051c09e84cd0cf5070652585c703ae019c02680850b6e1b0c2ea85fb16362cac143810f021a003c08881c103a207540e98a8f1bde2c2a58dc5b90d6617c402681af1567124c6ee4a4b8b8e084459e8147067e292a2e3c5c71b4e085c2e3c4331be610cc0eb85730aea08442e38968949b0a1c12789129497019c02680850b721acc2f885b70d8617542da86c10c1616940eb8b1f167a06bc02d8005000e043c0cd82a9044925967188b4c8867081c21948a78ae615d44b4467b828e05245bd45f983ae38c2219c2090865163e21f8b7a886710cc0eb857309fa100c21a8b731ad62dd4102858e886b100c59585730a56148c2ba8319093212cc50d8965040a2cf411381bf114d10ce0eb8573086610fc21a44918ae60d9c5ca44358ae613f454f8b9d07060dfc6e885f8886737640eb85730aea10cc4b482870f2510ce0a38067009a13f404285bb0d4619ec0eb85730aea12447178433040a2d12219c14709fa075c2958523086a10cc1028a4b06663872525c1d70ae6148c4d8834d168635fc1ed8a2489a30454713449183ae15cc2958523096617e426881d70ae615d471784908bf315cc2ba8969050e081459f45b3809a02142da86c10b4a016c00381968b1f385c59e457b8966134624c8a1e83af37640eb44cd8ae6352457c44978ae60daa24ac04d09123882248c5b50d8216945a3820d167238242d94407849e2aca126c37b04222d020ebcddb03ae09345ce8b97080e023c5ad820916f608145a284d3050e081c5ce8b35091e14ac29185750af5101e0eb824d172e101c6d38b7a880f075c1268b9d080e08347168b44880f075c1268b9d06fe019c0a3804d010a16dc36185fb166a101c5a284d3050e05c40e34407849a2cd40eb8b9d06fe019c0a3804d080e08145ad81af010a16e435985f1149a15ac2ba8daf03a2073c0b58175032e066c58d8497092a092c0ee8d3e849b376c12644039b4e2df2157c4750325093620281d7153e05240338b83168209345ba8213041217e4248424d880a2e0c5a081d71732292c2018a9f0292019c026856b0aea0a1c4ba84cd09a2163c1038b55011e02142dd86a30c620acc15782bf16022d9c12680d91591163e0eb840517322e0c5a08287153e0524033804d16620944042808d16022e34127858f15912e36153852f0a4615d448f8b8b84ee03641384251880a2cc42ba828712ea13442668a4b080605242b585bb0d4618c412882b29707075c54f806702920134202820516aa023c1068b311732123c2dec0850b7a19f435284f68bf3023c71d458f81b22d9a245cb990a56148c2ba848a89232cc45aa81af0b1d122e2598df112e5075e2b9836703ae38e4033804d172e082c10a821704222d6c59a8b7b168a023c0b881af028e122c5c8849106c2355a248c04d010a065c2da84890d82353c2d28e0d1715122e1bd8493032d075e03381490416085410b81d71c562d343258b2a83af100c20281491c72019c2b9836704220854105804d0ad6292c5a08b551662023c0b881af09f2192c5c68d4f170600b41a2805b0b4a1b042f685f91bba066c0e084910916092c0eb464b811e0e04249864a9c6f38dc0424e3b84122d5271cce391c76085c5bd4e3b850e08445a24e39880a38e42b98367042e2dd271cc287080a15cc1088367168138de2dc8dff00b536ae5a284051b5538d62dd86a30cf62cfc5788b45086611042218b431c670d341c44e318ae615d4717c28712d116fe2df80849c5b0a1c2ba8e2495932b242028ac69b532e7420285731b5138ae2b98b7316f635ac2028b749c5316542028b449c1706d47058aea9c4f15cc20287b09c4b134c4ba464b83760cfc129c04d0c950936129824d1a7d37466b58b9683af075c69f4b959ba22e541bd8b989c4716d40424b13810a36bc2da86c10c162adc59e81d3162537562b9837d07023752710c1b3032d387e2b9837d07022dd46b58b729baf375c5cb4e1d89560cba128c251049634fa0cbc1970339385e2698a228d5b1b243568516950b15cc2ba8a85055225a270ac5731305384e17083b30621382602681ab0056015a6fac22b05a9374e14382ac9b8315d44ac4dbd9bfe183a58ec08d035e2aca2d9cb470b662c726d5cddb16812cbe026802d068a0162573c573165d2ade15f822495670134559867d0bea066c00780071b792ace02685ad0b9e374a54fc3851b552a162b9893a949302146e0815e8bfb19f42fe45b382ea16ca4bdc17504011e4e1028b1e8ca318d4328478b8cfa176a0f7c04103de1dde0ba818e8cdf16dc04245c796760a1c5a645b38aea07ac0e745a1809a021c03980591bfe16ca28dc28703810a2e1c8842d0815098e2168a2c8447087416241b5836a2a7c111826314ad088e434822303762b52131c0e915b1088e0da8a9f051614bc291822301d2034410482728447295c11181b5153e) (ReplayFast.packedGroup 6 0x2b542bf82d5159a2b6c56881b5010a0d842fd408580d602440a08051010a16d4360860b03622ada0adc15b0916056c0e08b751be62cac6ec81ee84a300ec03141ef95f204f40338b7b06fa08440128a6b169a024402880850b721acc2f88b3d036237745898493007610045b9415b8ae6056c6a4815b03de009424841ef83de056c0e0802504a2125453e42518a5e148c20284970b1e10ca0f7c15b038200942bf82d103de03bc53a41ef838215fc168815b099a00941288dfb0806133c15e8051056203bc0128d510ae6214c0f78a5e85630dfc267814700ce03bc70180850b761a8c31882b10492036421a44cf804a03bc5324403804a36ca0adc57f03820b54266857308062cc45aa8b0100a20afc048815b087e2e5a0adcb01028e019c2b98575153e02144c189590b6a040c36085e502b5100e0e0857b1bb215fc0e082d5099a100c267856b0b2a134459a456b8afe0b5429785230ad62c122cac0370afe0b542ca857f05aa134415f84010a56148c2598b91093226322cacb9d080a17ea267c0250ae6296c6a882bf1305100e2bf82d50afa04dc20184cf0afe15f409b8403160a1014713849701d22a22267c2bf09a2133c54e4403804a296c2018a7c8af715fc16a80250ae62994268843f16b5134629785230ad5133e08a87948923124453a44cd84220942200c34f00c509460e0802504a229d4200849181de2d9a200cb41050e2d542bf82d516020afc6e04251838210042488251099a15cc6a48405092b03bc5b642518ae635240e0802504a2354406c8496892315cc6a48b45080a125c01280ef14c510060e0857f0ae615d416a8401163e2c845778287057e255c1af8954880315cc21f80510afe070416a814700ce15d424884d1050e15ec2678405160a0afc048895706c202142dd86a30c62374c2008494899f15fc16a852f0a46133a2bdc52f0a462d6c2b5c405099f125c267843289a315fc16a8b3b15e236ac2fd44cf81ba09da248c0250ae615d45318a6514b635441438490899b03bc24bc57f0a5e148c13882d10865122e0128a6b01de2d8221ac0250ae6298452a8d51049e24ea201c4d1149d070610281c084970e446a141c18382082c2668e0a838300942b981c109fa382c21a824b091629ac5ba840309a62d84077843f004a29ac18c85731c560d3c0318039006e379454487ac891714bc29182770aea0a1c2458b31158e093c48f448b850e14bc29182770ae615d4245849712ce133c269824f1671125e2458573087e12562028ac9049e2cd2245c2870ae615d4489891b080a134c2d1424b886a13f4705824b16ea100c26985b7080a37645bd424b8a4613f429584b3086a382c29781c104ee15d4143824b16622b1c5cc8df1049e2462125c43509fa092c705443589fa382c2978523038209dc2b98b3d163e2afc1278435063210fc2b98e29127510d62958523167e12cc2bd894a84a314bc2918277004a15cc2ba8a6114aa29ac6a88a4c8383070427e8e0b092a035c0e084fd1c1610d46ec8319092a15cc1288b7515f238ac20184d3069e37a40eb87ad022a2a5a128cdd90632382c6e7848b1c5a2cc458085d500a22a7c7188251069e02140eb80891531122e6ec83191b5238c221ac49501ae148c29584b3092a15fc2be857509162dd45958b73080610d424c84d312e2040c6f387c089170a1c245824b8ae610fc14385751c4a092c5ce4495804a15cc2ba8a6b14ea29fc14384d312ce37646a8440181ba2db2125c287080a229a0e0c02514c6035c5a084fd168e0dfc58f8051004a298c5698dcf0afe15f457881c1010a022454880371bce01da0ebc03700c507062b9843f168e0dfc58f8b45080a125471a4025804a084c0e085f9004a075c6d341c1804a083c10b85c6804b070456d8ddb0049075e2b98d6b03820134108849705c62b7c56a8ae315a22b4c0168339011e06bc02d85a50d8217b45594025849615ac200824b0bf2070457585c715aa2b945718ad100d60dfc0128dd903ad0096047804d010a16d436085a50c1606bc0478575004a00740e781d1044100960e0804d1c12015c5678025005a05d401182e115bd100612584010ad708342e344d5857e056a267c595159510062fc824b0632148c29584b303822bac568849903822b540d78864849708542fc81c10ae62b94568843f038208445698171036a133c26a806b15aa06bc0478a47009a15cc2b5857503ae2ba46ea8197010a16e435985f11b5e36c40df8551049625a42008d3e8bf3376c27e82050b8f0704705459589a62afa2bdcb4709322c7a126c6470b49075e0a78ae883832a840e0808f03ae15ec4b282070af6075c12685730b2a100c5958ddb16ea134c0d9884e8b6f2cac20185730a56148c2598b730932286a2cac5f90af5163e06c82768af7075c0e0808f0ae6163c59d820d0af62c822c7c2070f26075c2b9857b8366214a24ac5730a56148c18c857a849b070404781d70ae615d427e8495169a0a1c10a8b21036620420e0c1c11b4e085c0e0c1d70ae615d41268e2f0381124615f8954838307042c785731c1e35ac248458f842a07042b985951c3e163a2cacdd90b2a15d42b981d7049a0a1c2e38b35035e20422cac1c10b8e2b9c0d7824d050e15d40eb8573102110ce5428e14849b070421981d7049a2a7c2ca85b707060dfc6ec85d48bf7))) (q (ReplayFast.packedGroup 6 0x18625bac22f04852dce05d81388b7b0dfc2de4b718b76386a5b6cc45022a2fc25b3c6170af52d861af840896bb0e3c1d34b47883e2d1a5adc1bf06be33ac636824f1975136e22f81bf06be136a5aac3a716a7090c5a6c61d0cc12d1e1c98418968b058409b46298bea18a259dc5f509b12ce659d8b391896045c60f4b3b9676321a5a1c2311ab90b4e0b082d29683058c09b4b3f94e6164a59ecab307492cee61e8119181d2ce6089811517f52cd608b8c24907320e417c882283c314fc30a859703c2091a598c0691c352cae03c82a300ed07b60f68078855f07441574b2188be11ea58fc5390c47188c6994b1d98fa123c6334b1b8c66168a34cc0350d312c4e26984f48b870d0c1d180590b8602c2585c4ed00f12c1e2ac853682df05bc0e981c2960b0e0c246832283eb07d403c463b9af618ea580c2b5046e0a3a57cc20905b12bc61c683d3074d2bbe211858c95d3108c1db4ae78aae158a56fc393076d2b6e1f68a9e95b313ac2c64ad58a820c5e15184ed0b190c3e187801b062d2b3e0248316959b0b8c1884acb9afe14942404ac98cc22b1e1178abf8c3a0902559c5fb0b452a7e20f839307712a7626f8a4c95330f842af4a978b2a17d426d42e58a62120423f804905ca0c42300c5eb0c012a463138d7b1c312a3e1eb8a75074d2a260b282d2950b108420a4a7f8d02111253ec3071aed29e6116824294eb17ec35e855e94e7196c1d34a6f8d6e157a535c46f08da008a534c3930825299614d858c8c6f18dc1614a6387a2298605d83b894bf02ac08f4a5b87ae292a52bc0ed0269140e2bc85030abd295631282311bee0a32527c23105192936035806912e1292e311855e948f019c03281570239286e33886b90abd25c622f84da92cf0e3c207496580a2193c6f08db51bc6002c0ce495780d60dfc3204955802e063a48dc04300ed246648d81451231246e48d8c5d029a324a48dc14b028e053c62f49198292051c63c49138646093402d48a7805a023c0dd834500b5207601683390646093402c48118296093c06244a1808601e221bc3ff086d126e24d84a10a6d1f06213858c85db0bb417585368f5b36e40ce4793825601da3c5c2e706211b4e216815c8da3122c0f242cb85961632367c03f00f11b366e68dc28d9713fc2c646c988a205a2361c28703de37f4361800f038d1b1e01f80768d83010436046c3850e051c08446c183e601e235dc2db06411ace04d80cc8d63123c27946af84620a22355c5950be20dda354c0471c251a9e06381f99ac20052096c12d0b1907de0fc81f70b1904be09780768d4b15042c646658cca02ba351cd6903391a7e3208dc28d330e8c05846959ae2063a0ffc489066107ee2c88612825307fc2c481fa80eb01040fb812900e91a4e6af847a8c0b181428b431385c20c4a348c5790c6a0b0a344c12902561632173c2e705ca14da343c2550c3e184a306c1d302de18340e146858b4618cc2224683807e048c03b467d9bbe0c8a0cbc051032d19ee0238d588b37014c2cd451b80d2146a33ac0531c0d168603285a08cd715046ad46698aea35ba333c13f163919962b88df8804b00946a8465f808a063a02dc04d00b5015e026805680bb013402e4059809a016202fc04d00bd136e2b684da89b315b426c44d78ada135a206c56f081910262b7840888f714ec23d410980ce04220cdc0510335070e03481c28217019c085410f80ce043a192c05306490c8e029832280e70194039432180a60c82193c053064d0436033810c834301440d0419d80a206720cfc051033d032602780c8818f013c06340c5809e0312122c53f0489090e29f8242848f14fc12343ab8a7a0eaa1d4c53d07510e9e29e83a6848314fc12041c780d2071a144c5710511103e2b7840e881715bc205428d8ae20a321d2c53d0749071603481c48cab1aec35746538d761992322c6bb0d0d165e36485968b1f1acc2c745c58d661712320c6c11c4518fe360869e8c6b190431f462d8c8218b230ec6410c39182632086088bc719042f146338d0a1a0a318c6850ce9181634286668bf71a1432f45f98d0a19522f0c6850bc117d635486988be31aa432945ed8d521a222c8c6d30b2117ae36986948bab18d435345d38c6a1a4a2e3c6350cd516ee33e86a48b7319f434845b78d4619a22dac6a30bd515fe361857e8b531b0c32245798da215e22d1c6cf0af1165e36385788b2b1b342bc45938d9615e228bc6b10a2d16463558516802b165c00a458f8b2600522bfc59100290ab614381470559125609e84948af714fc708428b8ade0a2a2b3c5410acd12062a18480852315d414843b98a8a0ee220ac5730829105e2b98416883315cc20c44138ae6104a23fc54308fd121e2a184868907150c24144858a8612121dfc545077d0eee2a283ba876f15141db43bd8a8a0ef22b1c5410ac515962a08564852f15d414b42938aea0a4a147c575051d106e2b9841a8ad715546bf452f85d20ca2268c02514f1133e0128a72899b00945374497804a298224ac067012e044c084449183ce122e30c84358d521812099c5a90d66183c55b41318266162c09844338cfa18ca201c78b0be90d862c582d08563082404241ef8d82174a0e0c02514d1056e0108314810b02140ad82151be506d606580a082b7081c042c08502b62b6401280ef14ad02160ad8ae50382) (q (ReplayFast.packedGroup 6 0x13941d5865d0bf617b42d1850b1c7e11ea3d9ca3d037a1efc2b6853f015613843de45059c5214fc0de8e5b06b2141471387b3148a39841eb83e3070e26a23d9ce270f9202ac3d98a44940f2acc1d547b38a0e157c35b86151c3e397a282ce291cb60d64282841d1c6914163d9853f037a141473087bb940e28aa3d9ca3b140a2a3c3dd4505837a14140558e4f0ada14fc73345058f6613842824e678a0e13845254e6585fa36a2714c359037a399471447f5920a130c3fa4e658a7a243c70e89089cc70ba41b24e6187c20f5c4fe8e1d13f1393e7278a449cbf196429f83a7074a02ac72e82fd0f7539762b684e10b2d396e2108e349cb308bc1c88d3e9caf0f5c3d24ba9850203da50ac22f175127ce50a83db13e529962ba8a649cab14e429d89068c6f0aa431b4a7f8a96305a160c2c114fd394e1c686549ca30f6c4e4497189be25c2503c3d3140d393e29f8e1d147d393626188689c9715c45a1c53f168539262fd868a9c8f0bc4171847e9c4308bc0fd8b749533157c35b86150cb23882539cb4d074d1ef654b85930a2229ca282c56d0a7e38742cb8a970f7a1adc2828a989c8311ac7204e4582ae0482715ce2b074d390e55983a89c8315542544e3f90d2061c51e4e3d88c22a5a4cac3db07ca26526c1c38f12ce360c1d24a8f871a2a3a33fcd810cfd38ee00d81949b1314642c646b38d6603fa527ca4f1b1215ea71cc0ab15e12a3e0558a8e9c6b105428f857314c92a3e2a58a8e9c63198430e8b748c6f18dc6994485831a1212717c5390a7a23a254bc56d152d38b605583ab1c572d341234e2991ca239c713c53b1c39389610885009c470d3425649ab87be0f841e989aa9c3b15b426f8e1c9c430e9c70fc515048529562b88a549c3b117c54b4e0b87c20f4c47a48d19a662342645c56d121d305e1ed8a4a9643055c58d4aeb811a0572572c4df182d0f3e2a583ce95c70cfc6454ab781222ada2d0c0270b412b4e20f8e0a95a3137c59044b380ce15cc0358ae51ad62b8c0348ad3041a2b441088aeb0a56148c259412f807e04ba70cc36706ca0e4c17183bc9c2f0d9c177c36505de105237cc01b06c91a5e24c859a89bb1a5c37c84dd0ada14fc03580650e0d1d0620a85351acd1be626e806b00ca01a437c84eb0e8206240f386070bf20dd2526c06700d2293a259c49909661d1a50dc0bb07791be627686f88e1b15bc39c47098312079a383c5950be20dd2382c23704e11c0e2a58a1b1a551a5e2c384dd00d60194275870d0e16293434d85f90c620ddc17c87011c2e1c2434b87071a561c1234bc58709ba1c34275870b149a1a6c2fc806b00ca0ddc17c870105fa1c0c17a86970d720e4c1db83d107e21c3c6e787049c2b0fac70a4e1780ce01ac17a82fd0e060fac1db838b0726103c3834e1587262ba2709c01d002e0652708c173034d244e047859a864b0b6c19246b38d6604022cdc9130b35383e0b881a0991b01140604c1785fa2c821e7c3d7071a0f3a59acc17166a32323b6c42307711dae3b682fd0ed538360ba81929c170e4c20a4e0988e6008a703c2991acd1da67038e090ed2061c3b64e09830606143ba4e078ea21d840c48752862f109418b426f895a12a413780cc9c0708bc69f4dfb893206726fcc5a500ad37ce1c783a49be31964340844a835305b40d44b1b9636112a6f7c44f086d37a6229858c9bcf063c2424de58a8a15041fe4c178232044c60b4ddf8a4e35fa6eec4d10b1937660a683cb018d375e6eb83629a3f0bec1ea8d1e96ff0d145bf4dd7953e0c426eac5c50bad199e12786669ba713ac63e4dd18c3a091a6e7c54b0abd370e0ab844a97c30cec1a08be09b831634166845899170d141a38d1e98470cfc5c7834316fd304e0b88196835306a40cb4bb3889e10f2258c46b090112b6258852509592eae5d58c8b022e308a5d5c1190226304a56cc54315b12ea635b861504812e8e0c3857a97432e845d58b9f022a2ea25d0cba11746045c5d94ba18232044c5d04d959b2a0eaa489c013000e244a6d9c4eb08fd36c62d485a69b5f155c13d85629b5713bc2c64da9871a0e9240ec2db103934a65bd824099cb36f41104c6b99ca0f146354ce79a52337c2468ce69a53124c2478d289aef16342138310977f06c45df4bbb977206c45dd4c99836606ec64c4d71884216325d7cbaf0366314a6b7cb4d1c3135a627784869ab711ac25746058a9e18141e6459b8b3606726acc2371aaf0a6c1484d5185b60cd41904d4982da0672675c427076d2dc600d80211a620eea064c1450132032210fc06b09a605c410f819d0bff2dc42fb421f843e070c2ff8b718baa13ca10fc21f16e213ca65dc2f106c919ce2fa8672992717ac3094b0185322c02336c66d02392d562ba82990b191b3e19883568a0f141c2848b54874314441d0847a826f16242c381370d9e04d263ec46b08fd2b36240847f00922b32636c4e900e216542f8837898bf0c0c185802298970fbc54f4c49808601f25b3c53f16cd30f65e38cc70672332261dccb91996134c6684c2f8b2635ec1204c2587ea15923d6c7ad00b5307e2a884611a7d303e0ed8c2e89b7138426d4b9d8842105a5ccc5550ac52e5e58d8446972b0fe42b24b918a2e2e362fd83a4968b0a845a24b8b86be34aa5a2c42716892e0e6248c3b022a2fe25bec2430c3a1afc2af4b7b8bda) (ReplayFast.packedGroup 6 0x24241c8842d0a7e350a4c1c6951dca264476e829d1716260a776c1891ddd2e2e29d899b0c4a360477688c11716228a776c53b133616542f686251b0215e430e86091dda243c0c48dd1129a08dc6b38869037a3bbe10e81e49ddb0d7c70b8d2b139e23dc0c48dd115a224e417c85570ac226b24c1c53b1305264634a8edd1dca264275dc4271d760eb477449918a76266c51188ad11fa06242bc85950c3a17b46e88ae515a224ec4ea82f90aae15844d8490586be24124c1c98113063b344c84eeb85ea11ea774c0bb07ea0ee2773c45f09b13b9614e8ee30a6a19a2771c43d150922a62b7856d11512cee2ca845f16753b8633984d6985f06246174e519ba2060c42d465d86be0bf46f9865d0bea39446b34edf8312357a766c3911d993b7627088b69db70bb41984d5f8ada14f46af8ae49ceb11fc024818e859315b473a413788420b2409b8b549daf36dc3244ebf9b02102a34ac29d0d293ade1fd8ea2938f0a2c4e389ce9a97120423f8c178092352c1884a57874e3adc5cb49a981e6295a34ac9a909d63afc24080490d29239e47388c511c215b460b4ec38ada29126bac2f71ae93ae617a8db2960f08bc6ae44699d662502233c4eb0961005629f856f0b2635ec6e88033045e168c3188e0308d215bc6a186551a72052423380970029232631188c886e713ac243410986be0dca00ac1090bb200524edc4e909c2225243bc4e109d221da4e3c38f1a7126d600c8021062126ae2a1846b160d266e2b68eb88a13140c30e82410a1e1424525499789c23b0a458c4e109d222c2411c997097612f441149979336131c41d4995830630ba44cc8991356265476b41cd9d9e0a3a0bec1cd02f922664cb88991369265e4e389db07ba265a76cc329095926d64da83d513fd3b5e4e683d9133d3b562a68549129504e621380bb094204e2753c8fb07b623b247cc42707a23a9a33fc56f0ada23e2206c4450cfe1032769c8fd085a23da768c2911d9f08f411f80229abb14fc6ae4a218ade15b45104ecd885a350a765c35f0581140e35f85029d93138427488c09d77109c75d4d8d8ade109c2168d8d172d0b0621682c11a553b1e27084e9117d3b1621380bb07e60efa761c4e911510eb629383ad1afd3a0615a8e809d83060c1204ebf935211fa75ec329095d3a661538e98982f153460b4e998aae08dc14e8e989d770fd47534eb98ade288a75bc0a302a204d275ac1831ba13ace2a687b29cdf15bc7374eb18c720b12090c1571d3a0482757c46b09053a66147820d1d31141658082b50a093ab60ed82469d5715344a64ea98a961eca753c0bb077d3a961fa8ea384fe15a2750c0a307ea2a7a74fc4ed14c93a7629f85df0bc635ec2bc850f04853a6e2738e969d0f06247434e9984fa1c1274bc1891d053a560c481870fbd3a4e106828e9d2314e452542ef85de0d9a569c5490a962832177cad305dd3a1e2c98d7b0c8a0914743847a9d1f130c3b34e8d87ba27e2745c18310a929ce5398ad09d13062445a4e8785ea028c1de4e8587e60ee26f3c4eb1bcd3a0e29f8ac69d0309e43824e7f846e0a5a5c6c39113991a2e5c6868a93eb0e344fa4e7d8b76193a73dc45f0ada14f470188808b3f14f4511890f1182291451a856f09ce06241f0859e9cf3139473bc2fd10dd39d627185a29ce706f46b34e718a921eca737c38f10dd29be11786ad14dd39b62168a089cd701c409042ef85de0d9a734c5190a3a12a272dc53f185d39460de897096f70fec2b44b5396a60eaa177cb7b05dd09ee11b8b01056a155c13d820d04e138c60c387e09c2f15b44824b7b8b0e385a59ece5113ad29ce5bd8246942b130c42049a98a6619a24d1ce3115e123961c68a7316e922661eb83e3134521be29e8b3c8ed70a743524741942a34ca282c20d0e090bbe71a874105de1e8417789ed0a0a396c177850506b221bc29f876a90df13842b6886f11ca01c429d87068ed715b427085a30bf22264038837485df38d43a082ef0f92141472d85051c6a1d04177876b0ada0d6448287be8ed7138429e83590ed626a2733cd2915c93746117824094f30e8c568490585fa138429e85a30b2638742fc864506ee0764572474188420a743a042ef8a0a396c28282ef120a22dc0558359118201c451e853d03120bf43de8377048a17c42878594940737442bc490586b2322c72d890485df280c71a84e1015615b429e85790c3a0bbc2c58a791acd39861eb83e113f1397e0c48246940714145018e5b86ca379e010801b1bcd26a62b689a89c9f081c2804ac7958e15e271fc299046e0ad414848b789ca13a445b4e3d82ce116271ac2051c49387e0388d3b03cd241629e8877120a13a417e86ab80e21aaa6f3c2f105c6379a54cc3e10a0f02ac28345058536396c2828e1e951f055c348468d8d161a3430e85fb151e0912283c507153138a61eb88ee9c3f089c1b28201003601da559c1fd1b960802547c5150751280e1ac856d0a7a242417e8a028a0b141471281eb19761202502c2e306c9280e27289a98b4617e41b947bd8c3618742fd85790a1a0ea2282c1bd06b214144f28e2713d91ece29f8a4a8a0b38a429f81bd1cb60a6c2ba83590a0a1a9420e87b307a215ac3de8e27141e0f4c51a47bd8f7a26a450283d3145126a62708e3c8f7b289c1e98a028f6706f43d98e270f92389c29f80ab05fa)))) (q (q (ReplayFast.packedGroup 6 0x221c1648881114a24f41c8889c8b7b16f4234c015021224044598731056b188c23482b50212055411b888709be19744498881114a15341c78e7a8cbb137c2b6873b1d2e24aa311c2b502121972234c2b50212055411b862309be15b42344623856a16f626f856d0212055411b873c8213055429a85bd084e298c0aa81090b7a399431187d5046e08b434a88b70a76140c30e8241031222a444247d5884e08dc1168535083222d40518eab16f9188e73285bd084e04240aa8535002a284c45f8ec3121916f60aa8237021216f444388c11336139c74b894c8b7b042415a86950fe9167e1c887d48593117c26f856d0c4504262de8427110e0b2422f84df0ada055411b822d0a6a04242cf862310fe0f6c1f2888a8c4714ec74341098b7a221c1648155046e0a74084887310e20f6c4cb41098b7a221c1648155046e00544c781090c4516f62de88870592137c0aa8237045a167c464889110fd232626f856d115714ec61745bd8592137c2b68155046e14ec00a89330b7a239a443ca2902a91cc60aa85350e610b2600a82c908be137c2b68155046e14ec46488871142154c5148e591155232616481550a6a0ad4398c22d03121cc245ac4271c311cc621382410c3217b456882f514350b260aa8535002a1cc477188fa82ab055451a82c90bd6055414e89c68f6711c470442c982aa0b2451a473b89be15b429d81890b2635ec322873a8593055416482b509be15b429d89dd116a164c6bd86451309197626187ee8593240c0aac1550cba23241ed8a0e82ab197446483e507b60b243d9856f02aa109c468888b853a222c09c8ec491a3137c1e8853b0312164c6bd8645048e2b4405188d0919323cc16487b30cba1a5446448859d66221247cc4e7121923262b788c9113e22dc75448c98a76139c46448f385921ecc32e84df0ade23e426f88f291f33aa4451487f8ade3aa4759887e91e714ec46442c98cba27141ed887111e627143d989f30213137c29d88f905ea0b242fc810893e719744e280151265271648787b302aa0a7426f853b1b1a23da4cbc42710e221b42168d330d7a18cc6c746238a76188c76688c68c47137c2b7853b0c4524ce1ed8e0b11c1226e1ed83e1138922461ed83e111211ece0aa85eb132e1ecc32e899b13ee0f6c75447b382aa17ac47e467f9a522b422cfc59f0cfe22a444d83db0f6519fe33f83db13e624cc2b68e96931f3a9c33f490d8a7606242c988cb8c8a35ec12382410146144c77583bc8cbb005432e89110ade0ad450988ca91a30bd41df48cb884e14ec14e8d67118606f42bc86090e1201b45b94731802a14ec4868ecd11e9197615a8015144a17ae1c98ee28b3f152c2a6893282ab1a542f582b50b3e0f840aa85391c7e1974460894d1196243a32ec56d1c7e1a542f582b509861fe44058e970fc117ae26f88b68b3f285415a4155856a14e400a829d02aa266c50a83e10b3e137c2bc85950c3a17b432e88ad130a23f22dec53909be16542f685790c3a165c35b88d11d6626144444517842e084c2564155856a14e434a815507c2145c46088b71192243a28bc2b502aa0f8414e8d67037a108429c856d09be164c70e865b06b210645ce838b0856295a0aac29d1ace06f414882a712fa1ccc39889ed0a2e15b429c8e270c4a1a4425a85eb02b205542de8ee6856b005434a82b5147d24161068e80856b00544618905002a284c29d8ec3122206242bc86090c3a05846e8894f16020ad413c81bd05ae086c0f24905802a230c00a8a45002a28044c789051449263e00a8a29131e230a514c5351dc5263e00a8ec30a76284c2bc8609053a359c0de8a29121a263c7768866945300545098a011dbe2442509c4e709be22fa500c01513dd261629d84e70312397c53c85088cff139c29d867f11930624284467f8cfe23224c1c4c3100124f62a68a6e9197062411782410c3a140a39ec53b0c46232a39dcad10746091a28bc4e709be2252141c56d158d09ee5a683a883f7154c1178516826f392457240158d2a04dc0fd8a29115e15b4271801504f624f447f853f045e164c6bd8ec110a9005609b869503f628a445784e30ada261400a88ff0a7e215410e8e991a5d00560fd81370d2a22bc51484e30e7a1cec0888283127a260c50988ff13f215b41178d5d0722154c00a498383f604dc34a893d1402275c2138982940307ec09b8695115e28a4271856d0a7a164c6bd88ff1d1637420fdc13703f628d2482c56d12091c1611b8e930e0907ee7728137053a07ec11b89c78a76285c1af89c683f704dc7728a1703f622d24e3ce731c3907ee22f856d0a7625045008903031208bc1c8855303f637424c1c3931dd119560c48b8a826f260c13d86950caa04dc4cd8a09143228f445d8909128e0e4421684e30a7e08bc60f8a390aaa39dc6d089e48cab39944c18695026e19542138e308cab266c29d827b1dba3bbc29d85930c4a360422f8e530caa271c1c78d43085a101470b88a29ddf288c50789ed085a39de2cb868107a6111232ac9cf12620e4411785530ca9394e4fb893b13aa08bc2a98e52826f260c2a0829d1dc6149c29a8291026e158a732c53b11ee243c73288fd1da6092a732c8f7121e137c6458ee307160e4c47583d31ced38c66d085271dd12e2e718887a93230f4c73242d384fe0b4a4c1cee50d2a260c50c8a3d1412) (q (ReplayFast.packedGroup 6 0xf8c1f08825070e210a4d2c5411422150c1f183e1098627e41c389a4939315042a289c913991d7e055875e9393150c2a289c9098620ca146c231037e0a32717c2151c9d38762b6845f14351f062a282a30f810a560e582949c3313bc2404b7d83322df270bc04d009e014c5d84e098a8a15cc20f858c9c070fbc1df4d9b8b0e162c1004d29884e34a26bec03700f134b602383b699c736a41c68d7c990b0e445b04c0d99c632146064d25884e0ef2671c1191819302e08c81131815336e67f849319891a5e1c1869695a315440cc8ad0991334b41548d9a98a331440db81ad1979314665381b1193d311e29e85969843308466d848d19c53086249848f1a493046608811702263082608cc110232322260ecc1d17fd19f633e8bf29887006c0314c419806310c08a8c50987330fc08a8c4c983b313c08a8c408cfb30e408a8c4682db2ff45f98bff070605b416d83350cf9303660e81131819321608b8c849beb21743fb81890fbd241e0c18185120d21b643688cd0306220a436c187030a21b26eec1bb00bd009e01380729b9f02640634da78132042a62ec14118b9368619d833f1769363e0d984930b3536361e283e69b17009c02c4d778c222ada6a4c4ef08fd2e7617483308ba7123c6a485f70ba61322006c00d0026065a12cce7d09e507e612c8b9d009e07e2699c08f19ca016a223c42d088d16762ce8dce997714c465d8418973b095412c814b018d19e62b98b9c886310c40858dc70cf134a669883b699f70a7c6fa49f5809227d259dc53b167519ce339885099d3139451d4ce1809a38da652c029012e044c046810b0a92016263ec14d078627c2617c3811aa1307e1bd82df0641305e1a48260981f025c09e810a97cf110c0a18aea8b8700a42e14be386aa2f3e2278388973b108435249a988420a744d44b95853a0a42530c42714c10a2e081828a971b02ac5ba4b8b884e02ec7424b7d846609525b9c3f319992d161838db296830f2c6674adf8ae208c42c84ad184660aa412a4ac789da08ac2804abf89d62a861838c7c94ff109c774418b89de062a537c41f15bd296e29f8e549497155c13e8b94943714fc7014599809e166233ec4990cfa37ea31cc13f13e105e601d81788aef29e400a41e18c72077e2bb81df03c23ac231cc5970b2618e46bd8ead0589281e29e8a06934f011c188499787de1db249ec3ef1c792306571893d17c522de2938529014122a6236830508fd211e45484868a93371c2d344a3894614da0f9c559095d02e62a4842701720a8c0f98b72831711bc0c58480904722dc4c9454981720a8c0f98997168207cc05c82a3132e1524275854307fa22641288ddc8da311bc52b454989d6152232ec0b3036915261138202896302ec0b18130817302e46e986d1060a13ac258804908d615244cb818f02e60f4432e8ebc8da3286c05cc8230a8613ac1c48a790172230c27486d090470e240b1882303e602ec0984823904615220f2c1bf03c9208e41183d707c6211c25e89a6910b018c07c454989d615242588dd30712305c53780b90a9211ac6e984eb0962305c1828049031e05cc2a183891d7a151c53c899b1d923a4436845498172150c275838914f23b244ba85490da3264c461886b122225dc460821d03061b4446445498a92221429c8e7114b5152629c88bd0a92292a53cc575053a1cc2537c0bb1895298e18e8a1092eb15c42b6897494b721940c1850892d315bc2b8896894af13ac2404a5599d2303c6524a35887a105a517c4c709762192514cde706c9286e2758dd3182e12c250ac04908fd27ce2638852932f10941c440b983e62d1405c417582ea073a0bbc53302ee39d205cc16103e602e415084eb0456265c10040b993e613ac50a80b9031e0084237831108fd28560f9813092ab00744aa4a0199c22f9c0d78cfa93eb0b8c01149f382c207cc2758481090e11b41888047026127c604a80c6938f08ac10149c582ca109c1508d8a937b0d9c0424997841e0b524c7caa10109261626981c2929b14fc717492b84e2038413b48c19182230a45bc9770552253a0f9c1f3008201e42758543054624ac1c484250e6215cc1b488b71b4e021249ec33717c907ce0f98372926704244fa89d2925713ac23681f308fd245646f874112512436014805891e713a40f448f1937a12f441848e79016205c154882091a3060c52748c9830615ea460ca45037e25da45fc5391daa292a445c239111522de45b858c83e7128450281f2911708ec01141f3911607cc15184eb0a8622fc1c448479096209425d8846917f1cc428088b7842e021245ac4bd10d122a6188846d0901229627089749117010c15184eb0a861204295846d1aed221e2138d31004602dc1dc488591be131c3fc488192be15ec475487f8a7e2952439c4250d491cf639e8cbd03662f3a438c42108251fd6118822f12291f5642b8199145d1cf60d881bb178d1cee29c8a5a8e6310942c64673913627c41eb89d08cbb149c53046238ada27b22decabf0cc111a675f8624859317ec6d44109871e2e3200ac1090d2a005451642b58ce634e200ac695021228f40848695059200542b681090d2a0ad450442c989c622ea15ac53914fd05561ed88f0802b1a540848015147d04260848a3502aa14d415a842714c616f423482b5084e117c2b6810902aa08dc11685350a76) (ReplayFast.packedGroup 6 0x81c1068bf717ea084c6a381bb17f6052c04f8b310552184411241ff83fe2e7c157c01f1a8907fe0ff81bb0366066c5fb41ff83fe020400f82ae83ff04cc0ff8bf7037616b430885a51b92020409982b317e6084c1068bfb17ea0894154809e8567094c244813300262fac1278deb0da62fea0ffc01317d608245fd8207049e2fca099c01f06520ccc0ff8d610b560d3c5cf813317ee351c6ee42ad86922cbc5fe41ff80262fac0ff821f828a2fb20ffc01317d6024c062413380262fac049820b040e08241028c0717e62fec5fa848f1c1e36d42e78810813f027c5fb81330337081c5f9409f813e2fb2099c01317d6052c00f824f026618bc15941339c0a07fc707409f80262fac0a58093013e043c1ff84a30126004c5f5814b013e043c1ff813317e6013c00f83310912087c27c8c068267004c5f5814b009e04cc59885bb003e066c6038253091235ac60084d309e5071e12481a68267007c099819b894a0cc2099cc0706fe128a04fc5d71bfe007c6a28329173e0ccc6ee40518bb610cc2fe85d71c0a05c4127851b033608741564013803e01447438013180e082c5fb821517e6027c10b8bfb1a8e2fe406e8b9f18a6036402f813317dd027e0d78df880a3004c603821517e608445fa817104162fdc6a3821717f62fb404f809d15062a04244849b17fe06c474984030339004e0098bf7040a081c5fa8bf3038e17bc02884891d2e37aa028c1c700262fdc1038bf300a22fb47428067094e19bc6068bf9173e023473b4253803e0cc20e3cbed00262fdc1048bfb040a2fd4143820717e605c47428093003e37b46e381c7021e134c1b54013813e027400f8a831502004c5f9825317fe127c198425380262fcc6a38c0d173e0e0c0dd8bf917da3a14033801d04ca069c2448c5304a5004e0d880128353351c24c81a9192e2fc2157c05f06660ca2009cd47003e005c00e801307060dfc2538bff180212241948c1705d20ccc5fe8b9f114e174c2d686110b72088415784c8802701446a38e8517da019c70d86111b6a37ec5fd8013173e399455b8bee80273a140288bed00ce378c00f85b317fe320400945b386620ca424483330b6537ee1078bf502e237ec3588bfe9d0b2fb403f8083029204f40a38c0517de2fec10b8e650412084c6038b9f17ee2fcc0d786b117fe1a5c1998e8507113a5e0d98df89d27051c049801f050e304c745c10f06f60dae1ff836b18013a1e1988bfe894f0e0c1bf8e86894735ac600449f893e129c29b449d893a128a064c3cb0932032273bc0d917dd17de0468058801317dc6e486510b4a0c8c004805c9bf330345cf40038366000a6dfc5a500bd351e048808f17de39945cf4197869a14ba003c1970c82001c6fc46b1841e084c5fa8bf302e236fc0ce85f70baa1ac42698e6318010e76135853705ce027c698839c98870d3c6218d468ba72fc472985d286570ccc1a2832b05c22ff26dfc48f1ced0686103820917e62fec0b8824f019306846df80c8843f0dfc10f426d827e05045f5826d17f53a260e982209d0f30045ce8bfe9d0b0cf42278c029d0305043204e7b80d2378a73ace7b1cea39f606c8bf89cf703845fc4e77842e301a73ac2490102300c5418a81181a2e7c080826504ce097c5f98e7517fe3b6c176848906520d245fe8b2f036616946e4819e9ceb020419e8383180e08441058bf517ee05c40d7819b1b7336e402f42e985d23512739cbf517e22fdc09481d3036e1f62738c52f17fd304e0348c12992f325c19982509ccb03bc5fc4c97870612640d88c97002712641c18de11c0a0c8c0098dfa9c6303d45fc47ad88a210f2369c20f17e9000e24780030da5002e0a38bec8007000c00587ac9933017c5cf4407880e2faa64bc6a109ed32065fc8c5381ba03845cf833d1805303606e8bf8970730345c14973931a25cc154894a978b251c4c582a912dd2c561c88c8095732c6455c8bc5162930ae16d8b048803351400d8400978b0f144d24b93807e030218ac04906292cde02380c08da706cc2d945d9828a35842ec85b5018e1b4c0854a2b934a275e2a085451456275c1e983db11d1275e5158541178a275a515c5430a822cdc4eb83d71456061c42b4b378a8615042a283d307b638c2596cb2d091e124c5c94b2d966e12345964c1d81da299a5e2c3d712012f060088320974f2e9c0d981ad17812e9e64f81b9178d2e965e28ba703622e925e2c1b3037630aa5ddcc9917752ef613b8bb982ee06425dbc0f517792ebe5d78c9703662eda5d7c1b9035a2ee25d6cbaf18a606c45d64bbd978a30745de499988f226624afc93112be0aa44be496392c624e41548980978b06dc0dc81ad1789397e27481e69cb314fc6364e55807a018a64ec34908fd1cee2a5873a988302ac6ae4b3586be389a3b6cb3518810fae1f5876c99030d7c2708ee10811314e0d981bb18a531162aa8d96986f14a429984a886f301c41bc4b6d96da30da60ccc191902045c6224c1d836606ec0dc8c9c88170e442054c1b822e306a5d5cbab1839394e5f8847917f92efe20e8418977b2efc5de4e3d822a0572242c4ef061a121271bc207095538c64f18187107d21d63f788ff030a21d2457ce891d1622ba4fcc5130481275e2a1854513ae20dc0c388e282b7056c0ca424d849a307a4e4c24d00b90c4e01e8312934b15044e489a51096))) (q (ReplayFast.packedGroup 6 0x1be03783b107e6270426084bb147a374c520406f80de107c1af83f313e626c2037c423035201bc0e383f3136d071e20f81a900de0f441f989b10e0626b20a9c831098626ea037c41f0762054c03784c1143212ec6e98a1e82a7108c263885880df107c4cd83b10b0e0f44263806f0982116c23f885e80df131c25d84e10a721c1c270806500de2c6c2ca8153022a17d420684d7085e13dc2ea86e70b7d06a63e4841f0f620d7c21187b707a20b043d541a185e20da20cfc4df1675067629f8d2e8337328c0d98bc282e30fec2ab856482db1624168413385422a22087c22b05a1032611884df03120a340df8709022e0912062c0ab1ade0eaa049c4e90d55016e2748e1e80a3078c2458240809f0c1c1dd85311b65004e30b8eb4801b130c421400b8a66149413840098122378a003c2a105a90016199852e800700240068bff000a013c5f9810f173e06bc6a3804d000608445fa80691d0a378c6098dff0912229c6a78bfc8007004c0068bff00a2000c6008c07000e002c1078bf509a6013c5f98009000a043c5cf81af0bfe37aa003c003180201ac003800d17fe004c028c489065d001e0048005009e2fcc0878b9f035e351c02680068017002c5fd4013980e0024002804f17e6043c5cf8333018a1a8424784f68007013c0028c0700262fec0048bf3021e2e7c6a380510666002c0014051801a39c2009c00d17fe00240878b9f000a013c5f981af0d6100260068bff000a013c5f9810f173e06bc6a3801300122fec1078bf500a2016c6038d4f17fa00b402b85a51b92123c6f5405b801a2ffc0288c0706fe3004002804f17e6351c0878b9f035e004c0048bfb041e2fd42448deb0a5e37242d282ac80a300140278bf31a8e043c5cf81af0026002410b8bfa8027004c02d400d80260144041800d00b739d40664051809e2fcc249810f173e00140d78d4702d90036002804f17e6043c5cf81af1a8e2fac02d8489001a301c0b68381180a1eb4028400d821e2e7c002804f17e62fac0d78d470d2e0e0c006833d0796300c5d98c0480b700140278bf3021e2e7c0d78d47009a016c603849907061d1c003405b800a013c5f9810f173e06bc6a38493067e08445fa8db91bd5013e002810f173e013c0dd8215180e08345fa821317f6016c1998d47021e2e7c0498dbf0c7e13d2049c215180e08345fa821317f6016c0878b9f1a8e0e0c1c28bff180a0d245fe88a70b4a16b43088ab7044a2fbc15e86c902221b0c5f6405b821e2e7c6a3833300d201342698c01140a2ff4016805b0b4a16b43088ab717f22fbc06c8beb029619041c18e6317fd013e1068bf5042a301c0028d47021e2e7c0dd804f17e2183474484d30c1e30046ff8a05114e2ff2027c005021e2e7c0dd8d47002605cc02789f517fa229c2d68611044207446d18364809f05cc002810f173e06ec1068bf5042a301c0098c0109a6024c4538bfd0092008c1708bff067e20b2002cbf703360014247804e800b043c5cf81330416043c5cf8171040e2fcc256820517ea00146f58dc90b4a017c08780c9173d05c60cd820b180e043c5cf820517ea00146f58dc90b4a05c45ff838302d905c60878b9f0656043c64c416d867e166a099c1b30335043e0b8810f180e04cc1058bf682672fcc0d8816d17fe124c0878c071cca2fbc108821717ea2fec0998dea82e3043c129416d821e301c1058bf71cca2fbc10a8211042e2fcc5fa8bfb036205c46218489033a04ce702860f156d043e0878489091a310c5ff410f88021b147188c03021e2fcc0998bf1035a05b2099c40117fe0e0c3628bfd066e0b6c191864f1b6a043c5f98133192e2fdc6068beb049e08245fd4133833e383c0d88bf5040a2fda087c10f0e8e10045ff83830d8a2ff419b82db064619440298e6517de04cc13681c70b7d04ce1068bf5040e38445fb812917e206dc0e987da821f10045ff83830d8a2ff419b82db0646378402984f11cca2fbc00984ad021e00ec0b9802308e209bc5f58207041a04fc5fb8bf51a8e39ea087c4f1080212b43628eaf041a1b1472982071ce503160d78d471bfe017a004cbeb0296101a002cb9f1a8e2fdc040820b040e08146038bf317ea123c0d98deb000a2ffc19f8008800b2e7c0468bef1cfa2fac6a38bf7040e2fcc1048bfb049e06cc1058c07091e08145fa8deb1b9216942f98d6100fe0314002805d01930ccc1a2826117f9027e19f8b04812708345fa85a50c7e0854603837f162501461058bef173e2fdc10a821717e6199c5fd401380262fb2006c4990362259400683268027004c04f804f8416301a009cbf71a8e027c603813317e6004c5f58145009e2ffc049801f042e08445fd8bf5049e0a1c0288e8b03fd027e0998bf300262fac0a28067009e2ffc24c838301922fdc6a381a9043e2e7c127809f17f503260278bff02662fcc24c801317d60514049820504122fd45fd817103420a1c12780c9078a19d46028c030bde371c6f7810e843f013c10f8bfe826704cc0e3cd47040e2fda099c133055e00740e381fe855f013c5ff838304a70854603421f870607fe0098beb00ce051404985988267013c0098215116e30dc25485310141013e0098beb043e013c5f9801317d604cc1278bfb04a612240ff82af173e027e104820f17ee2fd46a381af1825013e1578b9f03fe04cc0098beb009e) (q (ReplayFast.packedGroup 6 0x140224dc75f106d11c65ea81b91951012e14f849a80172fdc025800b09f20fcc2ac81a5041212ac4a8847088130e4c20f8419140a29ba005c4f917ee012c2ac81a5095612b4381800b0a6209dc0698e2306920eea005c5590015012e5fb804b079f0e1c21e404b834a012a1bacbfb03523a420f4c84109862792061c83307b620da025cbfb0a72012c15c89750186157c35c81a90b25030e5fb8387001901b627685008097012c27c84ac8097012c27c8702801b003440883db13b9012e5fb85591cc60d241a78319070e2fec13882770186032c06984f9095614c422d851d0f6601b40f484ff044e064476e804b00f615dc4ba8e9083d32fec2af86b50cc62544209899b10220f3c5fa8e9080db14e4006840917ea27442b6821b044e0644448804b00da01ec43885790b4618242fc81e906ea21d41af889a93a314e44a88219082606f454b835f11362742006ce6107ae0f840064bff8b12140220bc237057209c21ccc39906ca105a5fec8210986262a5fdc54b10232824261884c88e311cc2988471016a0ee2100c1fd102208025fcc5891c9d2fde0a984c70982217a5fac4e108112fce69683b887cb0f942608e8c97e31cec47b438589d20e120f9c1a303e521161ed88448bff15b451e43a7871a02ac2ff83a697df13942bc495b87de108c22c49518b0e1402490c1871061001e0b2800682670594099426f92b624844ad826f12a1256e4ad82a912512e5e2168b96843f0aa410f4bed894e00525f5c4e9111919b6336840e92e306fc4b84b9f842208025c8c42d08912df606680fc8963109c25880bb07de058c45780431635087e0df821e96db139c26f888e96bb15b44e0407d80fa312401f83bc969b0f5c4d649b9933e0bf44dc4b438ade3502178c38d05e12cfe05589a296770e342df4079862e01e259bcbbb02322e92489c37b12252cc666c84931a2d2c6e09a8b2b02612c4e2b7859295df25e463c4a898a1611ea541c07f00b129f66dd84f48b3b0f5c2ce8a7c95030fbc5744a7d87ae36a2534c3cb18fd28ee4bc8c76942714cc29484af042a30da121c59b0486143c28a8e42890735fc2928482915f109c1df43f18a4a149c1f88a7c913b13ac1fa8aca912711bc0b984808d5b08c430a857b0d5a05fc22d8a569123224444e83d7112521d6457887493eb2db460c81190226302249eced31205074e0e98c26873b100405585fe84d709ac49e839c93e701940358c1493c30a6c14749c982e6085401d8195040e063c27785008bfb152c2fe49c780d201940358c30936f33d41e28cf292f70f141e18cf892f325e41e583c31a2525e668a83c51a35259605a83ba85ff0e8c01a82fe927b15cc29b88d587360e6401148b787ae0f84421483984fa155c6124811808206523edc57112ed1dd618e8baa8a93173c2a4877482971f6c0a2813f0296321a3edc7db027a051c63047db98ba316a3e0c53f0156280a3dec20d041e09c23d0c39b01411e761e184f48003023c0008d328f1f023c0dd8ce5114d18be317878e86c3085c1b042b185de0ac23caccab035a331a32ac6550ff206140c3887a8f1323dc1eb88ea8eeb00a404680568e130e0419c86bb005a2722327c4ef0c9e062c62f470787820f0c63a47038a5214cc25546e7942622e42718a3a8da705fc2bd460587b20e442168604847708ec0da46c985461f2a12ac25505851b0e5a68b5c8d6313843ce46ab8f6e0f843d0436b81220daa350ce8f0f7d1a5e14080fa8ceb246c094464f8c9e11fa333c01f00360302327ca6b031a121a324c5e90b9613d2317c62f0f2918fe6b98b368c5f0aa43c4462981562d0a307c53d0a7e1fa2306c8ff0eea055c46a45ff969a091204ec09d019917f62a68938817b154c4a740b5816a02f401144f7827a13da037c42700dd17ce09e8ca4849f00b412741e589c607922f7c08f1bb9176e1a6832a89b3147426c417184fa05c2226c44d071117560438d8a8ba70f0461745cf8226303a2b2c4ed0ac90ac620f8a68847b0ac4280417d847a05f22dfc53d172116ee14e8ed08a1314fc28445b389ca357a281c5390a05166e29e87bc8b33139c3844565853e271a28dc349071113de0448e3c89eb05146e7402783aa009a279c3371855136629285330a56071a204c83d09862782129c5a31cde18c4129840889af0acc10144bb871614c475c83a489530fd46bf44a789da1f02252c55116f9128e6e9849f8a02081c60b84ac893713b411582b3138d12662aa8e41042a356a234ca4b019904ce1508af9026510ce0818468885f150c6d5440d89da3592203c4231279100e2a28aee821f0a7c087440181560eaa1c2c0711a7607a21bfc29d0cf104a6108812886d701a46e2432b88ae0e22193c95519190c8e1068213051d0a1e65c828719890ad61af82b509ad0bc629e8b3e84ab366412a400b801612aa176c9c3136e0f6c4d642b383220654276897a855f04fc0ae42398a6608ec11c82ad98be36ca146c06d03aa2952144c83905120bdc415428985fa20e2040c6490b4e0c84040805884df0aa44bc426d837211e402e8db105fd094e1b68684849f0d0c5f38e010bed088604b85c2843f1364314828883ff084410b828e835313942708a3c80df01bc0d483f51421071e176832c835306a4037841f08460f440e383f51d9628920e3c3f5146d06a603783f51489) (ReplayFast.packedGroup 6 0x1f343ee8e1d045e15b41768c411aba0f4405187d3153e167c3eb41558016220c26187ce80b71574005805b0502064429c807b036a055426189091d6a060c30e8b110af10556005805b0aba0a040a9815500f606d41ce87f110b615b41c38400873b002c02d855d0502054c0aa807b036a06441ce838707c90e7674d8189162106d60c8800b073a130c43681b50f050e763aa87e3100a06240dac071184d05560c885030c3a05542a68e910ada2c4448781891ca105560a9839d036903260058e910a9a1424405405b82a6032402d85390bfe130c1ee85931af63ad41c3815511fd17fe0a9838707ca0f74200ce9b108a21521f2c7ef07b61faa064c05b07ba2c7a02dc1b50ada14e42bc862d0c12164c6bd800b0192130c43688cd0f06016c120857b037a08b47038916819315b43aa87e3100a0624064805b04821fec0de822d1c0d0e762b685390b26196c322819100160f941ce83f300f6142420087548a13002c261886d0a122332200c7e3100a06240388c2887cb002c1f2876915ca1e0a1f2c00b07ca130c28388cc87cb1f8c40282fd08010f762b68e4d0bfd0e760058983125906d60058945098620220a9c15303690bb629c875f0abd068e0558b5282a70f741f2839d02a6002c277818b08d6386445484851a62068c0bf855d12520bb433a415387ca054a1cec39d07ca1ac4233817f1ba60bd400585390c2e2d742bc861d1ba2237a30bc55d017214e430b46b189d21384447461796ba21f4636877c873b0f94358839d16ba14e430b86b50986223475a88da8d6b2d7441587d11d361f9a1cec00b07ca2494261839c8d632db45f5467b86762f6a260cecf09470a6c33443e587ca2fdc27c84ed09450f961f284eb1ba613e424f4417940a2d1a1f2c3dd082e130425883e48983130420b8341098e14e43ec885b0ec219ce2b68c6c882f130426384170fb2216c3f8856d09c63aca20bc4c1082d0f8e03880ab00050f765fb846702fe0f8c33989a1098e0f72339c00b0b750f8e33983e3169919ce5fb846702fe002c33984c7122919d63a088de8ce7002c32ec80b0e821fe22ddc8eb0e8224c2268c86f140e0e3405588c6897717f42af86b70cb236a449c88910e820e3447b43dd87ba20ca255c21b09e22ffa225c4e30e75105e0058805098e24921cec00b0ffe13044024361854610ba167c041008a04ea15bc46b1ab60b8475e426b8ada290211cc56d10d1030e45b80c2834b1384507416d8ece12f43e2400b80160e1c0b641a3816a265a0b6c1a50369028633a8486801705b40d1800b0142032e1838ec4814309ac0bf816d034a002c0d18239056e193c0c6801f019602cc05082b90b75028656981790abe1adc32c8615110212ec05042b782f22b4c00a821884eb28c425e885884d7002c0d1816d09d609ac240853104721972138c22712a109ae27584870da2317a0b6c1a3001613ac0b68229860e0fcc3d9416d834a05b40bcc179056e0f6c167417987c20f5c4fd84bd108505b611488710016068c11c81a502f2193c11482f5019605b427584810a4a09c413b82b909d61204298864f04d60282138c20d042a081c5ff81fc84d725d4569855f0d7a18cc35b865901460eac1678e9108961ac40ab897c8453068c00581790c9e032c00f81a5047213ac23f853104d6028407680e90d9d05e600581a3034a08e4275822904e205e417a830b15a609d40bf87c884eb157c35b86590016120453580cb04ea276c3118e9084eb37cc1d58da901461e8447685070f4505e62ba84eb0a8611fc1b985310a4a11b44aa81790d9e038415c827484e306945698218845305b400581a304520c2c2558a57064e09c2167c9d9097a20da15bc9cb097a20ca138c35306a205a40804229834a002c2758ad308fe149410c8417057219ec382421992ea3b24748416d8346002c13c816d060e09c42ae800b034609e40b6830b0956295c2688e3f021e1ddc18182f50a7208a415b821906c20d4c1b28a3512ea221c39e85a3018619cc2fd838f111509c6138852704f2043c00581a302da0c2c2558a57064e134471f817f06060bd44ba8365056e0d4c1a886b50202162c167815108321cf421e8d0d127a21041ce886f074a37c4458439d8a2a0e3c1c6839d0f4509c60d1800b04f205b418584ab14ae134411c82b704e1224653a83a4895709ac0658a6a82db08e4275847f0a4a0adc0b641a5801611ac2ac84f9034a12aa3cdc79b0f8327741ed89ce8f370f841eb879b11de27f427087c091170f841eb83a90f3602ac477487182fe21c2443c8b107c2276a3cdce570f351f2676487c911d6322c5f8487185ea1f24475859d11ed1f2628484e113da141c3e441a3834606d213ac4eb0a6609d23d9c8a908fe14c4237896484d714cc13541778a6605da33dc21517f105b61388215045205b2268c4eb11260854563818e84eb38bc13b426b8a4a09aa0bbc177090109ce2168a30821f2b1c10b810e84d709d41098272836b28bc47841a38aba002c05c84eb1ba6119c024846b0ab209ac4548ebd1116068c0118d31016a06d2135c04908d615642a189b506220b941fe889905c2356c4e484d1135619ec135825d01f91d7e72e86b68e070c0444346b9883a16320c9c0210036064a35ac22905a1002e00585778aee217c25e8a388cc70f6c4084577896a130c432416d82da))))) (q (q (q (ReplayFast.packedGroup 6 0xea2302c3d50a1b0e342a785be87430e84285850d0d1611ea2ffc9011c1623a22fec2b9058511de23b8a428bb31c0c69445bb8a463622010c0211c75167e54380f31529167618483be87530bf41d441e7830a079a2cdc3ff1ad50fc61f885608b2f14fc71040a189de02822bbc56f0c0900ae1a2802a8abf2414580455d8032069a2a6c2a107b90ace15182b28a9715b450740b78a6202dc6924539940a2efa13dc0ab04f62e32284c533052110564b1826f063a25ca0dcc41d0829066e0cd81b9035a2f32283c1b31985140e2cb862115a113462708ce882db13b4113820f1565040e081839102d913263dd89e28983130449b854f129113062a885531415030e061885710960f4c41f42ad94d60ab225dc157172d127e06680f886bb03cc07a835c893b1ed43cf83d30f5111de53189c288eb27344f3831d133d112e1ed89b8886714ec3494431982230e4001442f9a1e0cec688440387aa1e7a200c33719f90f9619b8d1287c718bc13789630eea25ca1f0c48f091a334a179c5270a4a0bca1eec5731ae10e862ca8a0710de17b41d042a992da2624154894087b70be417b89e287af15cc35c426384c628621ceca37144a10b4508439780e223ca0d5c1ab17410dd64608ae317c10d7659b8bac84d72eac5d083391822000c1358115187d09ae6268339189d06ae4fa81ab04d50b46109820705a10c9e2118d6486170c2c24784931a110c2e664848d19a108960448a48835f327c61681d91971015e04781af044a36f402b415f811a057a176c35f10a10ad6684849319a10ace2b98421085d0a360ab8e6a8407075c10142838a220ea213ac1d7178d09b61c380b8807700ec47083db11c502fe0c38dd0816f02fc05b8a6a84d314fc56f40bd8a9602f2013c087004d080603389f2813b09a404e41e18a7e07820f4c571086500ae015826c836f02642ec419f829210c20bcc33f1b1d05b627082b482a715b40cf40c984360a32052c0911d01024e5db8c50811715c45b3404f89da100a01dc3e11c510036080809b01fd00060278153001a13b4114857702a6013c00680010546109c01d852d171500ee2768d9e8003054c006804f09da2a84000829f04562b1c0f4801900ee012a000c04f044e002c049804f057600342768153154202942ae8281091207441998ced0192372c61a808b0002162c0b683d1007606540b58173198a06c4351403b861201141df40019b9633b427681d115660acc106803b0e7a0002064c00b0126013c15d800d09da054c55080a50aba0a046768489066632a40db80c90b162ffc0b683d102f22cac0944179861204a436383be819333b40e88ab30406083446b800180023312049c153070e00342ba8bed009e089c14d84ed03922aca006c0c9009e0034563816100db085c67d400d82a60e1c064804f001a193c00f836500161574140809300da05e40a9800b009e0a8c0c581a70c9e13f40a9855d00160a0402784ed0422085c0fe82c302fe197425e873d12e60d54680406d809e089c03640938126150c1c384ed066612242358dd3193a1b141a88a131a6e080427e849d0e7a030c6838d0b17b233c44898ccc840313b424f406d80da013a006c153070e00340b641e9842208020b6c3dd06e900060008bd48193002c2fe804f02a607a4327828305da0e1c0bc80c90abe1afc31a82c3054e05b413a8d9106150b0e14d801f002e3b42064c153070e05e400585fd0abe1afc31a816d019209d41858157058618dc4b984bd102d0c2e46c8a9912f90bb60a9838703d2054c027864f003e005c00584c108ce05fc6e982f512ea1e6c25d85ba8507193c00b84ed053e08ac5638077173d07a60a9838707ba002c2fe800d0abe1adc35081e91022141c623859d08ee2422135c67d1816306c641423f8ae215b440942199cc22cf2064c00b129612f4405405b871e2d82027c153070e03240a9805b009e0f4410c405b80b615da027cb45060e013c237865f06e50326064821980b63b240058ed5117e0bb445a826a836b08fc3d0415589c21d8a064c05b02f1024e29581c10d8a36ca02dc153070e054c049815500b62afc064801500160aec2ae8191014a0a04654866310e903260a980930192016a0d1c0bb07e62e2c1cb8b7c81930a842138ec501760584250813a815313ac2a18d788127054c1c3800b0192119c02d801502fe25d40aa87890f82024c05441558016016c00a85fd0431032676e805b002a25d400680c881530f844a040a580162f142618bfd014a0aa440540a5902e130c4b740939ba2187429c8741110e15e202dc48902a6016c55f8dd308ce28a417a830b189205fc193818f0eee05ac4e3800b0126222443d8539014a276c1418894814b1dc41178b8d0156068c1eb859b09c2227a049c4750126029400585fd02a602a448782ed02aa23841ed838711c505561eb83e1070e23ba054c5391d6a1d0430e8d7b01520f5c1f1839d0f4d02a64ed86230af1029600580a5118a1dcc463887719160f5c26840a58a7202943bf87850f0215b422540a587c619cc497409382a60ccc00584c90d1e055429c81b5121e1d4c36f8c8b0fd201c4049800306ba0294054857e836b14e46e8861d1af606d41f18763073b15b42718592836b276c41e856d0af105563aa87e307c6200202dcedd00b6055426188ba82ab05542a687510fb2) (q (ReplayFast.packedGroup 6 0x19c02983830011031e1058217197a00fc66240c185c600f41a98dd6813700c462a808d0442331c60b836319920ffc19e85f280f30ffc1b1403f8122135201dc03118aa01941c080530882052408b803b199a115c64d80890d3d00ee0188c55012e0e041e0819f07fe0d8c66385d31dae1a62018c09b19920304194809b199201e401f803b00620bac574866681830e1c01840b3805a17da04dc03b0d8e30b418c803f199a00c422080b318c60f1404d867d08a2326c648864909ed02ce01f8ccd00f202cc663409b807e333403c8cc7066a0f1424e86ba80f3305c664803f199a1b145e3833d007e1b145e3803b123630b460b8cc9008e33342ea85a50b5637342da85b700f20e7c060809b18c632441e284f480f300fc66680310882363463180cf192213dc64d403f80f200fc06386a9198d031e0638c2d046601e401f852e818f00ec3634079807e00ec03c8cc7076618fa03cc03108ae326c2278ccf01d62f1c0468cc9067200b402c84ab0b4900fe1fb803080772ca45928031007630b401f807881331b145e3403b80763242013ccb9004e32f201dc0d11936031c5e3803b198e00c422084f70bd237fc2e585d5066602641a38ccc813300c41d9844f134e333c06a82e118c6332404c8dd881a300ec663811100623244366814508a2115c6678ccd0f3a17246e38da707fe10141b18cca818f00ec66380eb06a60344071879a807700ec04380890ee62f1a01dc031007633340638c6301d604442208bc708ae326c15785e91bfe2cba063c12f007700ec63180b3875e32440188441068617542d585b509ee033c64d403b80760f14664803106de332c1c3852e807700c408881150c9a00ec664836f1cc6332a01dc4410ba6333c2288c9b055e17a42e587828063173417680311936049c09280e701c615a46668b29164a1b2c39e80c28063048c0968c2d0b9a04440638cc707120ccc17680a3021a332416d8031199a03ac5e385d50b4216940e88647160a334427e8175197900c60638cc701460bb41c481230b9a04b408683d106ae15a417680d118c604fc66483c50072031c66382db00a604b4616803100ca17341c480c3016600ec0ca86a7013232420cac16b03020ab40ca8c9e821b30b40888333164e0d341a78d6b199a15a45e383ff0baa16940f78c9106e204f4086810b046a357401dc03b0bfd04b609685cd85da048c3338364825f035466641238b9a30b417681230d1a1734616812d807e2c2c0978b25165204b2346c09b172517360638233198d048e6318ccb0b9a048c66645cd87120ccc1a68cc90b9a0e241a68cc907961a32190cdad165d048e631812307860c82091cc6319960e241998123069e1734664412398c6332c0638cc707120ccc5e3802d02461acc2d28dcd0f051ace5e3805d0baa1cf45d388cf1859048e0638cc7005a0e24199836f185a048c64d8c9114fa17da063c38906660d441a48ccd1992031c63183c5140a332c2e6cc1f093b193408acd610f05031e50282ed0712033c64d835306a2333464880c7123630b408a849d02e21aca063c389019e326c1a48cc919960d4c5e38351199a0ccc08880c7064310f466740c7878217345f340118c8e37341908011018d17362e68c1e8f37395407f43af81a22f1a176c2ed198e0ebc66580bb0d8e146e1b78c2c875f0e245b982ed07a229bc1b342ed940a146c1c4835307660ed41d78001199615a43cd84fd0e7a219c20c82ec8f3715a4256830b0f1300045214785867a09323c1c4f519211dfe19e83c5049b09342ea477d89fa32f23bacc17199105d60ea81db197205d464f477381c6326a265c5f319211226244800109951b360678c628c73046436686388ee30dbc663476f82861a365d98cce89571adc06a8c6284670dbc665421f846606fc2308c890956087a2cbc38f0156165a167c4231c05090e29e8242850726f42c640b7816e02e2122c2450d1a186c23d85fb0505012e0b2842505421594167804a8d471a8c51d46238c4621e23b4cdf50ed2241c74a88788edb08c411987e28ed3217448388b889c7376c4c7448b88d6155475e8215065239020f2c21d03c9087e271821e83cb060c0f2848b11911d8e1fa856a86d3379c1b446ab863a1d4224ec6ab09391d7e5ea81b319891d7676782968eaf0a945dc82968eab13ac383464b99aa2f746898d1b0c9633d23a8c751037606c45e5475197a606cc66046b58d6a33da3a0ccdd0786319a39dc38102f11c1e72383648e0b1c140dd81b3197d1c165e881b117911c0e3818863105e1d943ba884a8e0706ac3c3876f0ef21ea43cc87c303060c740cc8ca08da3014c035837b1bc5098e1318a0882eb1b4421281750aea0a7456c8e0d02c60b3a36fc32d06e91b4600a81748d7f0aec04246bd82fe022a35cc53f140505e604781788d6f373432383cb07022f046ec46b592f631cc1e08c708d6326dc63746a38e0e2bba350ccd703662f7a349cddf07751a3e21e841a82072034412882d0eb2040c413468b8ec61d5c3ae875116b61d5233eccc90702333a33ac99f04d61e7a05bc307016e11fa218c4310eda0cd45d544858a62121469846738ade2e421d3c183074d12ee2b784ba8cc713ac114465f89b2353423f465d8a7e1fc2322c35f196918de43584b9148518d6055883e8c47225c055876e874314ec1d04617826e) (ReplayFast.packedGroup 6 0x35842d78a8313e100460188c55012a0014665837b0012326c46b80f1022232446668145066a0f1434c80110b8100be6318cc90012326c0178c2d006e2f1c1a98073199e053402c407388a20e2202cc009193600dc5e380f1199a0f140188c55000a332c4f885d10ca20cec60f4037800a332c01b877f199900de0048059193500be6318005199633241bd8009193600c462a8b25165232440a2802f197a1b145e38029011e00dc666805986a20caa01bc33d078a016400885a4805f246c021801f83ea1a22004c00902860014665803118aa007c6638035005e00dc1998355069a2f1c664808d00b237fc368403f96160e2403b8b2b0e6100de00f8cc7000a332c004837d028601ac01f8c2d00e600dc5e3804d064101ce0468274807f007c6638005046500de01780051996075c61680df01a100be666801f198e0014665803118aa002464880970226101434c8dd50b9d007e00f86c5178e0cfc3ba401f9922007c6668009000a332c0188c55012e10142f985cf178e175c2e580df18c637643ba401f803e00240a1803118aa110c04c80290bee3804575401f806231540888119123630b2004c009000a332c017837b199200dc0188c55003e2f1c1ad84ca803f00240028ccb005e0dec6648037199a00c462a834f04c2331c1d1803f065e0ca42b3801f16e2267c00580cc807f00c40a880fa806f333419982610682331a017c009199a00bc1a38bc7006e1b146634037801233341a0802f80e633140a08005199601ac0188c55013e00bc668803f006e00240298cc9199a00c462a8c17069e0ca46638b7107461c9a01fc0910ef900de0178cd100e633140188c55006e044c648403782820014665806b0c82179401f877c805f01cc6628141000a332c035803118aa00dc6638083185a00bc04480870132013404d4087806e331c0048ccd182e0cec6644083806e331c6678b251652021c19984a10106246a043c073198a05040028ccb00d600c462a8087013f2f1c0268029011a026e6d685f6810f00dc6638ccf164a2ca4250891b06a6020e15184ed1aa60e2201bc073198a05040048ccd000a332c035803118aa0bd41d18083178e00dc0298cc906de30b404388d7115e0d3c3934037800a332c0358009199a01cc662814101062f1c01b851b010f0ccc0eb4037800a332c0358009199a01cc662814101062f1c0188c5507460bd46678087011202446168cbd006e07d404d86430c8e13cc664834f04a2113464f8487077e266204dc00519960b740188c5505fe11e43608c9e810f0014665806b0282020c5e3803118aa378c33789570b8a37b42f2836f185a00dc46b8d7d0222074401f8699197a003c0f689851971020e0268343011a36b4059407380120544018810100e6085c668407f812e3242039c073041e00241048cb9000a332c26984f1006231546668cc707460d0403f8cc9069e25441df899c80ff13cc246825880e702640048ccd00e60cf43ba4073811a00c462a8029041e17dc2d385b100fe30b408c8073013e06ba03fc5a71b6e16946fe8dff011a00c462a8029009a083c65c82a7000a332c250891b042e08240e8811119a230ec65e89851cf607140b7800f027a199203ccab7014a182a004cccf179e0d440028ccb001233241bd805300d6331c1aa8bc7011a2cbc2d2876f0c8100ee20c84388013113c71940058012326c0028197007500260188c550012331c01a8005164a2ca403c8c2d0bb60cac664833306aa014c5e3808719a2388c18584f307061d1c40e807f0105021e27d8689018d020e5e38de10ca2378c2d7808f00ba32f43608ba680f3001400480f101c5009e6ec83cb0ba2194435d4009800a03ac1a880e6800b1be45028cc7006231546488097000a30b4666807702221a642e081ef0012326c1b383ff021601fc0a285c318c6035c5e34009806231546668c91012e1a642e28008800b32440028c9b0062315408c80090b8a026a004c5e900110016666803118aa020c5e38087000a332419e85d51922045c110802700f2331a002c083178e0014086408385d200c40608cc9199a035c631833519920b6c0188c55074605445918b27078a04540918d51064a020c4f885c90ba216a42e382ff096a0fa2091c3a30c9a16dc1f383710891045663e8d630ba5027e04c85d50b4216943238115197a13f46688a051996027c664834905c23b646a7409f85be027a08ac1d1009207543bb8cb8821b17546b583ff004e3242075c34b0a5d039e01d832b1935009e0188c55022e025c2d285a703de16c4013810a81c700c462a8c91022e2f1c0438097198e08846668197187a17542d285a703de16c4013810b01ab0ffc1b340278062315408b8147198a083c104802681a3318c06881510ee2318c0188c1701f633245f18b4081a304fc0188c55011218e4220836f198e0d4c1c440c78df201da01dccc902a200c462a8c91012e044c09e803b178e00a404680c70bd2179c6ff8dc700b2042c03c8c3c818f0544664803b178e02340188c550052324409e811302ba11041c4833300b237fc004403b992200c41aa8be30712333c229803b185a00dc58d8076813700c462a8113012e333404d8699178e03060608cc6801300c462a85d7092a002465e820504120a1a004c03118aa025c09e85d702160ffc0638cd1001235ac6644009827a))) (q (ReplayFast.packedGroup 6 0x352a017c38709d601b41f7802f08fe01d44da804109c60112020c06d070e13ac017847f0082010c10982b707de01d418882e1159a0b941fc8073087e014c2678025092e00042498a1c80a7150c29b825b0501010e03683ef070e13ac0178041159a021417285430a6e114c03683f905020974275848107de0e1c23f89b500ea063c076854315b207dc0f880010d920d74435404189d600bc23f806d07de0e1c03a8d73136a2b3424083f90016150c0208085017232340c7804315b207dc5c180010d91010e229806c808313ac017847f00da0fbc1c3848105ca0fe41c38d7300e6002c2a1826d191a070407b809d0a6d00be03683ef070e13ac295846f0082211c017842506c2063a017c043005d01161f784eb108e150c0c7829f1bd1010e036852b0a8614cc1f7838700821e2c23584d90342000403680ed01460fbc2758387108e05fc1fc83d11266010c71589d313d611d41af8d04808701b41fc8a43070e237403683ef07f2243c47d88e911ea0d7c17b831d1a3900be03683ef09d60e1c02088470a56150c299878b08d613640d0846f08da116c17283f900e6002c011823b0002288452184c1008623746e5826b0cea1f1c3d7802f06be0bdc68e40438086267c4d787990b2e249a021cdcb04d619d43c387a905ee08bc30240418a66014c02082990cd10106029806d07f214cc02184eb090e06340228e2f008209b402e892b08a613ac235838700da136429583f900e6002c2a1844101060b2c0438b830eb21e6425e8796810f09ac000807f1485020e15e81a109d638d44e3846b1c5e136428082d709e2038470b814b010609ac3458bbb174a1d443e2831b0449020e23584d901c2385c22d89ad02060d745dd8ba50ea21e5c18f822480bb13ac02e82c70103085c280405d89d601b429585431bd1014e03683f9002e010c2758487031a0114295826d1c6a150c02982a51bd1014e039800b00a603345d4404380da0fe41c380b900da0fe423580490002290c021846d070e0fbc4d380730016000423584d909d638bc02e807f8eca12fc3cc406d89d601b403a85251afe13ac0368075087e0e1c00d846b065a002c22c8423084a01cc03f800106e6246c4d380f902020204140826500ba1f2a040c56504f238bc381407f89d601b403a8387003611ac196807300920dd403bc001138501d650a848080db0e1c275843f0016116421184250afa01cc2a1884700ea11fc03684eb00ea11fc21f800b08b2108c1c38d73084a18fc234888480db0c444da818f0c7e03e4080806d0502099c12f82e680eb002c1c38073087e116421184eb108e14942368d7f08d60cb423e8375135a116c3838e2f0002290c41789af137e0d7c61084f109fa2c5450083c10ea101b60368ac680e70e1c21f800b09d6150c039848106e614ac2998525007a256c3c54073870e0942005c45709d61c1c039800b042e13ac38380731b4a002a039c4eb0a86355403b82170479002e0b3816309d601fc0058501040a07c43ab400b80e60e1c005807f09fa000412882150e7a21aa005c081001611ac6e98c171a69002e04080d9059a01fc03984eb0016081c0f88bbd0501002e2758387065e0b3403f80730a02085414080e502c603bc03a800a810303940b182cd00fe03bc1c3807500e613ac292847f010e305c28084f90ab638bc005c0830102002c4e14081975a2e943a880811b42045c3d54083801621aa040c751174a2eb46d0831d022e1f12039c07f09d6150c040847f070e115c22884550e0e305c2b585691afe03bc29185570b76370403a80870a02084410b8215138e020c06c8e9f123201cc4b9896311ce1aac13740738d46192c03989ac810714a404140878a5208140f882090107058c14b82a48103149422b8d7e80ff13ac03f83f9159501fe000846700fe11542288399037101fe2288457070e0d9c5128a4506be0cbc50884771a46341469083c301b231ea03bc54309d60f5c22a828280bb06ac02e8baa80e70d1c33d405d9486212c18e882e80b30f446bf889880a70ae473f403f8caa217c45d8183121100de4c98a3702ae1f2a018c2a71ab100be3d4831d0f3100ae298847d0779004e29f8012804f215c4c38a33116625ac0f28900803f290c4118cda8023009c24782b48013082c71b4005800a00bc66340058022333401b8333006231540138bc70052002464d800519962c9459482dd074600ac64f803f0b4e175402e86b3185a1cf4020801e807f00c462a8011199a0e8c0138bc7000a332c16e802b193e36dc1b78c2d1b96044403f8698802300dc1a68010806f0044194801b005e331c0028ccb164a2ca41b7803f185900be60b8010804f1b146638005199600441a781d70a3500460048c9b0022035c0048c9b178e00bc664833d004e3332017c03118aa00a401b8111005e00146658cc905be014c0048c9b00d62c94594824d183e020461686511b6e16bc648805d121a025c047857f015e32f40c08689193e01040fa4037805e002464d8011000a332c664803118aa035c5e380db199a1e1419e8c2d183e246c3268cc70b6e0e8c00083e8805f33240178ccd0782333c21e8cc9005e33341e08ccf0012114464d402f8012326c013c0db002300c462a8c63012a00146658cc906f6002464d802f198e0dbc6168011187a009c3d68cce806b00d435d864d0ca2) (q (ReplayFast.packedGroup 6 0x60c028406b821600bc033806b00ca1ce436d811f0e66259c33b85e30259047e091873f005e1b6c085873900ce01ac03287370722103c33b85e3023e028c0864123805e1b6c003810b00ce01ac03287390e4a055c33683910e6d042e388810b0e420a6c0038725024e048c39f8a47025e177c399865b01562bc439b412382161c8414d874f09661374091412f89ba3822093c02f0db5042e017810b0db504566ce874e82171d3c093810b0e7e2b6c05181148217019c0328733021618ac2f0812d94be1c42093c127148e17746fb810a824f1d3c017800700ce019436a86ff149a18ac2f08a5f023e3a8439141258a762fba091c41d0d490436167891b06c60802017c74f005e043400a810d0dfa1c8403380690e2223443744115822a1c42086c4b3054613b425386790e1a019c03587390e6614f44b38d81021a1892085ca4d0e2100be212802f09662b52017c4b3070e0fe4017870100161c2c2b584b70e8d00be1fc802f09ba21ca017c29d09621bf4017871b0e321c741ea856b053a1c6438e80670e8e0cbc18e8c94805f019c0348a4f0312060c00586e2800f00bc003809b87f23a8a003c02f024a13743a4802f153a1a7434d862d02461bec08580070e3e1cbc2ba809a82472a7434e860909be1b94032806903cd001e00386d900ce01942f08a5f0e1d001e3a4870f0246001c01784250542049c3a18a9d0d3a18b4526871f0aea10342908d6c824f002c01741238df61d24387802f024604960058742824701940348a9d0c021662003c70f005e059467d81230e3e00bc003821b0542019403486fb0dca060c028822d0521048e52686271af6048c37d88c90dc9048e017816519f5042e526870e805f042c39f802f0e9d04565488a4c805f1ce475183f507f60f44033806b022a1cb40178d82822b10b41c8827f1d460fec1fa81150ce2194c1e88b990e8e0f34395411580ce01ac4b38d2b0e59042e03380650e9e1504751810b12060fec1fa87350e52277426e854d0dae297c6c28d748217042c2a0811509ba153436d41158532137470487110e663a8c1e8806700ca02ac52f85df0cb60eac57883fb005d042e08587211d46019c03287110db6293431585e107ea297c399410d89c21d2a085c541054213741ee410393920012080c5750d7d03ee0118ecf052903e65538aa90b1902f605e8a1081ef33740d98be4817302e43db40f1872610fa075c32d1a9a2dc2073c18709ca0bf412240e3862a1b3a06fc2a105a5035e3e280ab13d1034629d865c818f085c16a40c1880e102421f40b9885a1ec205bc61d13f102ce117868716e902be0058388813b36741fa80af09d60f44041809d07f620c432f80b308fe14c405b87e905ee031a05bc4eb08fe14942b180f501c2183c22d83d101a202e406080b6817313ac23f845b0172121c0bf822f0aa63744309861b0b2218cc22283c9078e0d145d840d18ffa200417b80c0816720c404183d105ea02cc52b853108b614942b1860f016e0304063c7e30fe61fa42a9831d19c610ac2168a850fd9030627580b901060f44060880110120e34270886e818313ac05c83d10a82154c11780c1167620ec2bb883507ba26a4159880f043e1f4a060c8610a1a20f205cc56f0ada08fc1bf884e816f183c3f288190ffa207c1c68da90ada02da059c2f507a205fc05940b78bf607ea059c80b10821fe45648da8813b0fec1fa80af106221043b38821013a1fe2057c3fb09d609fc1fa8563021e0102052c56f0b2d0276055809c813f1b0c5ba409d87be370c17b8d94813715141934099868602ca04bc47303e502562748378811309fc099407f83b6077409040598112025402c8dd300fe126204ac96d1206365c292855514ae0aa40bf8a31128215ec309861f094a216202cca310112240c04a8281065e10f402c809b13ba025c2a785511269025e4b6809709de0cbc3fa809d0576027c2b8853f08b6144452b847f0d5a05fc17a86210af60264252861b07a20b24421409f813e12fc421409f8ae20e34302826905ea184c3698d68813b25b404b84bf1005026e48187f512da0164044809505020fd444e8d7f02fe0aec2a3857b0c26187c4a0809984ae12944bc8842812f15c429f8923105226b44d98551094a188430a86ad0af60e340bf889d13b9016604484ef00b235a46d9818d08da0a9c154809d0536073202cc0891206025414082a705520a6c02c850914ad0166154829b05ea0a9c277817f031a02744f081cd045a14a4181830513ba016471685bd055237cc6d48a1706fe1e9204ac18b034e13bc0028001012a15a42b185290a4a295c23f80970136026415489e1013b07ac712409b89460aea04cccdb1461025e1a5865e812b1f5449f4091802e08ac14f8cfb0f262e7a044c001021e09fc51b408789d602da042c56b0107374c24c834b00ff0b84245407388be10ca036cd1919ea2f746898cd506f605e202ec39305c9002e005841d09d6017465d847e80bb0174275800b070e0b9429c405d80160e4c5408417001501160558242805f0bdc4d6400b8002150c017852309d61494240806d07de0e1c23f89b500ea063c18b800b008a0fe4140852905ca26ac17a817f07a2290c488807f1c5a27ba005c06d07f20e1c01780b909d60fbc292848108fe35cc005891b191a2e0c029c0010f95010e27580418a4a) (ReplayFast.packedGroup 6 0x1c220a4c5430a8a0e1c0a3c30f028b01dc1a28b6281ef29ec07b8a53028a29dc1e189a4828b29ec07b8a53029a0504199834d06a229c453683cb07021aec3268d6113e2307452841418a8a15042a1830f14da04fe000844a81ef299c53d85830a82151407080d901a629dc52c845914a2110c4d289dd07820e8c44c8a71069229b2075c14302bd038e1a380768193124c52140498092150c2a2815a80ab015406440cd868a2e12064c0c916fe29c2064c337067e29b2062c2190991002600080090a82082c1038e69165a290a004c001001102e617e83a08013147428c82070012150c19880210a82089c3b48c43161229740d9886a814300041ce40858002208a03ac42500e901de03b808504fa02145738076810b01dc00989bb1382137c46f8929045e2d744908e5a80eb15d43b5406d85fa0112035c4950815010e22e8a1a8083064c071401f94aa03240e98c32802705140098ea5003e3adc13f80430ac5004e6ce800b071213ac0428e2f0082007c10483fb1b2e2b2c292817f1b46255403a847f041638d433580cd06a601ac036896312e6339c009848d013b0f04534406d9596368c3ae4013963a3b2400987f904723a0c405401381ee0f0c2a588a31272004c47b406b8d4628341f08b308083010400f84eb0a0205dc1088217052d010600f84eb00d609fc7528eb70082158a035c01f1b3a0aec2758501042a002c03680af07f6365c33187551596149c2928955082601aa036c58b00da02bc2758d9701721d54293841a80db162c00f8d9d057613ac2808215001619e4213836907120fec6cb8acb0a4a2554035c47f193a03341a9806b0e0a0172035c2a900d6258a02ec2bb11ce0166351884c803f002c00f85251afe0fec1c4401f815e13bc240801f03e235243628c170546162c085809100b2002c1f883511afe38bc293855705761d5420c803b00da258c04e87050fd5007e277801f014201746cb87550a4e051420d405d80160174566868e8143007c050800b085213bc27186a48173365c09f85ba803f13bc00f85bb0951007e2778d49076215ac050810b07e21b141da80eb1c5e35fc2ab809112363824005816907c613bc240801f0216024415d8969001610e40bf8b39018a1a8449e80b9013903160aa876d1cb61d4a050c10b001635240508d9d09de19e4048805908721d540808ad9018a15ac71780af060609c419882bb0cf21b1427e806d12c61c14426406d857601ac382806d07a62102035c8e712be0f4c0358a0101062fa42028bb4818b0fec05740a1875a29fa02cc10b0016016204ec00b0142027402ccd9d00b1028604884ef12a61e44050817f090e2b2c17a83d1018a22744be40a1812225fc270808b12a5027600f80910a7e13bc2b88231034a396c0bf8acb013a08c429f85710122396c0bf84671c32283429285030ac6028413e8780814315c429f8a8f04fa258a04ec3d10ae202740a088490eb61384590401f821625d445281470a7e042c000801f09de02841e88d7f1596155c0bf85931af6374448f40a1828e14fc085800b12da000400f80910142086c4ac8b21033a367431740a1828e042c000801f012213bc28080a102fe256429f800b12da2c8472d822f1b3a1dea0a3c10b11a504f6000801f827a042c00f818b09de051c242891112ee392c04580a302fe3864243830d047629aa0a3c10b122225d44bb813d0f9618a44f7401f803e0634048810b050200040a2818b00160aec4118d03073a23543aa841a803f024408582810002062c2338e19034e11b415d8331003d0516005843c821702bc08584ef0536352418180751d9e07246b34141813a206a09fc00b07e210a2085c29b0a6607fc277810a827b1384522413783ae1592048c0af0c9e2b1c10b8137053e13bc2a18091050504de00580af0c9e1d541cd868e82673ad431d822280f31b042508486800f001c03c412f800e07e2096c00719c1049e003866e8247001c320411f800e163a08ec9a516d1044e08981b681cf0bf40c384e501ce144c28a847b1c920ea208ac1890741043609b89908217089c28040838002289404189b102160fc40868a188217045450c800b13aa285c4fb83d3023a042c429411d91fa14fc6bd899b144613842c9410b823a24ec2a98001144a042c08a8a1911fa08bc6e88eb502fe22b42418e1905ea266c22d8b3a821700045128083021504760008a25010605c44d8408390a6020c2638a248107047408f8083022a286208fc56b023b287c25f8852822b214c08684c314490436429810d13621314429410d9b2e155425c8a1e82170fec4d840c994aa03240ec8ca680d706ec28340698c6a1fda033c57b1926136a032c0a30d71014629e8578805f10441774007800200bc00386e1005e001c37f81150e2601ac377806500d23ad40c18619086a397a017c06b005e1bac035802f0dba049c035802f00a21bd452385df0cb61d3c03386ed10721bc471c86f280cf01ac017812700a21bd452385df1af61d3c6e88b8d017e05fc378889d0ded0146017806b0e9e002c37b83f90ad61b7425c8746805f1ba4093806700ca00bc08e85e10c7a088a017c02f0306049c0ab8903005e060c0c2800b0e1500be10e8115024e00bc033806500d2078c30186071af61784523871114be014412387170e2a028c625810c80a308bc0328069043a)))) (q (q (ReplayFast.packedGroup 6 0x13b410b8cfb004a08445594025853e009402a812b0422366a0a8c0f3027a000426f8a5b0ada164c050818f02be240c0c68393083e232c0c38150831f04f452d80f30ada000426f818b057a02840c7807703260f6434240a188560ac4050418f81e604f452d800109be0fcc204818e832726040af800701f1063e0508143031b020c079856d0b4618c4642418b827a296c07981430bd6020c050824a827b021c09e40d382ae034a000c001147d0136000804c80d3000403440bd800202f2013c001004d00de0008036830b00043b44181800218da0bcc001126505de00087da82eb00043734109800204220b8c0011d8505be0008ec682cf00043a64163800225820afc00113fd057600088f482b700043b24155800223a20a8c00110ad053e000886a829b000444b414b8002230a0a4c0011325051e0008976828700045084141800228da096c001129d0496000891c824700044ae41218002244208ec0010f19046600088148227000443c410380021f7a07fc0010ef103f600087f681f300043d440f7800220fa079c001148903b625b807681d7000426840e38002002c17e8a3e81c30e4c04140918dbe01da044c4130105012e17a82f9162601dc70a8082804b012c15085730afa020c115816105b210ec1b3813501d20092025c089138a0e1c048813f01220e1c4e2830f0132012c0eb84cc81b70f5403b40d98b3e2a6a069c07f03c2048203fc1df1c8a177c2f08d7b0c7a091c03f82c4819f0e3c12940cd898a01da064c4c5096e2192063c7f9018b12e448540c38ece09ec1c6884c80870e442a78042816f0be403b40038006071a04cc003062d023e0018a78811b000c5324081800637a202fc00316a90156001858c809b24441188976809310cc05b812480830be41c38076806b139c455402d85f601da004c0031d3d001e0ab84488007017c003802d000603a406e80ef13921464290821704ee00d2001c003000e0d5400080090a8616142a085810092013458c80410ed208340fe404d934a0124001802d000e037455c838713ad0126001834f000d0106599851d0a3215045c784af0191000e00380090b0a160402082030005010612880068007001c0eb8007005a03a407a804100ee00042c185850a82151409d8049000601345768a8b1632046420189a4809b00042a185410ed1000e0048aa3154a076c001404980ee15042a288970c462ac41ea88a0808300b40778006806b001c01680dd01ea00242c28541018e1a5a016c007005a00d41aa80091692001c2a0854516d2030c51581b102062c3a01ac02d0a8201dc2a2803516ca0cec0204035805a150403b8545006a2d8c1a0804187fa2da201ac0070a861514189402d8a8615042a2838700ee0c3c01a8b62800f001c1e7802d01c6050201ac00107b500b60168a77000e113c6f2402d800e00b401a85830a3e14bc227803a805b01dc2a18545061e308c0038541089e0ff2003c5430a8a03dc0168077000e01041878c22806b150c2a2830f006a01da020c007005a01dc07b8c17006b0d1c0664007805a150c2a2830f000e00b401a80f700820d1403b404181e62bec0208009169e06ec56e8197170210142a480ed1559010602a8076806b00b407b80770a8615141a280fe805b001c07b80090b0200b41a88501006a2d645c488a7037616b430880f316062adc10b8b78806b0d441a6833301c203b40798035011e17bc2d58041158a2abc57e811315c101062f78dff0b4a023c02683810e761adc55d8ab5028639ec1068abc806b00245a78b5115822a941c083cb006900b60168041070e03dc1ab80090a82151402480c3145606ec5864041808200b419980f7009a00245cd8b5716ee2e3c047814f0702048c2d285ee80bf00242c08500805b00b4020c0090b020202016c38701ee00242a08545005a2d2c0468b76805b00241a4838701ee15042a2802d169e02345c2402d81ee017c04c83870012150c2a08545005a2b045ab83c3018a0bf400089cc805b03dc0168099029e147c1c383330b06150c2a2808f0376229c3c7812d0b5a07441be85b9091201045ce8b17082611e413140998a8a0e1c004854116b22e6c046c1bb0185017e00485810a020d2400380f7042e017c5ac8b8916f206ec45385ad0c222adc06c8b0280bf03dc003838700121604280805f011a036457b408d81ee001c1c380090b02140402f808d01ee00241998007013203645794099805a053c04781bb114e04b42d6837d0b72122406c8b9d15fd02361a480d915f5017e1a483330012023404c8b4f0376085c02f8b6f1aee16b204cc00901322d5c0dd88a7042e16b46bb8b76813300242a284430132093c4ee89030b5602ac2da80eb01a62a9415f82171555001e07b80090b022d245b580cf15ea036c0038b6901f20d245b18501013206ec2d682170c222adc5af40f996d22dac5b283c11349001e0048b49009a16041a6850116ca06ec1c08217000e2d7a06dc0f70a8615140a340cf81fa036c5b48b6b0b0616142a085450b02033c07c811d07822d9460b8b630746051600089ee81fb03f45b540ff861e2e2207ecac301ee03f41e183cb16d22d941a68c17028903f607b85410a8a05240a583d1113203fc07e83330d062a4c2ea85a51b9a1e7456b414b81ee052400485410a8a2da45a483fd069a0d445b28b630376) (q (ReplayFast.packedGroup 6 0x73a07bc0fd11f2040a07ac38b01c210b45a140db81b62cea078c11d0156048a02dc031013a15bc213894d0c4a360407880f500b603ca07ac427028903c621280c3013903ae6a180f2812f025c04940c789ce04840c4816c812f04840008097031203cc2d984b10289025e049808501e6002c00081850b6612c40a64093802a02162ba8099010a02740858001053a023c1498291037a14d4079808306b2389a042c0f3021600040c5853b028a0e3c0618d4280e70484055805280d30e1c0398085013601a400580cd000101a6034815a811305540a6818301ed02160518165084a0a8409a40738146101c078899680933a940b4400d801a1d8c0494023810e0222006c2f50126031c07a835106120c041a4814f070e0004362810f1236007400681750322008c546805300e2052a011c53b0b2a01242f88113012a03fa006c01d000200940068097004617f40bb80f301d601ca00ec001030e0482006c281003a008c0b4800c803b0a04509801d010a145c07d8297032208345d34085810a0aec23881730ebd043e04980f506a20c241a486c50bb2025c08782810345043e01282a1027103d606380dd800203340a740c78016024c55f83888127024c3c4814f030201641838000817f040c07e8e5902b5024e08780dd012628c425c88588127043c04983511d4602fc4c684b9104102fe094810f01260d441d680f505ea13940098ebb0266031c29d813b017e2dd43b380a302ae0ee43398086827714ec30c861d1af617b42bc8b130a16021c23d8009030e08fa099c03f018e3b746e8822f0c32396c2f68a888253043c50684b91099043e04983510ac2151c2948ea3002603d406e8ebb0492217c4c58a39121228b43df8199045e055c099825511760a9c6ab8bc48127024c08680ed10c90436009885e8127004c02c809281eb20e407a8013128e12e440540f59072252a077c0e1010e0ee206ec38701b903a607480ed00b22012074c807019a250a06ec00b01930324076805910bd032651c80cd10c9030e0a0842d028501de19e807681730f6403b40838832020a04ec4210105021e20f80828103107404140758ae6020a030c5511b0d0176009808680631384079401980622a3a008c0b90102004410a84fd002600641aa80f500ee094462884b710bd006600c8013031e213200cc56901ba004410a801900ba085c2498c65078a335202ec6c50172310c00882150ad20374074801900ba35fc29383bb042e344c6878c590746210202ec4fd042e1ac40d88cd2803302e462182150ad2006402e80dd09fa0184249843d18d60f2c1e08c6880c310f435a81b10e82337a02ec38700b312fc03b40198ad203a43628d7f0a4e0eec27d80191b3a004c4738059070e01d4144806280b315a407486c51afe149c1dd805d002600fc434885910be04344204011803202e46218d9d010200446bf85690a52030c1c3806101ba0164064884d013a10f4673409d813a12340c6409d813a2c741e18d268193081c5ff832280b30aec473843d00b1018602e8d7d1afe1b141c3856901d2006405c8c431b3a004c064806101ba043c07782bb09722f1421e86a3141103be00981910a5210f41918ce701de14940da817d0252008a087c0131afe149c2c4858b054a38bc21e8ce705de104c077c4b904c503262b480e901de04c2061c0b9010201dc25f8d9d01720204008856901d21b146bf85270776004c07781d700ee00646218389051203240c9820901850326009828911ce030c27f807500c5030e5ff89510276018e420880b01861fe2008cc4306aa03d4031855d002102e62b580f517310206432801301020e1c049c0cd14710206506805d0d8a004c049807706aa365c5bd852701d20eec04084e5007e28c44f483d30171024e2628081802628e200cc05d1b3a1b14751835501ea01dc031825103ae2e6400c8c43034e0014040830b10ca1e540d683371959020600984fd0422024c00f8865096e1f6202ec02f021e03d4751402f805e0d54276805d053615d40408388805f15a407486c509da15ac621805d053615d400980ef005e075c0648388831b123c3a040c980ee21cc218807701921efa017c56b1afe14a4362805d0536310c00484ed00c200bc0ff8da482530bbc179402f853614a414782c3039600bc179802280bb04a41aa856901de01840748d9d0ad60aec009822700ba04ac0c682a316721d9c3df84b90f890176276812906aa15a406e80611b3a15ac1a783870576004c46b8b2b0cf210e40c686a3141a01740c7c4b914110636473897309722f12094cd9d0d8a004c031825103ae006c01c8d45025213f4103818f0d2606320c7c4ad057603d40c7830b12e5063610384ad0576063403b8193885e0d041f2418f80ee03d42008cfe825313b40948500831b01dc4b1841512be347c5e24179920625b443a808a805f00bc1b34125846208bc09241538d9e0242047c153011e00940a8814882a70a6c0a9808f02f2359c21e853505de106a0bcc29b02a6042c07580f30ada000422f8d6702f208dc09680bd143604820b6ce5b0241054e08580eb02a6086c07982a7004a15b452d8d2f0291054e07981bd011e042c000816d0106054c71384f106b2254451a416d821600040798137837a2cd2047c4ed0536023c0b6412b89da135a02ac251026d0096563829f0456) (ReplayFast.packedGroup 6 0xaec042801d191e1014657401d978a12e4473401b801a0d5a00cc4230711005e0008cb3196e01dc0088bc2801f15ac000400b801a0edc57483bb19d6002c000800f000e1b1c05180870b163a8c017856b086e04ac1038d7f02a6155c01080e5002e2ebc00c808503350066000856f1d4612e430681a9160e251a00bc0011d46217c06880170ece21640ab8820802f139442c86731099003e2b480008017000400d800b0ad60c241dd80390d9d002e00783bb0072002a007c00117e6109c2118017076a00f40248d7f0aae127a005c0010036011c2b58090800f004c000c007000204f400e4007803e0524000800b003a001c04380e1001e01f400f8019024205bc0a58143028200dc029853f017201c406c8b20803300740008b4508da009a007c01d00ba0002003c16f001e15bc000800b0186024c00c815d02be03e429f800680330e44000800b0186048429f80ea801f000400e81470016050c09080c300ba0e4429f81e900a500060118141001e014c00f800109ca00740a180dd0a7600940a5801902ee051c3128d810516021c070802b07e60eda015c01d003e00940a58019028e003c02980230282050c000853b09ca05dc3128d810516168c2f0803701ba00ac08d80a307e603ba015c0310002139400780530046050400f853b004a052c00c81770b4617e40a3801d028618946c0828b010e038417a802b006e1a4408b82851aba0482015c03306ed0096007801f004600dc029801d03a201c4015856f004a31242cf8a87152a0394077402b83a2003c029800109ca14ec2d185f900560252011c38701b9003e04b801d01ba003c0a0804d0242051c0bb800109ca357404580a3030a0fac151852d009d003e00780010a76139400e814301ba0fcc05d867301dd003e04b8023028e00c41558177000214ec27286251b0200740a1816701ba05641f980bb171603bc07a8121001e0d6c0934023812e05dc01880010a76051c27286251b0215e43168441003a109c0a1816701ba0fcc05d8b8b01de03d40118121009a030c642840b06b605ac0ce86910d5e031c082836a8063007c0a4402b80a6052c0388185003e0524000853b05ea010401b8025070a08740a74025803a15bc04380e100fa167c1db401f803a007c1f780c080470fcc1ca8d31016a167200fc01d004a01140c28191003e03cc050802b004610dc04380e10075008e3228022805710f4177401f803e011452d803100b605dc0908125132a053a00fc045004a0614028802b0062016c2ac801f0436157c079817714b60e1469e81bf0239007e0158045004a0644028805b0ab209e403d801f0a0a03ea028c01d004a01140c28001084e03cc049803100b601440908147119208c40df86190cfe020c2fa836f12e101460bb801d01fa03dc08c806701c10116015801d157e02ba018c02502dd00ae0128031003a13ac02f8789003a0174022805106e636cc298802b00de0eea028c01d05ea0c1c02c80be808b007402e84eb115202d4114846f00b23ae405f402381c2008a018c1810001009e04380e1010100760138031004a00740288093024201140448122808b048400e80510126009c022802504f204940328075013a02a40798001030a399a032c121003a01440498045004e09e40928177129a009401885931af609040bf818514ae116c05e405180e6009c012803100a2050c0a28af107a61984178861d0a1e04840a58ec1029d014600e8140808b009c012805103220194090805102fe25340188045004e009402884eb053238d45dc8d6680cb0484028817f004e009401882a1032213ac34a817702c20b6403c806502610146090814f00a2060c013805b804a052a028c051162200c403986b880a3007401880930116051a00ec0f300a2053c005801d004e01a402d815d071a185c000405b8016009c03480e7000101460a7800b003a009c034800102aa03cc5398387027d01160bb85790c3a023a013c12100a201140138145006225342b885a30bf6050c6d483d302810116022805b0162051a022c02700620514022805280a30514090800b004e00c4069861d019615c402840d3801600040698ba3029d034e00580270062032e0a38045012e014a013c149028a0484065805b016200c401384ed05ea0bf400084870d7a051a013c0cb00b602c401880d3004e00040168387006205e2013c05b0162002c01340b1853a02c2069c441012605dc17a80d3009a396a069c17f06e60612065c0310196051407181410242052c03980f10d72034c0c1815a81e3143c0a1814f00a60f4c1d340e381c60512065c145003205dc4a681210062032c2c9865b01fe03c4578816281ff00c407f8120819700644a681210062032c07fc0731c95032e0bb803101e225b42c9800b1af600041238187023102c62ba8ad9012d023e2bd80f1048d0226044808a810723240c1849080670d64041400f9b6e37b4725808b00660fcc118839f0ae2044453080cb01620e2c000800f020e34e401a81c310fd02161398a0c81030d940414019811e00240a481510031002604080088033050400c80850216000407984df02e203fc090401982920214029810b000203cc26f81710a760062047c0f3011e042c000829b026e0a4a05ec0bd021234fa07fc073160e04b2039c0730289017e2b78177010e017a07dc7bd02f6))) (q (ReplayFast.packedGroup 5 0x8740c180071d6a18643df8435072d00a601080070035008e00880030042007c003803f128e374430980590c3e008c0308529054e2e5401240218972000a00fc003003e001c484401f818a007c01180cc800301d4000401380160062006c00b141a035c4d1400b8026002c0108527001a0eda000c09d0001009e2738114800b0014080400195aa0002012c0051789008e6cb8000804335fc000401f8aaa000200dc0051315005e6228000802b0fec000401387ea0002001c01b003e000c3b38013002a08fa009c00100061d9c01088410026038453f40138002000c3b38021108229fc2938001004221042b08001004221041fa884d003621642168437003e1f843fc80b91a1a09f4405822f006a0432001c001003e0084420884d003621641fa800b0046028c07783b9086e10b4293852d0a6a004c2b58d97007e0644001801680470014410801b10b21fe400f87e102ae01fc74e828c803f00040108841003e1d9c253852d14fd007e002800110d2004c42f84df09da08e40108841109a1fe429f801b10b2208400f8a8f011a20e44734021909a006c42c838d07a6001c11c8e7910bd006e11c8387000e217c27287f900360084258884080430004003885f016e1fe4434845f1496202c117884d0aa6036a00ec3f90001006e000801b0042210417e83f91b26018a00dc76700360074420401b80020f4441c880b003615ac432401b909a006c07780a304722c1a010c0011072202c1f6884d0042028c077801b0ec62192010c00107da14fc5ba8b071af6012c0068b86803f021c00583d109750076272806c8033000400c8841002603344f2401980020fec4208001002615ac00c401b8ade010a00cc9e5097227a2008cd9d00010016000827f000a213400280111082000400c80051d6e007400d8013003d006e0118005003a006c330861d171a1d9a00cc00100460014008809b00363a8c1e880210031008e002880b1b5e000200fc00100363a8c1e8801e803323944ee40058002004c000809b1d6e006400e801b002200146d7805901d228343dc89df167e289a002c0011d6e007400882bd004600940c88e13159e0a7c02a822b191a315c5eb82d119de00a402b8004804b000400d81871d6e008c008830f1955008e0008eb7016d0086034801d0036004424d401f9b5238e40168760803b000406f82a102c22be200dc0011d6e0004009801b019a242200dc00104fe1fc45cc80ed0fe500665cc800080233a94000400b800235fc293800b000235fc294858b0cd2000400880190b0e38bc0438423000235fc2ab8ea30576004c0c8803f086e155400d859b003a32c40cd88e6803b) (q (ReplayFast.packedGroup 3 0x15bc04284e5019d002600380c9001e00741c44005801627a2001c0070006008400d4003800e000c0088009004600843df8001013203540024003801200843df8021145a002c01089e500060f4c5044003801600844f28011003e000c011853f00021d144a3856f013e08bc05680a7004a006473680ce804b06642a8838f0ade0e942df86570cb2118c2328d810c3e1a0408f812f15a2175c223842d00d500661b682c1141100260058019003e02ac00180230042001c00889470aa206640598025005228b400480a508c228f2014c00b0032001c05589a31411008e0018021000e22ec0108023000e007c0088029128e) (ReplayFast.packedGroup 2 0x12005c001800100120e1c5184001800a000400480070006005c51c40018012000c0008011002a003c4a540018012005c00180130a7a007c000800c800b004c1e883d3001e000c5064001800a000445e82fd004d000622080050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22969 : (runProg 6 (evenMask 217) (s22969,get4 s22969 0) p22969).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h46 h52 h63 h64 h76 h77 h84 h87 h90 h102 h104 h107 h116 h117 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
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
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s22969 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5092 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1126,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1126,Z1126⟩,⟨Z2306,Z6895,Z2306,Z2306⟩,Z3527⟩,⟨⟨(R u7 Z306 7),Z5215,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6030,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2608 u116 116),(R Z7293 u77 77),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3759⟩,⟨⟨(R u76 Z598 76),(R Z5401 u90 90),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1740,Z6328,Z1740,Z1740⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7737 u28 28),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,(R Z4267 u90 90)⟩,⟨⟨Z866,(R (R (R Z5624 u63 63) u107 107) u127 127),Z866,Z866⟩,⟨(R u7 Z1995 7),Z6606,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3204 126),(R Z4957 u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1205 u23 23) u56 56),(R Z5833 u117 117),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R u126 Z2384 126),Z6938,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3574⟩,⟨⟨(R Z436 u77 77),(R Z5283 u107 107),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R u126 Z1542 126),Z6112,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2656,Z7494,Z2656,Z2656⟩,Z3821⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5431,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1787,Z6408,Z1787,Z1787⟩,⟨(R u121 Z2953 121),Z7819,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4419 u63 63) u127 127)⟩,⟨⟨(R Z943 u23 23),(R (R Z5671 u63 63) u127 127),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2145,(R Z6715 u77 77),Z2145,Z2145⟩,Z3337,(R (R Z5020 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5865 u63 63) u117 117) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2454,(R Z7061 u77 77),Z2454,Z2454⟩,Z3620⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6190,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2680 52),Z7581,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3866⟩,⟨⟨(R u7 Z713 7),(R (R Z5493 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u52 Z1832 52),Z6472,(R u52 Z1832 52),(R u52 Z1832 52)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4679 u117 117)⟩,⟨⟨(R Z1044 u23 23),(R (R (R Z5704 u63 63) u117 117) u127 127),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2194,(R Z6796 u28 28),Z2194,Z2194⟩,Z3412,(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5183 u84 84) u117 117),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1372,Z5980,Z1372,Z1372⟩,⟨(R u57 Z2518 57),Z7193,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3715⟩,⟨⟨(R u76 Z582 76),(R (R Z5373 u90 90) u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u65 Z1689 65),(R Z6266 u77 77),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z7619,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,(R Z4139 u84 84)⟩,⟨⟨(R u76 Z796 76),(R Z5557 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1885,(R Z6536 u28 28),Z1885,Z1885⟩,(R (R Z3118 u116 116) u128 128),(R Z4915 u84 84)⟩,⟨⟨Z1095,(R Z5775 u117 117),Z1095,Z1095⟩,⟨Z2254,Z6856,Z2254,Z2254⟩,Z3456,(R (R (R Z5072 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5098 u84 84) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R Z2316 u46 46),(R Z6918 u77 77),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3534⟩,⟨⟨(R u7 Z336 7),(R (R Z5221 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1469 u30 30),Z6044,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2613,(R Z7299 u77 77),Z2613,Z2613⟩,Z3780⟩,⟨⟨Z620,(R (R (R Z5407 u63 63) u90 90) u127 127),Z620,Z620⟩,⟨Z1753,Z6350,Z1753,Z1753⟩,⟨(R u57 Z2941 57),(R Z7753 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4287 u90 90)⟩,⟨⟨Z882,(R (R Z5637 u63 63) u127 127),Z882,Z882⟩,⟨(R u104 (R (R (R Z2078 u72 72) u102 102) u103 103) 104),Z6618,(R u104 (R (R (R Z2078 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2078 u72 72) u102 102) u103 103) 104)⟩,(R u126 Z3208 126),(R (R Z4965 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5131 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u120 (R u87 Z1217 87) 120),(R Z5839 u117 117),(R u120 (R u87 Z1217 87) 120),(R u120 (R u87 Z1217 87) 120)⟩,⟨(R Z2396 u102 102),Z6955,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3594⟩,⟨⟨Z458,(R Z5288 u117 117),Z458,Z458⟩,⟨Z1554,(R Z6132 u28 28),Z1554,Z1554⟩,⟨(R Z2660 u116 116),(R Z7522 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3830⟩,⟨⟨Z692,(R (R Z5453 u63 63) u127 127),Z692,Z692⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),(R Z6412 u28 28),(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R u121 Z2957 121),Z7831,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4487⟩,⟨⟨Z971,(R (R Z5676 u107 107) u117 117),Z971,Z971⟩,⟨(R Z2161 u46 46),(R Z6732 u77 77),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3353,(R Z5027 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1341,Z5918,Z1341,Z1341⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z7072 u28 28),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3644⟩,⟨⟨Z519,(R Z5319 u90 90),Z519,Z519⟩,⟨Z1638,Z6224,Z1638,Z1638⟩,⟨(R (R u52 Z2689 52) u56 56),(R Z7590 u28 28),(R (R u52 Z2689 52) u56 56),(R (R u52 Z2689 52) u56 56)⟩,Z3875⟩,⟨⟨(R u7 Z720 7),Z5501,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u104 Z1845 104),(R Z6494 u28 28),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u57 Z3020 57),(R Z4715 u117 117)⟩,⟨⟨(R u87 Z1051 87),(R Z5755 u107 107),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2202,Z6809,Z2202,Z2202⟩,Z3424,(R (R (R Z5053 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1379,(R Z5992 u28 28),Z1379,Z1379⟩,⟨(R u57 Z2525 57),Z7223,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3729⟩,⟨⟨(R u76 Z586 76),(R Z5380 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1698 65),(R Z6284 u77 77),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z7633 u28 28),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R (R Z5565 u63 63) u127 127),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),(R Z6554 u28 28),(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,(R (R Z3123 u116 116) u128 128),(R Z4921 u90 90)⟩,⟨⟨(R Z1102 u30 30),(R (R Z5782 u63 63) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2266 u12 12),Z6878,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3471,(R (R Z5078 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5107 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨Z2323,(R Z6924 u77 77),Z2323,Z2323⟩,Z3550⟩,⟨⟨(R u7 Z342 7),(R Z5268 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1496 u77 77),Z6056,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u52 Z2622 52),(R (R Z7322 u28 28) u77 77),(R u52 Z2622 52),(R u52 Z2622 52)⟩,Z3799⟩,⟨⟨Z652,(R (R (R Z5417 u63 63) u90 90) u127 127),Z652,Z652⟩,⟨(R Z1760 u102 102),(R Z6363 u28 28),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z2945 57),Z7772,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4311 u63 63) u90 90) u127 127)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5649 u63 63) u117 117) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 Z2095 57),Z6644,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3319,(R Z4982 u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 Z1242 57),(R (R Z5846 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2423,Z6976,Z2423,Z2423⟩,Z3610⟩,⟨⟨(R Z462 u12 12),(R Z5294 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1578 u23 23) u63 63),Z6154,(R (R Z1578 u23 23) u63 63),(R (R Z1578 u23 23) u63 63)⟩,⟨(R Z2664 u116 116),Z7536,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3840⟩,⟨⟨(R Z699 u77 77),(R (R Z5472 u63 63) u127 127),(R Z699 u77 77),(R Z699 u77 77)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z6428,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,(R u121 Z2961 121),(R (R Z4585 u63 63) u127 127)⟩,⟨⟨(R u52 Z977 52),(R (R Z5686 u63 63) u127 127),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z2173,Z6757,Z2173,Z2173⟩,Z3373,(R (R Z5035 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5170 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1359,Z5958,Z1359,Z1359⟩,⟨(R u104 Z2489 104),Z7078,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3651⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1654 u128 128),(R Z6244 u77 77),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2732,(R Z7596 u28 28),Z2732,Z2732⟩,Z3879⟩,⟨⟨Z758,Z5509,Z758,Z758⟩,⟨(R u104 Z1855 104),Z6506,(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u57 Z3033 57),(R Z4904 u84 84)⟩,⟨⟨Z1076,Z5761,Z1076,Z1076⟩,⟨Z2242,Z6830,Z2242,Z2242⟩,Z3430,(R Z5061 u84 84)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R (R Z5199 u90 90) u107 107),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1389,Z6002,Z1389,Z1389⟩,⟨(R u121 Z2547 121),Z7241,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3737⟩,⟨⟨(R u76 Z590 76),(R (R Z5384 u90 90) u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u65 Z1704 65),Z6304,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2825,(R Z7693 u28 28),Z2825,Z2825⟩,Z4215⟩,⟨⟨(R u1 Z823 1),(R Z5577 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u38 Z1943 38),Z6572,(R u38 Z1943 38),(R u38 Z1943 38)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨Z1113,(R Z5789 u107 107),Z1113,Z1113⟩,⟨Z2282,Z6887,Z2282,Z2282⟩,Z3501,(R (R Z5082 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5117 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1177 87),(R (R Z5827 u63 63) u127 127),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2346 u77 77),Z6932,(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3568⟩,⟨⟨(R u1 Z398 1),(R (R Z5276 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1530 126),Z6080,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2632,Z7412,Z2632,Z2632⟩,Z3806⟩,⟨⟨Z663,Z5426,Z663,Z663⟩,⟨Z1765,Z6386,Z1765,Z1765⟩,⟨(R u121 Z2949 121),Z7783,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4375⟩,⟨⟨Z926,Z5666,Z926,Z926⟩,⟨(R u121 Z2126 121),Z6672,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3324,Z5000⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5151 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1276 121),(R (R Z5856 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),(R Z7055 u77 77),(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,Z3615⟩,⟨⟨(R u76 Z477 76),Z5301,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u87 Z1590 87),Z6178,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u52 Z2670 52),(R Z7568 u28 28),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3860⟩,⟨⟨(R Z703 u77 77),(R (R (R Z5480 u63 63) u107 107) u127 127),(R Z703 u77 77),(R Z703 u77 77)⟩,⟨Z1822,Z6448,Z1822,Z1822⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4647 u63 63) u127 127)⟩,⟨⟨(R u52 Z986 52),Z5696,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2185,Z6780,Z2185,Z2185⟩,Z3385,Z5042⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z5177 u63 63) u84 84) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1365 u28 28),Z5970,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2503 u128 128),Z7138,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3708⟩,⟨⟨(R u76 Z578 76),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1658 u128 128),(R (R Z6256 u28 28) u77 77),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2741,Z7604,Z2741,Z2741⟩,Z4115⟩,⟨⟨Z778,(R (R Z5520 u63 63) u127 127),Z778,Z778⟩,⟨Z1871,Z6522,Z1871,Z1871⟩,(R u121 Z3059 121),(R Z4909 u84 84)⟩,⟨⟨Z1082,Z5769,Z1082,Z1082⟩,⟨Z2247,(R Z6844 u28 28),Z2247,Z2247⟩,Z3446,(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z5206 u90 90),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u76 Z1426 76),Z6016,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u52 Z2576 52),Z7262,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3752⟩,⟨⟨(R u76 Z594 76),(R (R Z5393 u90 90) u117 117),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u38 Z1724 38),Z6316,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u120 (R u87 Z2858 87) 120),Z7715,(R u120 (R u87 Z2858 87) 120),(R u120 (R u87 Z2858 87) 120)⟩,(R Z4239 u117 117)⟩,⟨⟨(R u65 Z847 65),(R (R Z5597 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),Z6590,(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z4950 u90 90)⟩,⟨⟨Z1121,(R Z5796 u107 107),Z1121,Z1121⟩,⟨(R u76 Z2287 76),(R Z6891 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3517,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5095 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1128,(R Z5802 u107 107),Z1128,Z1128⟩,⟨Z2308,Z6897,Z2308,Z2308⟩,Z3530⟩,⟨⟨(R u7 Z315 7),Z5216,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1447,Z6032,Z1447,Z1447⟩,⟨(R Z2610 u116 116),(R Z7294 u77 77),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3762⟩,⟨⟨Z609,(R (R (R Z5402 u63 63) u90 90) u127 127),Z609,Z609⟩,⟨Z1741,Z6338,Z1741,Z1741⟩,⟨(R u57 Z2938 57),(R Z7738 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4275 u90 90)⟩,⟨⟨Z875,(R (R Z5631 u63 63) u127 127),Z875,Z875⟩,⟨(R u7 Z1996 7),Z6608,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3205 126),Z4960⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5128 u84 84),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1206 u23 23) u56 56),(R (R (R Z5834 u63 63) u117 117) u127 127),(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨(R u126 Z2386 126),Z6939,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3589⟩,⟨⟨Z440,(R (R (R Z5284 u63 63) u107 107) u127 127),Z440,Z440⟩,⟨(R u126 Z1546 126),Z6114,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2657,Z7498,Z2657,Z2657⟩,Z3823⟩,⟨⟨Z689,Z5447,Z689,Z689⟩,⟨Z1788,(R Z6409 u28 28),Z1788,Z1788⟩,⟨(R u121 Z2954 121),Z7820,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4431⟩,⟨⟨Z958,(R Z5673 u107 107),Z958,Z958⟩,⟨Z2151,Z6716,Z2151,Z2151⟩,Z3341,(R Z5021 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5158 u84 84) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5868 u63 63) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2461,(R Z7064 u77 77),Z2461,Z2461⟩,Z3632⟩,⟨⟨Z493,(R (R Z5312 u63 63) u127 127),Z493,Z493⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6194 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2681 52),Z7584,(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3868⟩,⟨⟨(R u7 Z714 7),Z5494,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1833,Z6480,Z1833,Z1833⟩,(R u126 (R u121 Z2996 121) 126),Z4687⟩,⟨⟨(R Z1046 u23 23),(R (R Z5707 u63 63) u127 127),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2196,Z6803,Z2196,Z2196⟩,Z3413,Z5049⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z5185 u84 84),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1373,Z5984,Z1373,Z1373⟩,⟨(R u57 Z2521 57),(R Z7217 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3716⟩,⟨⟨(R u76 Z583 76),(R Z5375 u90 90),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u65 Z1692 65),(R Z6268 u77 77),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2781 62),Z7622,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4167 u84 84)⟩,⟨⟨(R u76 Z797 76),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),(R Z6538 u28 28),(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,(R (R Z3119 u116 116) u128 128),(R (R Z4917 u84 84) u117 117)⟩,⟨⟨(R Z1097 u30 30),Z5777,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2256,Z6859,Z2256,Z2256⟩,Z3458,(R (R Z5073 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R Z5809 u107 107),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨(R Z2318 u46 46),(R Z6919 u77 77),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3545⟩,⟨⟨(R u7 Z337 7),(R Z5249 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1470 u30 30),Z6046,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u52 Z2617 52),(R Z7300 u77 77),(R u52 Z2617 52),(R u52 Z2617 52)⟩,Z3782⟩,⟨⟨Z621,(R (R (R Z5411 u63 63) u90 90) u127 127),Z621,Z621⟩,⟨Z1754,Z6352,Z1754,Z1754⟩,⟨(R u57 Z2942 57),(R Z7755 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4291 u90 90)⟩,⟨⟨Z897,(R (R Z5642 u63 63) u127 127),Z897,Z897⟩,⟨Z2083,Z6620,Z2083,Z2083⟩,(R u126 Z3209 126),(R Z4975 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5132 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u120 Z1223 120),Z5841,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2401,Z6960,Z2401,Z2401⟩,Z3595⟩,⟨⟨Z459,Z5290,Z459,Z459⟩,⟨Z1556,Z6134,Z1556,Z1556⟩,⟨(R Z2661 u116 116),(R Z7523 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3833⟩,⟨⟨Z693,Z5466,Z693,Z693⟩,⟨(R (R Z1814 u67 67) u103 103),Z6416,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,(R u121 Z2958 121),(R (R Z4511 u63 63) u127 127)⟩,⟨⟨Z973,(R Z5678 u107 107),Z973,Z973⟩,⟨(R Z2162 u46 46),Z6733,(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3355,(R (R (R Z5028 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨Z87,(R (R Z5163 u84 84) u107 107),Z87,Z87⟩,⟨Z1352,Z5930,Z1352,Z1352⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7073,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3645⟩,⟨⟨(R u76 Z522 76),(R Z5320 u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1643,Z6232,Z1643,Z1643⟩,⟨(R (R u52 Z2691 52) u56 56),(R Z7591 u28 28),(R (R u52 Z2691 52) u56 56),(R (R u52 Z2691 52) u56 56)⟩,Z3876⟩,⟨⟨(R u7 Z722 7),(R (R Z5502 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1846,Z6498,Z1846,Z1846⟩,(R u57 Z3021 57),(R (R (R Z4719 u63 63) u117 117) u127 127)⟩,⟨⟨Z1054,(R Z5756 u107 107),Z1054,Z1054⟩,⟨Z2207,Z6811,Z2207,Z2207⟩,Z3425,(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1381,Z5996,Z1381,Z1381⟩,⟨(R u121 Z2535 121),Z7224,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3732⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1700 65),(R Z6292 u77 77),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7654,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R Z4191 u90 90)⟩,⟨⟨Z811,Z5570,Z811,Z811⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z6558 u28 28),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,Z3124,Z4927⟩,⟨⟨Z1103,(R Z5784 u117 117),Z1103,Z1103⟩,⟨Z2279,Z6884,Z2279,Z2279⟩,Z3472,(R (R (R Z5079 u84 84) u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5111 u84 84) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u87 (R u71 Z1172 71) 87),Z5817,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2342,(R Z6925 u77 77),Z2342,Z2342⟩,Z3563⟩,⟨⟨Z387,Z5270,Z387,Z387⟩,⟨(R Z1497 u77 77),(R Z6062 u28 28),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R u52 Z2623 52),(R Z7367 u77 77),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3800⟩,⟨⟨Z653,Z5423,Z653,Z653⟩,⟨Z1762,Z6368,Z1762,Z1762⟩,⟨(R u57 Z2946 57),Z7778,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4319⟩,⟨⟨(R Z913 u84 84),(R (R Z5652 u63 63) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 Z2115 121),Z6650,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3321,(R Z4987 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5148 u84 84) u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 Z1248 57),(R Z5848 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2425 u63 63),(R Z6982 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3611⟩,⟨⟨(R u76 Z467 76),Z5296,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1579 u23 23) u63 63),(R Z6172 u77 77),(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨Z2665,Z7549,Z2665,Z2665⟩,Z3854⟩,⟨⟨(R Z700 u77 77),(R Z5473 u107 107),(R Z700 u77 77),(R Z700 u77 77)⟩,⟨Z1818,Z6434,Z1818,Z1818⟩,(R u121 Z2962 121),(R (R Z4587 u63 63) u127 127)⟩,⟨⟨(R u52 Z980 52),Z5688,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z2177,(R Z6764 u77 77),Z2177,Z2177⟩,Z3375,Z5036⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1360,Z5962,Z1360,Z1360⟩,⟨(R u104 Z2491 104),Z7096,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3675⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1655 u128 128),(R Z6248 u77 77),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2735,Z7598,Z2735,Z2735⟩,Z3881⟩,⟨⟨Z762,(R Z5512 u107 107),Z762,Z762⟩,⟨(R u104 Z1857 104),Z6508,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u57 Z3034 57),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨Z1077,Z5766,Z1077,Z1077⟩,⟨Z2243,Z6832,Z2243,Z2243⟩,Z3441,(R Z5063 u84 84)⟩⟩,⟨⟨⟨Z268,(R Z5200 u90 90),Z268,Z268⟩,⟨Z1390,Z6004,Z1390,Z1390⟩,⟨(R u121 Z2548 121),Z7245,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3738⟩,⟨⟨(R u76 Z591 76),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1706,Z6306,Z1706,Z1706⟩,⟨(R (R Z2848 u23 23) u56 56),Z7698,(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,(R Z4219 u107 107)⟩,⟨⟨(R u65 Z840 65),(R (R Z5580 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),Z6576,(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4937 u90 90)⟩,⟨⟨Z1114,(R (R Z5792 u107 107) u117 117),Z1114,Z1114⟩,⟨(R u76 Z2283 76),Z6888,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3503,(R (R Z5083 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5118 u84 84) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1182,(R Z5828 u117 117),Z1182,Z1182⟩,⟨(R Z2347 u77 77),Z6933,(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3569⟩,⟨⟨(R u65 Z415 65),(R Z5277 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1535 126),Z6087,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2651,(R Z7413 u28 28),Z2651,Z2651⟩,Z3808⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5427 u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1771,Z6392,Z1771,Z1771⟩,⟨(R u121 Z2950 121),Z7791,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4383⟩,⟨⟨(R Z938 u23 23),Z5667,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u121 Z2128 121),Z6690,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3326,Z5014⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5152 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1277 121),(R Z5858 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R Z7058 u28 28) u77 77),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,Z3616⟩,⟨⟨(R u76 Z479 76),(R (R Z5302 u63 63) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1602 u79 79) u127 127),Z6182,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R u52 Z2674 52),Z7572,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3861⟩,⟨⟨Z704,(R (R Z5487 u63 63) u127 127),Z704,Z704⟩,⟨(R u52 Z1826 52),Z6452,(R u52 Z1826 52),(R u52 Z1826 52)⟩,(R u62 (R u57 Z2970 57) 62),Z4649⟩,⟨⟨(R u52 Z989 52),(R (R Z5697 u63 63) u127 127),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z2186,Z6782,Z2186,Z2186⟩,Z3386,(R Z5043 u117 117)⟩⟩,⟨⟨⟨Z164,(R (R Z5179 u84 84) u117 117),Z164,Z164⟩,⟨Z1368,Z5972,Z1368,Z1368⟩,⟨Z2507,(R Z7173 u77 77),Z2507,Z2507⟩,Z3710⟩,⟨⟨(R u76 Z579 76),(R Z5357 u90 90),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u1 Z1663 1),(R Z6260 u77 77),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2744,Z7612,Z2744,Z2744⟩,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R Z779 u12 12),(R (R Z5531 u63 63) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u38 Z1873 38),Z6524,(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R (R Z3069 u107 107) u127 127),(R (R Z4912 u84 84) u107 107)⟩,⟨⟨Z1088,Z5772,Z1088,Z1088⟩,⟨Z2248,Z6849,Z2248,Z2248⟩,Z3447,(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z5207 u63 63) u90 90) u127 127),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1427,Z6018,Z1427,Z1427⟩,⟨Z2585,Z7272,Z2585,Z2585⟩,Z3754⟩,⟨⟨(R u76 Z595 76),(R Z5395 u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1726,Z6318,Z1726,Z1726⟩,⟨(R u120 (R u104 Z2907 104) 120),Z7719,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,Z4247⟩,⟨⟨(R u65 Z854 65),(R Z5613 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1990 7),Z6592,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3197 126),Z4952⟩,⟨⟨Z1123,(R Z5797 u107 107),Z1123,Z1123⟩,⟨(R u76 Z2288 76),Z6892,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3519,(R Z5088 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5096 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R (R Z5803 u107 107) u117 117),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2310,Z6898,Z2310,Z2310⟩,Z3531⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z5218 u117 117),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1459,(R Z6040 u77 77),Z1459,Z1459⟩,⟨Z2611,(R (R Z7297 u28 28) u77 77),Z2611,Z2611⟩,Z3763⟩,⟨⟨Z615,(R (R Z5404 u90 90) u117 117),Z615,Z615⟩,⟨Z1746,Z6340,Z1746,Z1746⟩,⟨(R u57 Z2939 57),(R Z7748 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨Z877,Z5632,Z877,Z877⟩,⟨(R u7 Z1997 7),Z6614,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3206 126),(R Z4962 u117 117)⟩⟩,⟨⟨⟨Z35,(R (R Z5129 u84 84) u107 107),Z35,Z35⟩,⟨(R (R Z1207 u23 23) u56 56),(R (R Z5837 u63 63) u127 127),(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨(R u126 Z2390 126),Z6942,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3591⟩,⟨⟨Z447,Z5285,Z447,Z447⟩,⟨(R Z1547 u90 90),Z6126,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2658,(R Z7502 u28 28),Z2658,Z2658⟩,Z3824⟩,⟨⟨Z690,Z5448,Z690,Z690⟩,⟨Z1789,(R Z6410 u28 28),Z1789,Z1789⟩,⟨(R u121 Z2955 121),Z7822,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R u87 Z961 87),(R Z5674 u107 107),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R Z2157 u46 46),Z6718,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3351,(R Z5022 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5159 u84 84) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1312 u28 28),(R (R (R Z5871 u63 63) u117 117) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z7068,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3633⟩,⟨⟨(R Z514 u12 12),(R Z5317 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6206,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2682 52),(R Z7588 u28 28),(R u52 Z2682 52),(R u52 Z2682 52)⟩,Z3873⟩,⟨⟨(R u7 Z716 7),(R Z5495 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u52 Z1834 52),Z6484,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4689 u63 63) u127 127)⟩,⟨⟨(R Z1047 u23 23),(R Z5753 u107 107),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2198,Z6807,Z2198,Z2198⟩,Z3415,(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1375,Z5988,Z1375,Z1375⟩,⟨(R u57 Z2522 57),Z7218,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3719⟩,⟨⟨(R u76 Z584 76),(R Z5376 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u65 Z1694 65),(R Z6272 u77 77),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7627,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,(R Z4183 u84 84)⟩,⟨⟨Z800,Z5561,Z800,Z800⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R Z6542 u28 28),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,(R Z3120 u128 128),(R Z4919 u84 84)⟩,⟨⟨(R Z1098 u30 30),(R (R Z5778 u63 63) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2259,Z6865,Z2259,Z2259⟩,Z3469,(R (R Z5075 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5103 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R Z2319 u46 46),(R (R Z6922 u28 28) u77 77),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3546⟩,⟨⟨(R u7 Z339 7),Z5252,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1472 u30 30),Z6047,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u52 Z2619 52),(R Z7303 u77 77),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3783⟩,⟨⟨Z623,(R (R Z5413 u90 90) u117 117),Z623,Z623⟩,⟨Z1758,Z6358,Z1758,Z1758⟩,⟨(R u57 Z2943 57),(R Z7763 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4299 u90 90) u117 117)⟩,⟨⟨Z909,(R (R Z5646 u63 63) u127 127),Z909,Z909⟩,⟨(R u57 Z2086 57),Z6632,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u126 Z3210 126) u128 128),Z4977⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5134 u84 84) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1235,(R (R Z5842 u63 63) u127 127),Z1235,Z1235⟩,⟨Z2402,(R Z6961 u28 28),Z2402,Z2402⟩,Z3596⟩,⟨⟨Z460,(R (R Z5291 u63 63) u127 127),Z460,Z460⟩,⟨(R Z1574 u23 23),Z6138,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R Z2662 u116 116),(R Z7524 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3835⟩,⟨⟨Z695,Z5467,Z695,Z695⟩,⟨(R (R Z1815 u67 67) u107 107),Z6422,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u121 Z2959 121),(R Z4555 u107 107)⟩,⟨⟨(R u52 Z974 52),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2164,Z6735,Z2164,Z2164⟩,Z3357,(R Z5032 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1353,Z5942,Z1353,Z1353⟩,⟨(R u104 Z2482 104),Z7074,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3647⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R Z5321 u90 90),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨Z1644,(R Z6236 u77 77),Z1644,Z1644⟩,⟨Z2723,(R Z7593 u28 28),Z2723,Z2723⟩,Z3877⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u104 Z1849 104),Z6500,(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R u57 Z3022 57),(R (R Z4729 u63 63) u127 127)⟩,⟨⟨(R u87 Z1060 87),(R Z5759 u107 107),(R u87 Z1060 87),(R u87 Z1060 87)⟩,⟨Z2210,Z6815,Z2210,Z2210⟩,Z3427,(R (R Z5057 u84 84) u90 90)⟩⟩,⟨⟨⟨Z247,(R Z5193 u90 90),Z247,Z247⟩,⟨Z1384,Z5998,Z1384,Z1384⟩,⟨(R u121 Z2541 121),Z7232,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3733⟩,⟨⟨(R u76 Z588 76),(R (R Z5382 u90 90) u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1701 65),Z6294,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7688 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z4195⟩,⟨⟨(R u1 Z814 1),(R (R Z5571 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u38 Z1930 38),(R Z6560 u28 28),(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R u62 (R u57 Z3129 57) 62),Z4931⟩,⟨⟨Z1105,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1105,Z1105⟩,⟨Z2280,(R Z6885 u77 77),Z2280,Z2280⟩,Z3498,(R (R Z5080 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5113 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R Z5819 u117 117),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R Z2344 u77 77),(R Z6926 u77 77),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3564⟩,⟨⟨(R u1 Z389 1),(R Z5273 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1498 u77 77),(R Z6063 u28 28),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2626,(R Z7379 u77 77),Z2626,Z2626⟩,Z3801⟩,⟨⟨Z654,Z5424,Z654,Z654⟩,⟨(R Z1763 u102 102),Z6374,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u57 Z2947 57),Z7779,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4331⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5663 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 Z2117 121),Z6652,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3322,(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5149 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 Z1254 57),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2427 u63 63),(R Z6992 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3613⟩,⟨⟨(R u76 Z470 76),(R (R Z5297 u63 63) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1580,Z6174,Z1580,Z1580⟩,⟨(R u52 Z2668 52),Z7554,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3858⟩,⟨⟨(R Z701 u77 77),(R Z5474 u107 107),(R Z701 u77 77),(R Z701 u77 77)⟩,⟨Z1820,Z6440,Z1820,Z1820⟩,(R u121 Z2963 121),(R Z4595 u107 107)⟩,⟨⟨Z982,Z5691,Z982,Z982⟩,⟨Z2180,(R Z6775 u77 77),Z2180,Z2180⟩,Z3382,Z5040⟩⟩,⟨⟨⟨Z141,(R Z5172 u84 84),Z141,Z141⟩,⟨(R Z1363 u28 28),Z5964,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u104 Z2495 104),(R Z7097 u28 28),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3677⟩,⟨⟨(R u76 Z576 76),(R Z5346 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1656 u128 128),(R Z6252 u77 77),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2738,Z7601,Z2738,Z2738⟩,Z4071⟩,⟨⟨Z768,Z5513,Z768,Z768⟩,⟨(R u104 Z1862 104),Z6512,(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u121 Z3046 121),(R Z4906 u84 84)⟩,⟨⟨Z1079,(R (R Z5767 u63 63) u127 127),Z1079,Z1079⟩,⟨Z2244,(R Z6839 u28 28),Z2244,Z2244⟩,Z3443,(R (R Z5064 u84 84) u107 107)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5201 u90 90),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1391,Z6008,Z1391,Z1391⟩,⟨Z2560,Z7258,Z2560,Z2560⟩,Z3739⟩,⟨⟨(R u76 Z592 76),(R (R Z5388 u90 90) u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1712,(R Z6310 u28 28),Z1712,Z1712⟩,⟨(R (R (R Z2849 u23 23) u56 56) u63 63),Z7701,(R (R (R Z2849 u23 23) u56 56) u63 63),(R (R (R Z2849 u23 23) u56 56) u63 63)⟩,Z4227⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),Z6580,(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,(R u126 (R u121 Z3157 121) 126),(R Z4946 u90 90)⟩,⟨⟨Z1118,(R Z5794 u107 107),Z1118,Z1118⟩,⟨(R u76 Z2284 76),Z6889,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3505,(R (R (R Z5084 u84 84) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5119 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1193,Z5830,Z1193,Z1193⟩,⟨(R u126 Z2377 126),(R Z6936 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3570⟩,⟨⟨(R u65 Z427 65),(R Z5278 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1536 126),Z6092,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2652,Z7490,Z2652,Z2652⟩,Z3809⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5429,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1773,Z6400,Z1773,Z1773⟩,⟨(R u121 Z2951 121),Z7797,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4387 u107 107)⟩,⟨⟨(R Z940 u23 23),(R Z5668 u117 117),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z2131 u107 107),Z6708,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3331,(R Z5017 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5153 u84 84) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R Z7059 u77 77),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127)⟩,Z3618⟩,⟨⟨(R u76 Z481 76),(R (R Z5306 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1606,Z6186,Z1606,Z1606⟩,⟨(R u52 Z2675 52),(R Z7578 u28 28),(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3863⟩,⟨⟨(R u7 Z707 7),Z5488,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1827,Z6460,Z1827,Z1827⟩,(R u62 (R u57 Z2971 57) 62),Z4651⟩,⟨⟨Z1023,(R (R Z5701 u63 63) u127 127),Z1023,Z1023⟩,⟨Z2187,Z6793,Z2187,Z2187⟩,Z3388,Z5045⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z5181 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1369,Z5974,Z1369,Z1369⟩,⟨(R u57 Z2509 57),(R Z7179 u77 77),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3712⟩,⟨⟨(R u76 Z580 76),(R Z5361 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u1 Z1666 1),(R Z6262 u77 77),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2772,Z7614,Z2772,Z2772⟩,(R Z4123 u84 84)⟩,⟨⟨(R Z780 u12 12),Z5549,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u38 Z1877 38),Z6532,(R u38 Z1877 38),(R u38 Z1877 38)⟩,Z3071,(R Z4913 u84 84)⟩,⟨⟨Z1089,(R (R Z5773 u63 63) u127 127),Z1089,Z1089⟩,⟨Z2250,Z6852,Z2250,Z2250⟩,Z3451,(R (R Z5069 u84 84) u117 117)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z5210,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u76 Z1430 76),Z6020,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2596,Z7277,Z2596,Z2596⟩,Z3756⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u38 Z1729 38),Z6322,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z7733 u28 28),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨Z859,(R (R Z5616 u63 63) u127 127),Z859,Z859⟩,⟨(R u7 Z1992 7),Z6600,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3198 126),Z4954⟩,⟨⟨Z1124,(R (R Z5798 u107 107) u117 117),Z1124,Z1124⟩,⟨(R Z2289 u107 107),Z6893,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3524,(R Z5089 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5097 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z5805 u107 107),(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2313,Z6900,Z2313,Z2313⟩,Z3533⟩,⟨⟨(R u7 Z335 7),Z5220,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1461,Z6043,Z1461,Z1461⟩,⟨(R Z2612 u116 116),(R Z7298 u77 77),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3778⟩,⟨⟨Z618,(R Z5406 u90 90),Z618,Z618⟩,⟨Z1752,Z6348,Z1752,Z1752⟩,⟨(R u57 Z2940 57),(R Z7750 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4283 u90 90)⟩,⟨⟨Z879,Z5636,Z879,Z879⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6615,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,(R u126 Z3207 126),Z4964⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5130 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u120 (R u87 Z1212 87) 120),Z5838,(R u120 (R u87 Z1212 87) 120),(R u120 (R u87 Z1212 87) 120)⟩,⟨(R u126 Z2393 126),(R Z6949 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3593⟩,⟨⟨Z450,Z5287,Z450,Z450⟩,⟨Z1553,(R Z6130 u28 28),Z1553,Z1553⟩,⟨Z2659,(R Z7512 u28 28),Z2659,Z2659⟩,Z3825⟩,⟨⟨Z691,Z5452,Z691,Z691⟩,⟨Z1791,(R Z6411 u28 28),Z1791,Z1791⟩,⟨(R u121 Z2956 121),Z7829,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4473⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5675 u107 107),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z2159 u46 46),Z6720,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3352,(R (R Z5025 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5160 u84 84) u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5890 u77 77),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7069,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3642⟩,⟨⟨(R Z515 u12 12),(R (R Z5318 u90 90) u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1634,Z6212,Z1634,Z1634⟩,⟨(R u52 Z2686 52),(R Z7589 u28 28),(R u52 Z2686 52),(R u52 Z2686 52)⟩,Z3874⟩,⟨⟨(R u7 Z719 7),(R (R Z5498 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u52 Z1838 52),Z6492,(R u52 Z1838 52),(R u52 Z1838 52)⟩,Z3018,(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R Z1049 u23 23),(R Z5754 u107 107),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2200,(R Z6808 u28 28),Z2200,Z2200⟩,Z3422,(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5188 u84 84) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1377,(R Z5990 u28 28),Z1377,Z1377⟩,⟨(R u57 Z2524 57),Z7220,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3722⟩,⟨⟨(R u76 Z585 76),(R (R Z5378 u90 90) u117 117),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u65 Z1695 65),(R Z6280 u77 77),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2790 62),Z7631,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R (R Z4185 u63 63) u84 84) u127 127)⟩,⟨⟨(R u76 Z803 76),(R Z5562 u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R Z6548 u28 28),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,(R Z3121 u116 116),(R (R (R Z4920 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z1101 u30 30),Z5781,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2264 u12 12),Z6870,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3470,(R (R Z5076 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5105 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R Z2320 u46 46),(R Z6923 u77 77),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3547⟩,⟨⟨(R u7 Z340 7),(R Z5254 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1495,Z6052,Z1495,Z1495⟩,⟨(R u52 Z2620 52),(R Z7311 u77 77),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3794⟩,⟨⟨Z625,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z625,Z625⟩,⟨(R Z1759 u102 102),(R Z6362 u28 28),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z2944 57),Z7769,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4307 u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5648 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2089 57),Z6638,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3318,(R (R Z4978 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5136 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1239 57),Z5845,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2403,(R Z6972 u28 28),Z2403,Z2403⟩,Z3609⟩,⟨⟨(R Z461 u12 12),Z5292,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1577 u23 23) u63 63),Z6142,(R (R Z1577 u23 23) u63 63),(R (R Z1577 u23 23) u63 63)⟩,⟨(R Z2663 u116 116),Z7533,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3837⟩,⟨⟨Z696,(R Z5469 u117 117),Z696,Z696⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),Z6424,(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,(R u121 Z2960 121),Z4583⟩,⟨⟨Z976,Z5685,Z976,Z976⟩,⟨Z2171,Z6737,Z2171,Z2171⟩,Z3359,Z5034⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5168 u84 84) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1358,Z5956,Z1358,Z1358⟩,⟨(R u104 Z2485 104),Z7075,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3649⟩,⟨⟨(R u76 Z573 76),(R (R Z5323 u90 90) u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1646,(R Z6240 u77 77),Z1646,Z1646⟩,⟨Z2729,(R Z7594 u28 28),Z2729,Z2729⟩,Z3878⟩,⟨⟨(R u7 Z725 7),(R (R Z5508 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u104 Z1851 104),Z6502,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u57 Z3032 57),(R (R Z4731 u63 63) u127 127)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R (R (R Z5760 u63 63) u107 107) u127 127),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2213,(R Z6829 u28 28),Z2213,Z2213⟩,Z3428,(R Z5058 u84 84)⟩⟩,⟨⟨⟨(R u38 Z262 38),(R Z5198 u90 90),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1387,Z6000,Z1387,Z1387⟩,⟨(R u121 Z2542 121),Z7239,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3735⟩,⟨⟨(R u76 Z589 76),(R (R Z5383 u90 90) u107 107),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u65 Z1703 65),Z6300,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2816 126),(R Z7689 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4203⟩,⟨⟨(R u1 Z817 1),(R (R Z5576 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u38 Z1931 38),Z6570,(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R u62 (R u57 Z3130 57) 62),Z4935⟩,⟨⟨Z1108,(R (R Z5788 u63 63) u127 127),Z1108,Z1108⟩,⟨(R u76 Z2281 76),Z6886,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3500,(R (R Z5081 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R Z5822 u63 63) u127 127),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R Z2345 u77 77),(R Z6928 u77 77),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3566⟩,⟨⟨(R u1 Z392 1),Z5275,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1499 u77 77),Z6068,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨Z2631,Z7398,Z2631,Z2631⟩,Z3805⟩,⟨⟨Z657,Z5425,Z657,Z657⟩,⟨(R Z1764 u102 102),Z6378,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u57 Z2948 57),Z7781,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4343⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5665,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2119 121),Z6664,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3323,Z4997⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5150 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1274 121),(R (R Z5852 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),(R Z7054 u77 77),(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,Z3614⟩,⟨⟨Z473,(R Z5299 u117 117),Z473,Z473⟩,⟨(R u87 Z1584 87),Z6176,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R u52 Z2669 52),Z7561,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3859⟩,⟨⟨(R Z702 u77 77),(R Z5479 u107 107),(R Z702 u77 77),(R Z702 u77 77)⟩,⟨(R u52 Z1821 52),Z6446,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u121 Z2964 121),(R (R (R Z4619 u63 63) u107 107) u127 127)⟩,⟨⟨(R u52 Z983 52),(R (R Z5692 u63 63) u127 127),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z2183,Z6779,Z2183,Z2183⟩,Z3384,(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5176 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1364 u28 28),(R Z5968 u77 77),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u104 Z2498 104),(R Z7129 u28 28),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3707⟩,⟨⟨(R u76 Z577 76),(R (R Z5348 u90 90) u117 117),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1657 u128 128),(R (R Z6254 u28 28) u77 77),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2740,Z7602,Z2740,Z2740⟩,Z4095⟩,⟨⟨Z774,(R Z5517 u117 117),Z774,Z774⟩,⟨(R Z1868 u116 116),Z6518,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u121 Z3048 121),(R Z4907 u84 84)⟩,⟨⟨Z1080,Z5768,Z1080,Z1080⟩,⟨Z2245,(R Z6840 u28 28),Z2245,Z2245⟩,Z3445,(R Z5065 u84 84)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z5204 u90 90) u117 117),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1393,Z6014,Z1393,Z1393⟩,⟨(R u52 Z2572 52),Z7261,(R u52 Z2572 52),(R u52 Z2572 52)⟩,Z3741⟩,⟨⟨(R u76 Z593 76),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u38 Z1723 38),Z6314,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R (R (R Z2850 u23 23) u56 56) u63 63),Z7714,(R (R (R Z2850 u23 23) u56 56) u63 63),(R (R (R Z2850 u23 23) u56 56) u63 63)⟩,Z4231⟩,⟨⟨(R u65 Z845 65),(R (R Z5586 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u38 Z1949 38) u46 46),Z6586,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,(R u62 Z3181 62),(R (R Z4948 u90 90) u117 117)⟩,⟨⟨Z1119,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1119,Z1119⟩,⟨(R u76 Z2286 76),Z6890,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3506,(R (R Z5086 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5123 u84 84) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1194,(R (R Z5831 u63 63) u127 127),Z1194,Z1194⟩,⟨(R u126 Z2380 126),Z6937,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3572⟩,⟨⟨(R u65 Z428 65),(R (R Z5281 u107 107) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1541 126),(R Z6108 u77 77),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2655,(R Z7491 u28 28),Z2655,Z2655⟩,Z3818⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5430 u63 63) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1782,Z6404,Z1782,Z1782⟩,⟨(R u121 Z2952 121),Z7799,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4415⟩,⟨⟨(R Z942 u23 23),Z5670,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z2136,Z6713,Z2136,Z2136⟩,Z3333,Z5019⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5155 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1280 121),(R (R Z5862 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),(R Z7060 u77 77),(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127)⟩,Z3619⟩,⟨⟨Z484,(R Z5308 u117 117),Z484,Z484⟩,⟨Z1614,Z6188,Z1614,Z1614⟩,⟨(R u52 Z2676 52),Z7579,(R u52 Z2676 52),(R u52 Z2676 52)⟩,Z3864⟩,⟨⟨(R u7 Z710 7),Z5492,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u52 Z1828 52),Z6468,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4671 u63 63) u127 127)⟩,⟨⟨Z1032,(R Z5703 u117 117),Z1032,Z1032⟩,⟨Z2188,Z6795,Z2188,Z2188⟩,Z3390,(R (R Z5046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z5182 u63 63) u84 84) u127 127),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1370,Z5976,Z1370,Z1370⟩,⟨(R u57 Z2512 57),(R Z7185 u77 77),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3713⟩,⟨⟨(R u76 Z581 76),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u1 Z1672 1),(R Z6264 u77 77),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2777 62),Z7615,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R Z4125 u84 84) u90 90)⟩,⟨⟨(R Z783 u12 12),(R (R Z5550 u63 63) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u38 Z1879 38),(R Z6534 u28 28),(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R (R Z3094 u28 28) u64 64),(R Z4914 u84 84)⟩,⟨⟨Z1092,Z5774,Z1092,Z1092⟩,⟨Z2253,Z6853,Z2253,Z2253⟩,Z3454,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5213 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u76 Z1439 76),Z6028,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2607 u116 116),Z7289,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3758⟩,⟨⟨(R u76 Z597 76),(R Z5397 u90 90),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1736,Z6326,Z1736,Z1736⟩,⟨(R u120 (R u104 Z2920 104) 120),(R Z7734 u28 28),(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,(R Z4263 u90 90)⟩,⟨⟨Z864,(R (R Z5621 u107 107) u117 117),Z864,Z864⟩,⟨(R u7 Z1993 7),Z6602,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3199 126),Z4956⟩,⟨⟨Z1125,(R Z5800 u107 107),Z1125,Z1125⟩,⟨Z2295,Z6894,Z2295,Z2295⟩,Z3525,(R Z5090 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22969 ok22969)
