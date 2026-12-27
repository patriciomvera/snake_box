import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s14871 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 909818389160312868) (lf 90117) (lf 90117)) (lf 3959873587) (lf 2040055) (lf 704564)) (node (lf 1433759) (lf 106115691421881) (lf 3162407) (lf 105557411659816)) (node (lf 8043618172539877081226) (lf 14698569875) (lf 3285391) (lf 102261292892218)) (node (lf 88859811120685952352403462) (lf 135805726957799) (lf 123154362794028) (lf 1044931879700398088))) (node (node (node (lf 89070240874630) (lf 7453277330577507614758) (lf 89070240874630) (lf 89070240874630)) (lf 105015777091751) (lf 1007723) (lf 123158187999296)) (node (lf 11879456905) (lf 98531217821735768159698950) (lf 3309873) (lf 123151745384488)) (node (lf 2214846487) (lf 51133398212635) (lf 3187075) (lf 96765278027812)) (node (lf 129205167055019) (lf 16712016103) (lf 1008908580172857402) (lf 7453151215494289850380))) (node (node (node (lf 9740061023700435124228) (lf 127557308973136) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11585104751532957909018) (lf 3187075) (lf 85764860084252)) (node (lf 14161240211) (lf 99740291233317385788735498) (lf 3440961) (lf 100062269456428)) (node (lf 53330676293661) (lf 1843419) (lf 1138732) (lf 675614713312362504)) (node (lf 4228259887) (lf 13503516619794991923246) (lf 1035947767908483083) (lf 5903633724897170210836))) (node (node (lf 647185) (lf 11732412989545260630046) (lf 3227925) (lf 837755299309240348)) (node (lf 100066162565254) (lf 1712335) (lf 3227993) (lf 102261292744756)) (node (lf 2617548835) (lf 1153045214162190496) (lf 16644104312) (lf 765686706262540296)) (node (lf 16040452263) (lf 811059) (lf 622632) (lf 765696601867190298)))) (node (node (node (node (lf 155659) (lf 972870983906312228) (lf 155659) (lf 155659)) (lf 12550824099) (lf 2023607) (lf 15435874356)) (node (lf 1187857) (lf 106115557171377) (lf 3309863) (lf 123151745187880)) (node (lf 15944730714125) (lf 48934106488855) (lf 3457393) (lf 119853479051340)) (node (lf 1035927981061849222) (lf 128108608413863) (lf 100064886702132) (lf 7969930263337716285448))) (node (node (node (lf 1409392645) (lf 127555698212902) (lf 1409392645) (lf 1409392645)) (lf 135802102669463) (lf 1941693) (lf 16643981388)) (node (lf 14027202705) (lf 1908935) (lf 3473717) (lf 119853479051304)) (node (lf 4228112407) (lf 104576584816600607743361050) (lf 3416479) (lf 15570763899)) (node (lf 8633913991695749628042) (lf 131407546245323) (lf 1053944576715079738) (lf 8781316788803793485836))) (node (node (lf 221195) (lf 855787295844221082) (lf 3482023) (lf 85768618180636)) (node (lf 10537312403) (lf 1495245659191222346) (lf 3162439) (lf 981890277923356716)) (node (lf 106113677910173) (lf 1794207) (lf 12214951990) (lf 7969669054559328321544)) (node (lf 7449468971) (lf 16040911023) (lf 1035951066443415563) (lf 828747003898052630))) (node (node (lf 81605370723245044590002182) (lf 12953575611) (lf 3277079) (lf 3490021416)) (node (lf 50031738740763) (lf 16040714443) (lf 3473755) (lf 123151745384500)) (node (lf 15235080355) (lf 15772475619) (lf 85771235721244) (lf 909801896485879816)) (node (lf 3288703017) (lf 2023603) (lf 16643981352) (lf 7969741122048971030554)))) (node (node (node (node (lf 548883) (lf 891809487940616228) (lf 548883) (lf 548883)) (lf 1499191) (lf 206716307161204) (lf 12482871354)) (node (lf 5435957257) (lf 9445602264933595545776) (lf 3522857) (lf 1008906378532012072)) (node (lf 10478164982626875768844) (lf 1549304248956297302) (lf 3252619) (lf 1117012562409193562)) (node (lf 22542605918217) (lf 135805726941351) (lf 9328951348) (lf 5903624713299868942348))) (node (node (node (lf 581639) (lf 1044931881982099498) (lf 581639) (lf 581639)) (lf 9076653868811560468630) (lf 1958079) (lf 16643981398)) (node (lf 1812111379) (lf 1712265) (lf 3440955) (lf 100059182432300)) (node (lf 1319071) (lf 14698504347) (lf 3539325) (lf 6272523563778688778248)) (node (lf 26941055082509) (lf 131407411962027) (lf 119856096297036) (lf 972854491231846412))) (node (node (lf 1269899) (lf 12953559227) (lf 3293449) (lf 85768618213404)) (node (lf 10256632915856606773254) (lf 5436465227) (lf 3293511) (lf 6711509036)) (node (lf 123708011454609) (lf 53332555800609) (lf 1105996) (lf 828747002958528520)) (node (lf 11879702699) (lf 24696963120) (lf 10469408796) (lf 747680004066017302))) (node (node (lf 1433745) (lf 12819325111) (lf 3277083) (lf 5100634152)) (node (lf 102815008792731) (lf 1712209) (lf 3473761) (lf 1035947767908483124)) (node (lf 55528357437477) (lf 1603345245797105700) (lf 9328558120) (lf 7453232278088559411208)) (node (lf 105564995960976) (lf 135255098540210) (lf 704556) (lf 127554086535200)))) (node (node (node (node (lf 1335431) (lf 127555160375332) (lf 1335431) (lf 1335431)) (lf 65425170161703) (lf 136904835801273) (lf 126456320278586)) (node (lf 10805715085) (lf 5033746499) (lf 3440941) (lf 981890277923356712)) (node (lf 846763051944411276) (lf 16711950553) (lf 3449251) (lf 666609718919331852)) (node (lf 1400875) (lf 8781695141208057757862) (lf 1008906381149601846) (lf 6493920523659648335884))) (node (node (node (lf 1630343) (lf 7969930285327948841008) (lf 1630343) (lf 1630343)) (lf 16644513974) (lf 2105537) (lf 136354475212896)) (node (lf 10403111059) (lf 15638077577) (lf 3277119) (lf 5771788332)) (node (lf 12819095703) (lf 6241869853) (lf 10470121500) (lf 5682263782215928414216)) (node (lf 1351106279510409228) (lf 1062978719843958954) (lf 136348770959436) (lf 1044928581433901068))) (node (node (lf 42334217805837) (lf 1564735) (lf 3244303) (lf 85768618278940)) (node (lf 100615985488019) (lf 7449731147) (lf 3375437) (lf 123152013983788)) (node (lf 8265006124671624773776) (lf 1585320401323032608) (lf 15033491552) (lf 720650709586149384)) (node (lf 11745452199) (lf 974931) (lf 360488) (lf 828759098526138390))) (node (node (lf 1695883) (lf 1581121) (lf 3178785) (lf 6711246888)) (node (lf 120409073885339) (lf 123159329751184) (lf 3424613) (lf 100062269636662)) (node (lf 56628540153895) (lf 61029808136231) (lf 123154362794024) (lf 7305703361494888349704)) (node (lf 105564995960976) (lf 8121147495) (lf 12214255668) (lf 765703198936973348))))) (node (node (node (node (node (lf 155653) (lf 972868784883023908) (lf 155653) (lf 155653)) (lf 12550856883) (lf 16712130791) (lf 14630469684)) (node (lf 1695903) (lf 106115691389105) (lf 3211559) (lf 5100699688)) (node (lf 1286173) (lf 1728661) (lf 3309935) (lf 981886980059775034)) (node (lf 100617059360931) (lf 131407277777095) (lf 126450682658827) (lf 127555697967112))) (node (node (node (lf 872488965) (lf 7969786164642314584102) (lf 872488965) (lf 872488965)) (lf 105015777091735) (lf 1007707) (lf 136352327729216)) (node (lf 14026940553) (lf 15503843527) (lf 3375413) (lf 6711509032)) (node (lf 4228128799) (lf 50033349713947) (lf 3219847) (lf 15570264100)) (node (lf 129205167022243) (lf 16644907238) (lf 1008908580441292858) (lf 7674512144379207122956))) (node (node (lf 1188972292932182022) (lf 105015911211163) (lf 3195139) (lf 85765396955164)) (node (lf 7748434236364146507923) (lf 119860593516682) (lf 3473729) (lf 864793387331960876)) (node (lf 10625612834976808796176) (lf 1843407) (lf 1105972) (lf 6124994647185017716744)) (node (lf 7449485359) (lf 16040943847) (lf 1117012563684425818) (lf 6125012668180596998164))) (node (node (lf 253963) (lf 106115691405495) (lf 3162391) (lf 85768618475548)) (node (lf 819742003734659206) (lf 16040730831) (lf 3342681) (lf 981890277923356724)) (node (lf 2886000675) (lf 1859683) (lf 16644137080) (lf 792708304429416456)) (node (lf 16040583343) (lf 111830139851395718072385586) (lf 14630469672) (lf 792718200034066458)))) (node (node (node (node (lf 286731) (lf 127554757672996) (lf 286731) (lf 286731)) (lf 12550824083) (lf 16577781943) (lf 16643981364)) (node (lf 2214731789) (lf 106115557171361) (lf 3326247) (lf 6711312424)) (node (lf 18143888187405) (lf 47834326425623) (lf 3482023) (lf 123152013983820)) (node (lf 1035927981531652230) (lf 131407143526599) (lf 102263909990452) (lf 1044953869933281288))) (node (node (node (lf 73735) (lf 1044939578295173158) (lf 73735) (lf 73735)) (lf 7010591510958326464662) (lf 17181802684) (lf 14630469718)) (node (lf 7674638256168252833928) (lf 14564335815) (lf 3522869) (lf 1035947767908483112)) (node (lf 10805829787) (lf 12765696388194831515674) (lf 3441021) (lf 5460866824533992112136)) (node (lf 26941055131685) (lf 131407546245291) (lf 1116994971498381370) (lf 693631310845132812))) (node (node (lf 352267) (lf 855787295844155546) (lf 3178761) (lf 85765396987932)) (node (lf 10470203538) (lf 12249052440094493458444) (lf 3211591) (lf 105559827677228)) (node (lf 106113677893777) (lf 123159933730974) (lf 12483354682) (lf 1044917586049024008)) (node (lf 4228243495) (lf 1076488969238724782) (lf 1053965467167572064) (lf 7010456384819777716246))) (node (node (lf 1187979) (lf 12953575607) (lf 3293463) (lf 100059182366760)) (node (lf 85231410240267290920763402) (lf 1695943) (lf 3490139) (lf 6711509044)) (node (lf 12013887651) (lf 15504007331) (lf 981870490002604060) (lf 972852292208590856)) (node (lf 4362477613) (lf 1859795) (lf 426028) (lf 855785094605422618)))) (node (node (node (node (lf 548899) (lf 909823886718533668) (lf 548899) (lf 548899)) (lf 34638307680295) (lf 206716307144792) (lf 119859250413626)) (node (lf 3288604689) (lf 9445602264933595545760) (lf 3195179) (lf 100062269456424)) (node (lf 720662262378037388) (lf 189122443157590) (lf 3375481) (lf 9150621008329054142554)) (node (lf 26940786663433) (lf 131407143297191) (lf 837769595577647158) (lf 666609713080860684))) (node (node (node (lf 1122439) (lf 855785096081817648) (lf 1122439) (lf 1122439)) (lf 136902151184567) (lf 140753999085758) (lf 14630551642)) (node (lf 1812127763) (lf 1908953) (lf 3506491) (lf 102258474123308)) (node (lf 10671579287) (lf 120410617757850) (lf 3383707) (lf 6493884492663606050824)) (node (lf 1351106279510458404) (lf 131407411765419) (lf 123154631229516) (lf 127552744357900))) (node (node (lf 1400971) (lf 12685107357) (lf 3326217) (lf 85767007666204)) (node (lf 10256777031044682629126) (lf 5436465223) (lf 3342663) (lf 119853479051308)) (node (lf 864779649745649808) (lf 53332287299617) (lf 1106006) (lf 7010456377123196321800)) (node (lf 11879702695) (lf 24696717360) (lf 10469687324) (lf 765694402843934742))) (node (node (lf 1695889) (lf 12819325087) (lf 3293467) (lf 5771722792)) (node (lf 120407194837147) (lf 6510223437) (lf 3490145) (lf 123152013983796)) (node (lf 55528894308389) (lf 195720855199780) (lf 100059182333963) (lf 7969741112153366380552)) (node (lf 12886352046) (lf 991349) (lf 15033172012) (lf 6494001599448057430048)))) (node (node (node (node (lf 1204363) (lf 15570763812) (lf 1204363) (lf 1204363)) (lf 11437512784544503578662) (lf 1153058410315186392) (lf 136351925076026)) (node (lf 11879456909) (lf 12027664488512300269574) (lf 3457325) (lf 105559827677224)) (node (lf 846764701413179532) (lf 2040025) (lf 3473785) (lf 101165137092630)) (node (lf 58827831877675) (lf 9076843046387410583718) (lf 1008906381418037302) (lf 828743704692031500))) (node (node (node (lf 1122313) (lf 1071984266475061296) (lf 1122313) (lf 1122313)) (lf 16644571321) (lf 17249018081) (lf 16643981412)) (node (lf 12013723795) (lf 1044953874766020744) (lf 3309887) (lf 119852807651372)) (node (lf 1302679) (lf 6510321741) (lf 1105960) (lf 7305577260705321746440)) (node (lf 1433647) (lf 1071985919098699946) (lf 123154362794070) (lf 7969786150348663422988))) (node (node (lf 85771571798154) (lf 96111964126363120197550110) (lf 3260687) (lf 819740899189112860)) (node (lf 819742003734659206) (lf 7449731143) (lf 3490125) (lf 100061329932340)) (node (lf 1008911880453079184) (lf 15101272273) (lf 1106020) (lf 6125039683181291503624)) (node (lf 12819226795) (lf 974899) (lf 426024) (lf 972878684648833046))) (node (node (lf 1302663) (lf 35738356162593) (lf 3244321) (lf 136347495268392)) (node (lf 120409073868947) (lf 6107619411) (lf 3457381) (lf 981884781036519478)) (node (lf 88858040197222780681601030) (lf 131407277777123) (lf 126450682626059) (lf 7453277314084833198088)) (node (lf 12886352016) (lf 8121147479) (lf 12482723892) (lf 792724797103849508))))) (node (node (node (node (node (lf 286725) (lf 127554489204772) (lf 286725) (lf 286725)) (lf 12282388643) (lf 16712130743) (lf 15033172020)) (node (lf 1695919) (lf 106115691389089) (lf 3227943) (lf 5771788328)) (node (lf 18143888236565) (lf 1777813) (lf 3408241) (lf 9150566947541339553850)) (node (lf 819750800901554310) (lf 131407277777063) (lf 136348770959404) (lf 7969849198544423469064))) (node (node (node (lf 1409359877) (lf 1044931881713664038) (lf 1409359877) (lf 1409359877)) (lf 101717107859607) (lf 1007675) (lf 704588)) (node (lf 11879587985) (lf 126457663250566) (lf 3391797) (lf 6711590952)) (node (lf 2080595991) (lf 12765696388745191374922) (lf 3375485) (lf 792724802137096230)) (node (lf 837765199679471754) (lf 1925227) (lf 102263910334522) (lf 7969660049559096819724))) (node (node (lf 9664798854) (lf 102816351084699) (lf 3318163) (lf 85767007567900)) (node (lf 1220629) (lf 128656686538890) (lf 3522881) (lf 981886979388424236)) (node (lf 10625756967207516225552) (lf 1843359) (lf 1138740) (lf 6493929528659879837704)) (node (lf 3154468903) (lf 16040943823) (lf 123154362826848) (lf 693636808403271702))) (node (node (lf 385055) (lf 106115691405487) (lf 3211543) (lf 981870487385358364)) (node (lf 1269787) (lf 13893198023) (lf 3359067) (lf 105559827677236)) (node (lf 11476983971) (lf 6913040483) (lf 819740903416971292) (lf 855758700152127496)) (node (lf 1450033) (lf 2023651) (lf 15033172008) (lf 828753601236353050)))) (node (node (node (node (lf 548875) (lf 101166881308708) (lf 548875) (lf 548875)) (lf 1387172460461703204) (lf 2039929) (lf 12214517814)) (node (lf 2214731785) (lf 106115288670369) (lf 3408169) (lf 100060658843688)) (node (lf 10478164982626875817996) (lf 1777753) (lf 3359091) (lf 1035947767908565082)) (node (lf 8486322024707295297670) (lf 131407143526567) (lf 123154362794036) (lf 5534689831825006821388))) (node (node (node (lf 188423) (lf 1071984265803972646) (lf 188423) (lf 188423)) (lf 9076653869361651925142) (lf 2023663) (lf 15033172054)) (node (lf 1204243) (lf 15638077639) (lf 3359031) (lf 1117012562409111592)) (node (lf 10805829783) (lf 14698569931) (lf 3473789) (lf 5682227753418909384712)) (node (lf 26941055131661) (lf 130307900334283) (lf 105562176667712) (lf 6125012663782550487052))) (node (node (lf 614411) (lf 846779546229620890) (lf 3227913) (lf 85767007600668)) (node (lf 1237015) (lf 1495245658989871116) (lf 3227975) (lf 1116998268757737516)) (node (lf 123705863938193) (lf 1843297) (lf 12483387450) (lf 5903651732698609958920)) (node (lf 7449468967) (lf 7449747505) (lf 1117015861950873696) (lf 7969687076654419230742))) (node (node (lf 1187975) (lf 12953575599) (lf 3195163) (lf 102258474057768)) (node (lf 85232590957989897410068490) (lf 16040714439) (lf 3318163) (lf 6711590964)) (node (lf 15235113123) (lf 15772442787) (lf 1116978478823964700) (lf 127552475922440)) (node (lf 4362477609) (lf 1859763) (lf 12482723884) (lf 747685501624156192)))) (node (node (node (node (lf 77978150488493595035746308) (lf 936845484885409828) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 34638307680279) (lf 136905775456441) (lf 123157785346106)) (node (lf 5436088337) (lf 9445602264933595480224) (lf 3260715) (lf 1035927976698888232)) (node (lf 846764701413228692) (lf 189124053827673) (lf 3408249) (lf 9150639022727563657306)) (node (lf 26940786647049) (lf 9076870068535266394310) (lf 100064886882358) (lf 6124985642184786214924))) (node (node (node (lf 1237127) (lf 127555698294832) (lf 1237127) (lf 1237127)) (lf 12886417590) (lf 2105593) (lf 136354072559706)) (node (lf 10134659219) (lf 1777801) (lf 3522875) (lf 105557411659820)) (node (lf 12819095707) (lf 6510321755) (lf 9060024331) (lf 1044912088490803208)) (node (lf 1351106279510458380) (lf 129207851638955) (lf 9060515916) (lf 1044926382410612748))) (node (node (lf 1663115) (lf 12953559197) (lf 3162383) (lf 981870486713958428)) (node (lf 10256777044239291965446) (lf 7449747535) (lf 3195211) (lf 1035947767908483116)) (node (lf 1008894837821505680) (lf 1585320401323098192) (lf 1138774) (lf 7305604282303086018568)) (node (lf 12819243183) (lf 1007735) (lf 10469802012) (lf 792716001010810902))) (node (node (lf 1302667) (lf 12819292319) (lf 3440925) (lf 119852807585832)) (node (lf 102814874558611) (lf 15101206735) (lf 3514795) (lf 837769592960401462)) (node (lf 55528894341157) (lf 1892455) (lf 102263909990440) (lf 1044926382142177288)) (node (lf 11879694480) (lf 958565) (lf 819244) (lf 1044926383752790048)))) (node (node (node (node (lf 1335435) (lf 828759099599880230) (lf 1335435) (lf 1335435)) (lf 105015777091763) (lf 1153058410315186360) (lf 12885606464)) (node (lf 14026940557) (lf 12027736546106338197510) (lf 3522861) (lf 1116998268757737512)) (node (lf 1302559) (lf 16711950553) (lf 3506553) (lf 101165405528090)) (node (lf 90067113590792198824411146) (lf 9076870068535266164902) (lf 100064618643510) (lf 7010429357724455305228))) (node (node (node (lf 9740061023700435124228) (lf 972881985465417790) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1531963) (lf 17249018049) (lf 136354877866086)) (node (lf 14161207443) (lf 1663051) (lf 3350935) (lf 123151745187884)) (node (lf 1564831) (lf 6510321693) (lf 1138728) (lf 7969660047360073564168)) (node (lf 3288719403) (lf 1941738) (lf 126450683002891) (lf 1044931879968833548))) (node (node (lf 9664831626) (lf 11732417495893935505438) (lf 3293455) (lf 8264961085922410414108)) (node (lf 86871553228934) (lf 14027448523) (lf 3539277) (lf 100062269456436)) (node (lf 1008911880453062800) (lf 15101272225) (lf 15436144742) (lf 6493974564656153624584)) (node (lf 16040452267) (lf 1007715) (lf 12482723880) (lf 127555698081814))) (node (node (lf 1433735) (lf 175926223028272) (lf 3277089) (lf 100059182432296)) (node (lf 6862900449933387776138) (lf 1794259) (lf 3506533) (lf 9150566945342316298294)) (node (lf 88859811084653856798556166) (lf 128108608643271) (lf 9328558124) (lf 7674638242969750470664)) (node (lf 3691421747) (lf 8121147447) (lf 12885426228) (lf 855775192826560548))))) (node (node (node (node (node (lf 548869) (lf 855777391849848868) (lf 548869) (lf 548869)) (lf 12282388627) (lf 2023655) (lf 819252)) (node (lf 7600842271574581133446) (lf 106115691323553) (lf 3260711) (lf 119852807651368)) (node (lf 18143888236557) (lf 14497235092) (lf 3441009) (lf 1053944574500438074)) (node (lf 1035923583015338118) (lf 135805324288199) (lf 100064618266676) (lf 1044943974328483848))) (node (node (node (lf 2483101701) (lf 972878685722574886) (lf 2483101701) (lf 2483101701)) (lf 135802102669479) (lf 208915397509212) (lf 819276)) (node (lf 14027071633) (lf 1712327) (lf 3424565) (lf 1008926169741606952)) (node (lf 4228112411) (lf 12765696388745191374874) (lf 3391869) (lf 101166479269930)) (node (lf 1053937981793255562) (lf 61030076604459) (lf 1035930178205564986) (lf 1044916486805815308))) (node (node (lf 106507) (lf 855787295844221098) (lf 3350935) (lf 1008892084880736284)) (node (lf 1243008891726479364) (lf 1053962173398212746) (lf 3547567) (lf 102261292744748)) (node (lf 10625756967207516209168) (lf 1794255) (lf 12214919222) (lf 7010438362724686807048)) (node (lf 4228243499) (lf 16040943791) (lf 1035951068658057312) (lf 6125012669280108625942))) (node (node (lf 647215) (lf 106115691405471) (lf 3227927) (lf 1008892085149630492)) (node (lf 50031738724379) (lf 1695947) (lf 3440987) (lf 119852807847988)) (node (lf 12013854883) (lf 7181475939) (lf 837755301926486044) (lf 891787497707962376)) (node (lf 35737416605737) (lf 2023635) (lf 819240) (lf 7305658335394219212826)))) (node (node (node (node (lf 286739) (lf 855780690384781348) (lf 286739) (lf 286739)) (lf 1387172460461703188) (lf 1693419988264583256) (lf 136351656640566)) (node (lf 3288473609) (lf 141300197695665) (lf 3457321) (lf 100061329932328)) (node (lf 10478164980977407000588) (lf 66526963769431) (lf 3391859) (lf 1053962166686482522)) (node (lf 26940786663461) (lf 135805726941383) (lf 123154631229492) (lf 5682263784414951669772))) (node (node (node (lf 319495) (lf 7969786166841337839658) (lf 319495) (lf 319495)) (lf 9076653869361651826838) (lf 2023615) (lf 819286)) (node (lf 1543675923) (lf 1908945) (lf 3359035) (lf 123152013983784)) (node (lf 12819112095) (lf 14698569883) (lf 3506557) (lf 630578717038575624)) (node (lf 24741897609229) (lf 131407411962059) (lf 1008911878707740736) (lf 828747003226963980))) (node (node (lf 1155211) (lf 855786745484361882) (lf 3260681) (lf 981870486713892892)) (node (lf 47830836371475) (lf 1695823) (lf 3260743) (lf 119852807847980)) (node (lf 123708011454621) (lf 53332555800657) (lf 12886007872) (lf 6125012661583527231496)) (node (lf 7449600047) (lf 24696963152) (lf 126450683117579) (lf 1044919786011836438))) (node (node (lf 1302673) (lf 12953575583) (lf 3244315) (lf 105557411594280)) (node (lf 87421711769747) (lf 1958095) (lf 3408225) (lf 119853479051316)) (node (lf 29140078370853) (lf 195720855199842) (lf 9328492584) (lf 7305658325498614562824)) (node (lf 91880723694654925561987088) (lf 1728691) (lf 12885426220) (lf 792721498568949792)))) (node (node (node (node (lf 1204359) (lf 972874282441244708) (lf 1204359) (lf 1204359)) (lf 34638307581975) (lf 141303956185273) (lf 12483067962)) (node (lf 5436219409) (lf 9445602263833815416992) (lf 3309867) (lf 102261292744744)) (node (lf 846764701413228684) (lf 1843417) (lf 3424633) (lf 666609718516678668)) (node (lf 1333091880732508196) (lf 9076870068535266394278) (lf 981884783653765174) (lf 6272559594774731063308))) (node (node (node (lf 1368199) (lf 1044943977012838448) (lf 1368199) (lf 1368199)) (lf 136352328261814) (lf 2105569) (lf 15033204832)) (node (lf 10403094675) (lf 1908873) (lf 3244351) (lf 5100699692)) (node (lf 1302683) (lf 6241869901) (lf 10470088732) (lf 5534689829625983565832)) (node (lf 1351104630041640972) (lf 1071986469458690250) (lf 126450682920971) (lf 7969759128750899150860))) (node (node (lf 1155085) (lf 105565801365660) (lf 3211535) (lf 1008892084880834588)) (node (lf 84023517546408279781031942) (lf 5302214727) (lf 3342667) (lf 1117012562409111596)) (node (lf 1008911880453079196) (lf 1585320401323098144) (lf 14630871130) (lf 7969687068957837836296)) (node (lf 16040468655) (lf 974947) (lf 136349911810076) (lf 6494001593950499291158))) (node (node (lf 1433739) (lf 7084410014100092207262) (lf 3522845) (lf 123151745122344)) (node (lf 120407060603027) (lf 15101206673) (lf 3391845) (lf 1008906378532192310)) (node (lf 1368103) (lf 61029808365639) (lf 9060319272) (lf 6494019600652427411464)) (node (lf 105564995960976) (lf 958517) (lf 16643981356) (lf 972878685319921696)))) (node (node (node (node (lf 1335443) (lf 7305703377987562766374) (lf 1335443) (lf 1335443)) (lf 101717107957927) (lf 1153058410315055288) (lf 119859653066816)) (node (lf 10805715081) (lf 12027736550504854511622) (lf 3244337) (lf 119852807847976)) (node (lf 2214846491) (lf 1794139) (lf 3539321) (lf 792721503602212896)) (node (lf 90068884532267569981440010) (lf 9076870067985174806694) (lf 981886982677020730) (lf 7305577262904345001996))) (node (node (node (lf 1188959098322862084) (lf 127556101013566) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 34638576050203) (lf 17248821441) (lf 136355146301546)) (node (lf 12013756563) (lf 58829979623499) (lf 3408193) (lf 6711312428)) (node (lf 1318945) (lf 6241755165) (lf 1105964) (lf 5682272789415183171592)) (node (lf 3288719399) (lf 1957999) (lf 1008926172627337306) (lf 5682272796012252938260))) (node (node (lf 253969) (lf 11732417495893667069982) (lf 3326223) (lf 819740900799725596)) (node (lf 100065692762246) (lf 14027448519) (lf 3178841) (lf 981886979388424244)) (node (lf 1335331) (lf 15101206689) (lf 15704580202) (lf 1044923083607244808)) (node (lf 12819226791) (lf 1007667) (lf 12885426216) (lf 6125039693076896153626))) (node (node (lf 1695879) (lf 175926222913568) (lf 3293473) (lf 102258474123304)) (node (lf 8043492070650799079562) (lf 1728659) (lf 3539301) (lf 1035927976699265078)) (node (lf 88859811120685952419553286) (lf 128108608643239) (lf 102263909990444) (lf 7969786148149640167432)) (node (lf 3959857203) (lf 7986667575) (lf 622644) (lf 891803990382395428))))))
set_option maxRecDepth 524288 in
private def p14871 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa92084c1e310c1031e08480c6915b0e0c15240d381a611a40c048ab8132054a44fc4c708be112c269803d000e0a6a42ec13d069514c6298847a8a67088c09c80e0813b027402e453188c2031a297c03d113a2292296c43510b914a626d852c845f02d406e422b84560fa4117450f805e143a293c02f1159111616b8444888300c42204523824222aa0cec04b0339148602688d28a33072c46f4511806222da16fc03905bd142e09088d68a07048444f450185a6236227dc4250a6500f6015803c807f00ac01f40438056010a195c42306550c96211832481d70124075417b805e05ea076c04901d90a76018829c853700c414d42a180620a8214fc031053d0606017818082fb00bc0be417f805e05fa06bc02d01ad034e01680d281ab00b406a40d1805a0342164c2f30591083e1fb820e841b0fdc106419f8096067a160c04d058110461f98410864f108c1934241884a0902209c3f308250dce1fa837286df0fd41b7437187ea0dc227cc51909f113d6294852689c3144427044618a221182263c52111a1131626384c4896b131c25a44ab898e12aa24ec4c709391246263849088ef131c23b44f389ea13ca26dc4f509b5138e28584fa897b12f427144ed89da140a23ec50108f900562918014884f14c4213452d8a5e109a293c527084d14ae2968426888714ac21340158886005247bc23f024e071c12d4893805e224a452c0b3005a2292462c037118922e61fb88b89117100c445487980a621e243bc05310ed069602981a485870154161405d809e01720c2c03703090b1602a82c4831b00dc0c64189806e06220c3c037030d062e01b818a8353014c0d441a780a6069a428c05310a1038e01a80e280b7013c02d40dd806a0372424c051109103fe02880fe81fb014407e4845806e2112450c035114123d6254849b8a16126a070c03501c1024e0e0809304f607ba238c04908e123261ae8156854b00e4152447181da067c4648470897713b425d44d7897a135a286c051026e23ca249c173109d0c8e249819e86430c8c190850c88b70bac1cf406988b601a216fc0a905be021a479c0a911e30b8404348ef83ae07e2476c04b110523ae264844a888b00ac026844511b5234e14c88d2915b22b40344893838a224a474c4cb09ab148c26a445580a607440434041805601a422a852108960104002850e916701a445980d2858f015416348e7806e074c04348df824e012446f48e580e6238e04281f491c3085c24448df8166237610b888291b70b44015829905392366015829c88bf117c03448d78056034a46ac06f010207d2469c3a70581234622a80688a1f22540be43e38a52143c1f148b580560644013803c893f113424f48919122010a44fc08d032606fc244c02b116a13b4244817b001e001444f48b58056114423588b4915b22b40bf44b98a0212e2467c08103f1125e2768496919b02d446540df806a037a465c0350276037206dc0b501b5134e25e84d288af115c034419d847e0672464c5010929231e0e981f8918b074c0c248c38822230621385150a52149a247c4a90a16123a45fc035016a037a45ec1ed04f9145e28c851688bb117403448bb87ee07fc10748b983fe0832451c2e3010d14ce1fb853281b700d409c822301b514ce0ff8532892701a44518492916f058c1bc8180890b1444242488788f61136288844c910700b403488b301ad14ce1068883048112be29984ae90a70fdc1068887082114361f1842710a61432458c523092522b645884848903053c14b4447805e22da222c4d300d2111c22f444189021224220844508961344456445988b201a2456c8ad0081133628884cc916f058c0be48b5807a000c06848af915e01a2233c51108cd22ce23388b18a221162457c45b10da0342250c445094122b6003829c88c7148423148ab805a009c04688a9807a224603488910895229e28084709137226c24048a5824a0342236c52308d9132629084c89147148c22b48a1816a036a234c4690a02121a44fc0d1007a2276231889b8a42112a432c05510c922662228488912f026c0fa4895891201a4222845c9127058c0bd48918a421152284c3d10893112428445258a4a109a447c0a103e9040602881009107220c257488d82ce05a41f8488b863622261d0841a910f1454252c529094913be17e830686b3109c1ac84ef0a4d2216202843d0466107a256c533095913be29484ee910714cc2514867841e129e2138867094d2206200843289d7029c14b44b389d613d425944e58a66139243fc14f06c121f6124824b0412069a43dc519094d21e60b681dd034d06960ed81a490ef07640d34875863210ec20d404580660284022487380aa0b941634871816a032a437c06f00e60d2a436c50108d10e1e1be838707e121ae1fa837310d3109c27c88678a3214aa432c2e7058d218e01c841b08060a92430c2ef010d217e098834a813f027c0aec0330089055e0ae806f02ad2176200841e83ef02940fb485b814a0a340fc42dd80aa0b741614859884e09f42938529097d215e12a842a90ab0c9421384e510a714cc292485182ca0692427c3f308220dc4426c51509ef14a427b484b884e126c285852c8653108c19b82bf06510bd617a82f7010d212606080fe908f0bfc010484582ca07640c6484388460bec19242c986760b22207c3f3081d) (q (ReplayFast.packedGroup 6 0x162c0b9834f0fda0d4c2ac458b8b8a0bcc2da434f82e601b403e81f90b161c842ac834f10d5162e01c80350066064c3a0858b0ecd16ae18487d08b170c242c545a78ffe065440f45a382e6164a2cbc18f03221dfa2c9c4dd09eb138c106435180f6165c036815b08020c6c21a841b00fa153c29d85930b460e840fc855b0aba07b41fa83d30a0a13dc26e81910ab200dc3f9872506a213d22d1c53b0a9e07b42d145938a7600cc2d38789006e00cc3b9807d11fe164a2d3c53b00fa01b42cf81910326169c0fc88388b4f01f447f88168b4b096411845a380fe01f4036803303f20be43be45978636165c2cd859f8a8614ec01b855b02e6200a2cdc039006e00d42a9853b0a86156c0b987d106121ffa2cbc43d0636100420d8585046616561d085708b271dfc0c7876a8b23064440b458f8b32171c0bc85788ae314ec2b885468b1707b42d64585863614b22bfc18f0f0115d607c81148ae305e42ae456d80fa01b40fc456b84d2094414a4569806e00d413882030461159e03e806d03e9133e22784cf0536001c01f4441837e143a0bec44102f9155e09980dc8aab07340be4541810601cc0ad4529881210ca197c32f0201141e44681848167049405980d689fb07140c044e984a213a227dc037030e007404344db8a2a13dc1b744a786ce0dba248c4db09f90b2619d8529059111c61fb84a6883f13fc2488196883b13e42834155883e10742d581550b260ff43ef854104b2104427d83fd07e6014c02885150a2612b427a842307be1084393871b0e3a086c0e28163024a02cc2384541883e05542c9857f0fbe01dc035801d0aae15d227dc5550b4613ec2b383390a81159644d803c8aaf07a40c281f50fb2207410b88328aab0cd42a0c9270b3d107620f859302aa10f42ab8401083a0e842d385a50afe01dc035857503ea07a40b881790ff5107e0aa8555087e15042008319083d15062aa84fb0a8205542c2856d009e01442dc8059124e170c07387ae8aaf01dc2a2c01d030915060aa85410aae15c42a28565124e165c073804f00a21ebc02c85948a8b1f7c0aa85570ae215a42a283f300ee0074028833901ce080421287c9084e12d41208217030a1f922b4c9270ad6162419b85688b130ff42bec3f3084a230a2b8c4fb0b360ff427d8255009e014408c80c50b1e247c45d4557869a1556493807900ea0d2a2a6c20f0a3f12ac28f840e89c7138c25444fb84aa013c02884fa8a9307f44294545924e155a087c10f084d129e25388b88a7b0ff429cc3f3118505560aa823889f7053c08b41558fbe01dc035801d02ba06140aa82550fc20a34142814f09f614e42c585710afa14f40b885908a7b014c2a2453984aa1f840a7804f00a2249c08c80c503fa0fdc10784ab10f614e4211853d084d15163d58545047e1ff43b28193101d151640387d3042e1fe229ec337066a16ca29cc3f70b3e16fc2128443067616c2192c2bf064913ee2c985890b360fdc0ff84fb041e12ac21289270fc6165a27dc04f00a2031408c415580ee00740c287df0f8614e42a489270036032c035815d00ea15142a6853d0aae039c2aa874f0e5a1d3427d831902aa1eb23a7c53d00d6057402887c70e7e06443e2474d80d6057421e807900a21cb427d87e90f5a0c2414287e7054a218c1c1888089f7085c0c884fa8e5b013c028874f0e5a085c0858753050a1d323e1c539124e006c0658077003a06143ef85490f8615323e0c7bf0f1a041c3e047c3840201442a28557041e039c25187bf0f8612bc10b8240924f015402889008fc70cd421347e1809e014408b47ab809e014c02887ab0fc206b43f1432985f60ca23efc0750036038a1bdc37b07e11eb602780510fbe1f0c08587ac924b14ac22483ce8a13142429549238a56138c1b74921884a13d248fc4ab123d219e0ff8866923f147c208491d83b205940c3416d913a03420b5c16b02da0fc248dc06f05f123a616b8299054223a4160491981520be248bc2d905320de41504915814a04bc0434913814a04c4043491183a207d2487c373109b2134208490d86ce0dc2483c3d11167112428d45cf920e0a6a25ec2c30775114e25e84528b9308d420f45c1814e02643d145bd815e02cc3c745b7805a22ca2c1c1350486076c13b457b848606920fdc09b00b907ce0fd807103e5130643d84c089d3098c101824689bb0d941b844b1816e03f2087c477021d0cae295844907a50b2e258887b117506d622183dd06dd011e2c182cb09d2126c023804b036a07a42bd42cb85961724024804d068217042de82fb0655043609f810c893b094421542cb921e12742db804d008e0b2a24ec5cf09ba1274023804b121a160a487c33b0b6d24360db81710af52306460840e85970bcc165490b805e1344266889908b2002c0be4261847e0982475c29d11d600f2478c131014e23c21dbc369076d24260e0827b08ba12ec12d490791d600fa424c32f1091241605481f492070db4010438f863e0d2a1c5c38b071e0fc2480c2fd0665233e05288ce8647012c0e3823f0645226e44d817c916b058445a889b02f523fe05481f891fb0a0c0ea81f291f7007c06548f9851a02940fd4289851210aa46fc21101c1236609c81d50506088c13b48d783ae07d2469c23f024e03aa468c1d503f1099e1338086916f075409e88f2821304f4084486185d6) (ReplayFast.packedGroup 6 0xd2c2498547069e08542b484ad8a8615842a5830f07f61ba428f4493842a151c2b4854b0636124c19d85508927109410a84cf0ac10f8e10882388437086c203855d09b6156a1ccc1ff04810dde04681430617221c01f421b8802158210ac5790b1a0d3c2e685c502e608542e58367121a124c27f83fd0956166445c85690b41085610d83c30429086e2e3858d0b8a0d940b9872709fe12ac45c85a10ad21f142cc421590720e6401b83f3081a16bc2e383f90822145428984ad0a5216642c787b7042a086c10085a104d20e8c4154215873214a42cc85bb00fa01b401c8037006a07d42c081e9103e1f5c3928377061608541f147b78a52163c01b83a3105916be01b80390b8a0e641cf852906c616641fe87b6873300dc01c85af073e0da42e585c507320e842e685bb07f61f4a2d7c5af03da01b403e81f90b8e20dc1a783a290730d3c2e64837807200dc41d883706f220923dbc4930b19098609382608b9f10e43db432188460c82285c02d115d1116091890880071114436850b0022000c2e743c9880e0f24219482f91661042053c0a7114505460a887ba9013075c48947bb84de09b404347b784a220e2061c3e707d2030a1c8c39107e11ec612a814f023503d610480f48453102c423894081eb03d401041b384520fc20cdc19b036513060b784c08bbb177441787bb035e205a2eec5dd035606c43db45dd8f6206b4404411583be061a077c0ef022a04b406144c190a6130445c412f847e177207ac0c901ea04ba4a1c40b128324ec1f8493f82de065a49ec16f117124ee1028207004124de0f08186813324dc04c4939908e00840648306926f04c408a432382c60c8a133c1ed0a1109961328266926b075c21945b185d60aea106c5b10419046621f814f04a6046243ec635066e18a218ec87d0a4909ce201843b063a2222078c25304e603c412444cf87e6133a499c33b0bfd24c61998347058911de23b8370925f03e412448c189fe13dc262850504fa23041e846a78d420cdc353492d922a0d2a495c4f909b91f9e0b987e689c705cc271492982e2176a271c7c509c62432493c44310f613e448fc20d07c20dc2387c42308421c3a48ac2ef0e9d243e173834a920303e4480450783c2141a261c449098523ae05e80de9187101c21948c1877e09643a748b391660f4a45ac1eb03d21a6244dc1e907a122060f5850890fb1394193487983da19d243bc221048d21a60f583d0903b09a440e486785ce0b1242dc3df041921660f481b290a7079c13e48518412091a36dc3fd07f61b6a097c253013209240978114909b092412580530411212602880530495082e035807502b61f82104c209041600821aac33b06a92076125824900a60fa440e483984d20a4a08cc2690ff1026608a81190132056a419c1d1034d207621c826910fa092c0ee84328ecb091c3b283f09027052c14a480782de08322bbc16f0f8915d6427851507c215da27ac175121e15d423bc3db09e9083e1fb847508ee21ec21383df041d1ff60ba81730ced1fe611c82928fd30dac1f847e782ea19d2385c16f0d5d199e333833b067a198a374c0c509dd191e19f86468ccf1c2c19f86668caf1f9c374833f0cad1f9e19d833d0ca51966375833f0cb11f960f388588fc7080c20283f08fbf21ec3e247d98406093a3e9c84d094d19be0ba81730cdd1f1e0a0860489230b3424883708f8b07f410641b782ea01640db47c384a2080c13182488f5f05cc26e47ad90d20dc23d5c0b70195133e1fd84ce8f1310ec215478587fa10423c0c42507ee219a1cfc407073d1dfe09980b901fd04460a081108efb05940ec81a882b304ac0ac44cf861e2302191c1270645111604884ce84c3071c13040c781221112058c0b1018d1dee0ea8914833b071c0ce452185ae1482288c1c90a211dd60eb885a8aaf02e42ab4529887214a2197c137065d0f961bf83e48ab310d42ac4769826e21223b2c3b110f11d3e21a88808e9b0764428400586f200123a4c7490ed2064c4094749831e06443bd435585e60d52396c3f7084a14aa393c17306e114a613585288e4305c426e417d83a6062a049c1ab01250016002817c89fb058c27e471d814207e2197c0c1065d194609b84b08b4f059443b45038b4e064c28146418c821c7432581730ca11c760b781710cb11906320864902ea190a1f2c3e507d6223438dc1d3030d136e1fc836509b610422aac3790aa916760b0859c8b870d6c1c745bf8422160a2dcc3e707de08c22dac1eb04fd140e0c88810818f00a4063428f842e140a144c28f051116ce1fd840e8b63138c1b94447838a111a2d6c191116916760c784408b3704840a24595878610ca2c8c0f9040609222b4c4090ad1147e28f88ba8aff15fc3ba458b89aa120a1cec1cb11c10e661ce83e50731161e23180d08aef1294106457582ea0dca002c013000a23aa1a8c2530ae90d3e18d8351087a0d3c2acc40108350d3e1a88885069e0e842b8859e86a708d429643518ab20d3c1a8835300fa01b42a781f90b3e07b42c84559869e01f4036803700661dcc296855903f21dfc3b5818f0a75156629d8885006e00cc3b980350e921dac0c7877f05061e1410b858702e616721a7c351069e0d4e2bc82f30aed0d3e1a7888506a6100c2b8859a86a7221421e841b0b2a166a1a7c35100f601b401b815b0a86))) (q (ReplayFast.packedGroup 6 0x114425080938126148a2e3c793032a148e2e3879888d3089423442ab85b60b543cf82ab0f45127e10883510f2e072402580810f26062c037815d0e56148c3d382db07121e7a045c7a70e5602343ce811d010200ac24f821106a2062c3c9879707120e143cf87a905b6071c226808a893f1e9c395808d0f3a020c3c981950f32171c3d4849f0f3e0e2415245c780de235a24fc11d039e0b6c09b878f0b7a0dae024850a865b22943c7432581621e4a067c35100961e5a00ec211030900560b2879700961e4c3c685c703be04f40af837508621ea416d801d019e1e8400a87a30b8202a43c88799032a148a067c07302ca059c1b5849f065a12f4192401d8f261e340af801d0032021c17082e70f461e8400a803182ba1caa00ac2990062009c46d80c70996033c00a45c782ca1e5c3c9801d003207243d481090b3707243d481bd0f32163c2cd45c58382073c3cc87a901520b8c47345bb86a21e5a234c185003e037a14fc00901a1034e1ba81d90f2e00b40e384cd0f4e0e2414f879e801f08fc076400b825200b410b800b08b2220c242800f0301002e004800b01a502ce0dd81d303aa1e543ce8163042e060423480b28b3702a43d185af014a1e44050872b0242012c01580890116112c22684c7038e07242cd45af85a20b4c2d0c7a1064e1e7a2cdc5750f3916662a288450b1f0e143d3458d8f46160e15687a68b0300cc050808681fb08f408180fc838f012c0e384588707170416982d105aa1e7c3d087a907060c9a2bfc1910f3608943ca4579879a15d621887a88ad3155c3c74565879a1e622a8c1ab0f2d1536141879a81c7038c3c6454b879a1ea22a4c3cd0f45151e112879a8a8b08843cd45378f2e160c3c74531831e1e4a04bc097039a064c00240018002002c2b2438387061e9a28fc8e10f19144e48e8796872704740704381856e1e9a165c2cb07310dee1c0837a828702340a142ed85da0e4c152450f85da0a9227fc81b105206443c144e18d0219bc34d439587d20fb41ca44ad895a138439781ab0e6513860d681af0ec512ce03b807502aa09da258c05300a2094412544ad8e621d840d88776893f101c3f4449d8662217a249c3fd0a91123e34486f302e21af223fc7fd0e161b6223dc37309fe12ac42d886a88ef0d9449144618c1605d431d440b881608c21cbc8290fba085c41f4377891e24fa122c2450ed21d92192c32d058d0c4e1348290861705cc11b4305878614a215ac43511150a9e17788088503101c1e1839684bb09742bf876c84bb09740c981911031097640281951049041e0588195020d089e36386b302e619b20f7c2fb0649001616d8004834b0bbc1e54147903620d40c7882881b7036c36e816f0d81036e0b981710d6103362a280868163009c066408b804e00fa03dc18b030e089c446402984f20d3403d808b028e11ec22680b1027e10fc014830506c20ad415782a708ee0d3413c814708f613843a5878b06161e1a058c8cd005102be12a81168053022c15a807b00ae1ec4057834d04f200a40f7813f087e051c23d846101620c5c1b080db034a1cfa0f7c34d04f2022c03d814708f6113423b40af827e10fc0f780ae84830b9c16141ef856a015c3d8807b03de008c13c824106b6069406d87bf023e0dda120c12106ed07be1ad81a503de0a9c39d41ef8e7a1cdc18485d2834b0d6c09d830705fe0372085c16b0349041e24f81ee81b71da418340cd832a00f203dc2810852090421f813f0216041c066807b052a0a5c06d825d055e1f3a12ec13f087e0a04214807b02160a5409e810304d212c203dc34d01160ad408580cd04820a042148107020601ec23b844f0f5609e423e814502460974141849284bb12b43e4407b869a01ec14187ab0ea101ee13c831300f61944438873e80f708f4424825d00f604dc42643138ea61d1c05c80ca84bb02a417088e70246051423f84bb04ba06ec0e588f3006a1d0a066c24102160c1408182b504f20d340668137016e0d0407f430b86120c4a066c121019a041c045830b028a11ec22684e108ee0c4c18482a70ea90a06120843f02160c14083810301160ad413c834d093a194421582a709660c2c140859b08f61134270847706260c243aa44b3820621c2256c13b04f211f40a28123114209ac3f5428184f2041c081808b0e7e11dc227847d028a048c3e48281092721c43e54477804600fa185c08b0eae1f34011812106160512085c10b062e0c1a085c13f01160ad408581070206015c13c834d05fe1da439c8023007e113c23e859b028a1f0408e80dc87ff01642fb4241827e10fc0574201840209021f1c13b01c102be18b8360805302bc090810b005214c40a242b5827e10fc15a42b185620d8215ac2b1056a0d821b7c43b06c10d460b281d903090c9e17282a4801b0034009850e828318740a085d2853707840c54237846e0f5c23b42378aea104210dc4b3064d085616b8299053501fe2a9834f06de085424985610a3e150c0fe821b07fe084403f807b00da056c11b854f0fee05041a5854d0a6e12b4062835086df0854249851f06de086c01b8513095a09a41f18827042e20f228fc30f0ac10dbe10d8493042200d411c87da84370c6c18685610b66145427b821b06dd144e03f807b06950dbe01c803705660dbc2ad836306ca0e6c2ae436f86de156a249c07b00fe) (q (ReplayFast.packedGroup 6 0x22c42368459033e03b416b83a502c104d602087a9017a02ec1b54041800a003c05c878f009202f405d80d500821e640e981a703760e0439587a7026a0e1c3cf41358f2a00bc16d8457011a04d20ddc00f00821e640e9879501721e3c0ea879d03a21e5c11f80bb049e06ec3cf83790c3106ee00780850549069e05c878f001e01043cc81d50f3a07443cb823f03a61e540b18005010a035405688b108da067c07683a5074e058618f82c70f41010602087950f36089422840418a620102093c12d06f2047e2ce87928083010416a82db0f4601a62c1879e808304b4020872b079a1e9c15c87a28083001405c878f009203540078085011601043cf837911be149a020c2a506ea0102002c00f010a01c405c878f017a02ec06a80170036017c08f81270f221e7408483810ef6077c3d4872b0f321e540c98069000a1e7a007c1a70f52003c00d80170116058404381bb0f2a035410c879f01120e04002872a8433058405e80bb00d30a9420383f106fa1e9a007c7a70122006c00b808b02c2021c044800f0f3a06ec3ca802f01721e3c02480d5015a069c3d483790a620b6c3cc85810ef602a439587910f46047c3cd806908ba031c46c88a709da1e8411e80ed063e0f041d282c6834f003c1ce4161834e0582109c2ef0f51069e04782c4826b04d43c84161801e1e740b0879b04460e4a0b0c2cf00e6003c3ce81bb0f2a00bc05c878f0092035422e84591132133417787a902c20b943cf8379034e004c2aa85310f3215340fc41a7859e0a720b0c0b90f1e012406a82cf03761e5401782ef0f52116426687a105d61e7c1bc82990539003e0b082ef02c202f405d836b064e229c0b082e101721e3c09381bb0f2a02f405d80ad003e0e2c10987a108c6069c4328797063e003a109c16105c202e43c7812703761e5405d80bd07160c9c25c88a7015a007c38b8323034e1e5c216823f04c20fc4076821904260d8c1904323805e0e9421683f107620c8a231c02f074a0ecc191c3230f2d0ebe287879e8717143c3cf83af05ae1e82193c16105c202e43c7812703761e540178049017a02ec06a806908c60b4c168879f0f420e2c1934463817602f40b080b90f1e049c02480d503761e5401782e100d2006c00b808b059e021c243801f0f4623cc05187990e56064c2c6879f05ae1e841d78375088e1e5c1d981a6875f0f2c171c3af085a0fc2170c0170036022c044808f010e0b8c3d14161802e006c045816105b302240478087058b0b843d141618f520b1416c88610f3e0f8c0dd879506f200bc05c878f00920354093845d113208440c081610f250b6616d82d90b410b1620387a901721e3c09381bb0f2a00bc02480bd01760354056801f07e20da40d3879702c608fc231819f074e1e841628069114e03b418f8864858b0b3c16244638092035405684951162229c22b80ed05b60b6418f879f10e61e820ddc5470375114604580e08723007c0c341bb803e061206ac32d0376007c0c2832d07221ea40e780d487230cb40dd801f0a450e361c68390873b10c43ce436b86f61e9a196c79503961e740e68574864b0aa43d342df85aa0b6c16c87a30f3e1e8402a82de80771e440908211011201ac3cc808b007602ac3cd82210f3a171413d825f096e1134192429f82521134016808f038e1e5c2258009098e072c3ca858f12390046094802d011e04cc155844b089a132423180d10012004414f87a905da1e7c1698501038e0dd428942ab811e00fa14fc2d5039e11620d9c02f0f2e012c22584c702db1e740b3c1290f1a049c2b4415f8116037209ec207017a06ca09ac8f90f3504ae1d383c0823b074c0fa4095839600d43c68129042e15b413c825f096e12e4233829f00d1024e44c84fc81171e9c045809185521e7a047c0910255022e0458092800f00fc003829c8117023c3d182d301161e5408e81310f22025409e81370f3a1e3c2de81cb042e0daa047c7a7011e0ae4395408f82ce023c049c13b0f19023e0458795042e020404780930f220a3c09a408f81161e5410b81cb023a020423584bb011e064c3cc88ff04f2097a047c08b0f2a0474040839d011e04d64828798825f0c9c3d0412d811e04ae1c0872a812704b4095832d0f19022e045808108d21e6a045c08b0f1a04bc3d483810126127c09a40d58a8a1e72049c78d011604743958135011a024c0af80d510da113c021412f8b9601bc0ae812e826b04c43c840938e56022c04681350f52172c0b287930f2e009c01e8451094210c4049879c826b1cac15581330116127c046811d026a00f4004816c826b00ac045811d011a127c29788a90f1e073c09a879c82bf1cac04587a506121e7c09b813105da1e3c3c887a9011a127c09cc52f0267009c3c9408b87020474040872b026624740c587930b8e1e5c10881950afe1ea402581c90f321e343cd85d3044223fc04587a30f2216bc048812b0b7a142a099c7a70e5600ac08e806f01020e141c487a90f3e0b6c2e6878d027204cc096879d0f1e1e440e78049011a115c4588651030a0d440af8797033a07a40fa87988ca315fc3c945cd827a04c42e645d38e561e6c0ca8799051a0a0c2e6c08b0f21172e04085238b1e061a097c12f02cf04f43ce412f8e56171c0b2879702ce0964291879102561e3c127812e8a4705943cb872b0b8e1e4c013808d007a) (ReplayFast.packedGroup 6 0x1043ca80050f1a035405681e303ba1e743cb8129042e23b2017c01300821e54007878f000a1e3406a80ad06621e84026802f008e1ea40f1879d02522372023c02f001e1e3c19887a1063e004c0208795064a1e7c002878d01aa0de400588e90f3a0e9c0ed8796805f021400980050f1a02b402f808f025a1e8c3cc813503ae074406b87a90f2e119426a80a6802701043ca83250f3e00143c6808b06121e94009808f025a00c43d18799010a0d6c09a81d703a20d2c3d4879706f213f42c580a680270c943cf80050f1a0c243d280410f2a003c3c780170036004c09081290f221e741c0835d08621cac3d4802f11e21e8c04b879912260a1c2a0402f86ba01c4042885f04da03dc0ac401380821e54192879f00261e7401781d503b6078c3cc87970f52012c0b183790a621102017c02f003a011c3d4402f80821e543cd80130f3a0c943cf802f023e0672017c3790ae9004e002878d00821e5406a80ad042e00bc00987a9003a142a009c0410f2a0c943cf80050f1a00b406a8379008e116426684850302004c14e4047864a1e7c020879506f20efc007878f0096013402387970f420b9c19882c7076a0e7a017c0410f2a003c3c783250f3e0214017804b009a1e5c3d081dd06620b1c3d483b506f20e7c023402f81661e6403880410f2a00143c6802d01aa116424280d30f5207743cb802f1125034e192879f01aa0de4298817e816701043ca83250f3e00143c6802d01aa075c0e887a90f2e0de4025889509f90106192879f000a1e3401680d5011602cc04281d903be074c0f087970f3a1e643d4804b025204b422f84d7014e03ac3c8804106120d2c1ae87a480830104002878d0166074c3cc812d03be1e7409480d281d702cc0ec879703c21ea402580d503a61e6409680050f1a00b40ef879d0252117c26b80a7098e11e4042808b01d5010605981d90f2e07843d4804b01aa074c3cc812d000a1e3401681df0f3a04a422f84d7014e131c23c8085011601043c880eb84f604a41a5834d0289029e007878f064a1e7c18f83310a421e82020c0b303b21e5c02580d503a61e6409680050f1a00b40ef879d0252117c26b81e10f520214007878f064a1e7c02083090f4a0d74053885f0f420c7c29040418166074c3cc812d000a1e340ef879d025207643cb804b01aa02b400f8040818704a41ce40b3801e1e3c06080170036007c0c2818712860dfc3d340a785ce1272051c00b0f3a1e6c14181f6803b003c3c7801f009601343cb87a105d20ecc0d480fb058d0036485800d0541003e00780a70f5200743ca80050f1a049402483250f3e035405680170036022c0eb82e10146021c05487a305a6058428540a3814e084a007c0050f1a00743ca800f042e028a007c799001e028e3ce80a70ae9003e007812d014e1ea400e8795000a1e340928049064a1e7c01680d5003e022c051845708ba146409580eb09aa12ec1848797047a1e9417781a9074a0ecc3d0829905820c7c1a5835d04be09ec3c840a3864a1e7c002878d002e006c04582cf05a6021c3d180a30b821cac1478790801f04b405387a9003a1e54002878d024a0c943cf80d5015a02140f181dd0f3a1e5c10b823f001e04ac07682d7063e1e841e382c6814f00743ca80050f1a049402483250f3e0b6c08180a7010a0c943cf801d0f2a0de4002878d024a02b404581d103aa1e5c3ce80b3047e085c184851101861e94241808f08da1e8c2e180ec814f00c4192879f05b600743ca80050f1a049402480a70207049c3cc40a7800a1e3400e879501861e6c10b879d064a1e7c16d812501aa0124016845f09a61174276845708da029c1bc80ad01160a0c13b823d078203b41d2831f0e3a1cac0fc88ff00e61e8c16388db0f41030e192879f05b600143c6812501aa0124056850a814f0c943cf82db000a1e34092804901aa02b4108850b0063005c00d808b05b1007600f801d006204b438d879880630074053801f018607640ef81d30f2e1e743cc80310255030e00e8390814f0c943cf80050f1a005c00d801f01160b3c16d82d30f521e8c0f080a711e6063404380a300761caa00ec01f003a077c2a28184803b001407280c3003e1e9c00e808f025a1e8c3cc88c503a60ae447f8207045a1cac146808d0f2100763d3837f002e006c00f801d0f3208a4462401d800a1e341ba879d0f4e0e143d4837f003a00b4192879f05b6049406a804908ba13b4095879701d608f43be83a5078103ae192879f000a1e340248125015a035444183090f4a00b422e84bb08ae11b4222825b01d61e4413c8103119104ae192879f000a1e340248125015a035444183090f4a00b422e84bb08ae11b4469823f11ee040c222827911921e4200ec3250f3e1ea416d80050f1a0494024802d01aa02b400f8211003a1e64096818506a2115c22e80850f2e11b4276823f01da0c7c25e82c702561e820cec8fd0f31058610b839c826b00143c680170036022c45b80a90f3a239c10b8794803b074c00f801c8083220c018c2110311003e23984bb092e11bc2428163042e06740bd81e711ed001602087a9026a0ebc00780410f5207843ca800503ba1e5c03881d70f3200bc449821108a100be0c98030800b003c02087a903c21e5401780b90f1e078c3ce81dd0f2e08fc0b181d70f3204b40028085009203540568483090a)))) (q (q (ReplayFast.packedGroup 6 0x1403380650112073c09987a9007a112c14f858680171e6c00281cb0f3a06fc0ce4009800a0cb40028067000201ac1c0872b011600243ce81c10b8a1e643d18011002500260028067001d001e0028001014a1e640e0879d037a1e5c0e187a9037e16643ca4005800200141c180050702002400080ab000e01a2004c005000e1e7c000807300e2022c16f87a9115a1e9a003c00d0f1a00041c082d305b61e8c2e0800b0f51001600280070f2a0024007c545001a1e34000808900e20e04395818503161e4c0ca87990f4e02a405283890f461e443cf801500050026006878d001200ec00280070f2a003c00c8799000215e42e04009800a001c3ca8009001f012c02487970f1e05942bd4007800a00343c6800101120e04395802b0e2e1c6400e8279000e112c227802708fa1e440908143028a131c19e8049021d001e003800e804f0a143cd401d803a1e640038005004e00b4000800d0f1a04843c885c10af20012007c0010112003a016c007001300240004027801a1e34000808907021cac025804900c61e5c3c785bf091100760038005001a1e34000808907021cac0528791024212243cd82110506006402580490a6d0066006878d000202943c88121001302241c080410e55001e1c0872b03221e4a002c00d0f1a000404483810e561e740028795042e001a002c0090f3200143ce801387021cac3c98027000200343c680a90f4604a4044802b06a21e5c0e3844d055500261c0872b00620e043958133001a1e343ce812907021cac0158001011222a43c98005001a1e343ce83810e5606540048795042e15ca004c0cf000b00343c6879d0252000404483810e5608440098795000a00243c980190f4602a43cc80d1113a02c2002c211001a1e34094800101120e04395802b098e116423c8467003200343c68129000202241c0872b0056001404587a30b8202a43c88799114a09ec222878f01fa050a00cc38100221caa009c211000202241c0872b000f16b43c94001800200bc3d180190f3e00e4003800d0f1a04a4092879d0f1e0144084854a8003007400380130f2a06fc1c0872b032604b4015802d08b2010c1ba8000808700643cf804d025d00b61c0872b000e004c0168794807704843c8401d803a00bc3d1401d800e004c3ca81bf025a0e043958193001a00743ce80190f3e00e416a82d10f521e8402a8108805f01a400cc019000e004c3ca81bf07021cac0c9812d0116025c01782d30f5200ec3cb805303ba021c01a878d018614d4020403b80261e541c0872b000e025c3d4803b0739010601588908077004c3ca816300960b4c1c0872b000e06fc0c9812d00560014045816708b21214022817a8027001c00981e10f52005c2a44031832a1e4a009c0130033005c3d140138f4e001c00983850a95004e00381e50116159410984fa800f1e6419287a7055e238c3cf803b01161e8c00387a100261e5c029845511ce1e5400c80350f1a0e043958031018e072c0204031824204a401840138f3e00ec1c0872b0f46001c3d088db09a2226402380130f2a071427e8043018e08441c9878c8027011c0cc879f00760e0439587a3000e1e8446d84cb09aa238c3d3808b006e0f940e980cd0026239c1dd84e90f5201440e483a70a421e3c06380e90b51011e00387a10f3e1e8c02388c70f29011e01d83810e56071406388d102d9001e3cf87a305a60e04395808f11c600ac002808b00aa239c3ca800700321e5c0fc88ef03aa1ea43ce816d038e121428880458422085c0714019811615b422a400791c6022c02a88e70f2a1e7c169808f00760e04395802b000e1ea40eb8087003200d43c680430f2e0ecc0d48269012a1e72021c2d307021cac047802b0f360a0c3ce816d042e071c24284fc800f0b4c1c0872b011e00ec01581cd0f360a3414187910f3a048c48887970366071c2668006808315343ce403180621e7201dc11d0f2a1e9c46b87a906f20242018c2870f2100be1e6821280231e6c108822504421e34008879c805b064c096844d008500763c681290a3d005e15787a6802707841c284fa801f0e04021872a801b00140af400b8f221cac005800d0ace1e62005c00f0116002c0eb88f2801f01543d087a705ae0ab43cf400d806e00343ca400b8f221cac3cc800b059e022c043800d0f2a10c401d879d04f61cac03080670f4e1e4c1c28107108a1542006c28f0739002e0f081e30f2a0a3c3ce4005864a1e7c007878f017e030400282cf05b60b5c3d487a106620b8c1634005864a1e7c00687a9002e0e0439580050f1a03540168013001600c400e80c3113d005e00687a900821e5400b801b005e1e441c082a70e56064c3cc402f801600343d4801d0062004c002878d01aa02b409085b6801b002c0188013001e1e3c192879f000a1e3400b800d0f3214343d1802f0f22000c022872a805f002c0068799002600143c680410f2a00c406a83250f3e0de4051400d864a1e7c020879506f2002c0188013000a1e3406a8017003614c400681210f220e04478872b012e1e8a005c01300821e54192879f000a1e3406a802f00be011c3d4837900161e740ea81db0f321e5c29883cd088e1e8c24584d3122e0b743d0405f810a004c0208795064a1e7c002878d015a017c047812d0f461e6409a81d703a2035c3d4879708d60de404940478026) (q (ReplayFast.packedGroup 6 0x1bd202fc12b033e1a5a00fc25104d20d0402f803111aa03fc00f883301b900c611c8030811f067404786970242109429c83fb0d49023e0ce8197081a0fcc047826b0a520d0406083bf025e04241d180d50342003608783d9001a012432040d58d8e07a40ac408f832e067421c8155023a057c1a180c1068a0354047411d881a0e8c08e811f034315f40cfc6c702de1c8c29c419d84d20304009840d004f08e401888e5004d03061e180c0832f19641a086ed0dde0fec0614131802204c429c418d87b61414252880680e707a4039418780c213fa068c25504720a4202ec0d100b903ee10180fb0491061621281588303140c0b68766811f0c5c04740e38f560c1a02ec05d015f053c05780e282670acc099417f8d220cec34640d38346034a0adc43910ad046e1fe84110a36112403940d9882214542528577100e046c1ef8538812b247443b407788120362027c15b0129001603a805300d601dc03c84fb02ba013c002825d0add036613a80d9046105ee31a82bf0c5105b6281876f031e1de20b3c2f30bc1056e0f6815a80c70da41e18063070e0e7a0b1c671002e19da043c3c7078a021a0b0c17d000d054620383c30866054442e414382861a9a07bc42f03f603da0afc43904da0f220adc1e90d9905661f9850882a30f0c1b482a305ce01041cf408f811e0d820a2c13f06ad050e19a833b0d3d027e04f82b08273108c21286c4808f07a402341379256110a026c5b10099042e1d5810a804b0094124413187ae04c2085c10b086504d61fa847682670abc1b0413187ea1eb2097c423084a1c0a056c2a306d212f202cc059037100962ab822a8047008c2cb876b0326205a011c823015a200a000c02500460002094c5ff066e180a049c093115503ce094833f01e504b6096833f066e193a096c64d06721b3a095c701067e1982091c4110a2a145c27b81228253194c19b865481df0cfc29e40e185fa24c206fc66f09c205c435a40bb8f8e1742046c0df01c202ec077401187aa0042001c08d0005049e21f887e824b090c1224049884a0122091c3f50369043e212847081bb212406e40f386721b9a057c14f0f6202dc057406f80de03ca084c10f067e0422090c649067e1a8a08fc5d5067e189a08ec3fd07f21bfa08dc11b067a0cfc37b409181221a8419e86448237196c19d865c821b0394086410f8cca0cdc331410986721c22083c0e500ae02ba045c4090115040e48c84eb05f1039e21280e681e70524079805d015d03f63f38686801f1f0c274877f001d03ee2ab8230818f09c406340e788421c1a05cc0b907e1033604d80cc80d3039c17d806881ef10fc0a7800681eb248428a40f1880e1652076c1a5086503ae179892481d307ec08d40e3820202ba022c253040609c4078892f1259004e1a084090f86004c1a280fe806700cc02240dd8066214206bc0330f750356019815081a700cc07a40d180660992067c033127102e6019893a816700cc10440878066021a047c03305e90086019802080ff0da41e183ba80730fc40198902806f16d42618868804f00cc13484b1004e00c42e783e912260684047403588462152019c07f016600cc01b8035017208cc2a185530a7609cc2b88039019e0c2406887d0819f00cc05980b9046601fc1398571019e167a01cc039006e1ffc068c1730ab5033e03f83190165033621f82550901030e211853880fb1d244008821032a1dc2036c1910fad00ee3f8875f03221fd2019c0c3069e033443a80b9018600cc12c855b0a76153c20b83a10aba07b41b28433077e0f4428284f70e4e150a019c0c30ab602e429d854f00fa01b401b8035006614fc0f881e702e209743fd880f082a0e842ae857109ba087427b803a819b100406140c784a61642061c23b0171030621b88c2817f0d94460837081731614059c5610aa60fec2ad84db0aba02cc3e9855e816700e401b80b186d20f0c1cf40ad832a1dca013c25104d2212401340ab87f20ff434a40a787da0fa41f7839b0a0e0e52052c80d0832205a051c47f091d025e1fd8538812b19ec0f5869c812704c41b040918676191a047c26904a2091a045c8cb0461020e21184250dbd01ce17983d280e30f0c1db406984360802020c3690081004e103801280cf09544094065866e07ba031c3690501002e198800a80c3077c0c5405f84a22072026c2a50575012e18c80dd016a02f418340498672039c18e4047920e1042022c3470692021a021c059067e212c0dc404187861d341dd403d814a056a013c269004d00ee24684bf032e09f40bb85a4805f05cc017403188720944189402f87ee249a016c17509ee129448f400385a6000a015c1ff0419009e21c829305220a9c219401d8106246a00cc019003a1d740c887f2803b06540c7875a80331fbc3ac81930fd9005e17983ce802b1bbc34386bb0e421bc2009c7c309d2098c05c891d046100461ee884e801f169c205400d87f618aa002c0050f7a1ecc0d587b8801704dc48740098aae1f62003c255052900160028831035e2062002c1b1035a202a000c0070422002c3ca800d0f1a001400087930b3616ea003c381000e00040048017015500260058795000a00343c6800100121e5c2cd87928013003c3ce800b0f2a0024006878d07021cac000808902ca15ec09c878e801f000405487a3001200343c683810e56) (ReplayFast.packedGroup 6 0x100c444407380e618541a08613015e09cc30b8619014e1842039c0730c2102ee0ba80be80e702ec30c8617015217b4390841d00e502ee15a80af8c2e186c00684f50bd902a605485e106760cdc2f283410bc502ae2f4800d0bce005c11b40a98bce003400b847a814f0cdc211813480a7014c069406f83da029a024c06f0091027604e8126806b0e941fb863501420bec01a400f861a0c5c18d800f0c7218a41aa84f1089218e42fb80730bd1003e1868317001e18dc31685b30a2a003401685f2801f003c18680a9061a003c1fd840f0a3a13cc1aa800d06161782054c3fb081e147427983550c4d003e186800f0c49024631b86170c4e0cec087400d801a181a021c7e304e2080c2dc80bd0115004621c856a801b0034305804300220242053c42706561314178827f027e0dba048c00d0c1610d42008605014e1724006831b0c15003620685ff0122181419d800d0c1502463058601068202441fd80c30c05004600882730c1100461fa85eb0682180c0948011084604da053c933069a17f41fa85eb0152029c12c874f077e2202054c5eb0bfa07ac21184250c0617ec0638157017607cc38f40a78fca176a051c4f9094d010e2ed80a3008617e421c86070bd6005c445860903d205e420f84dc81470014305400f801e104a050c17b0c7d026e3d987b503221cd204bc62907fe175a00bc0170135023645f88eb011902462ff812906760d04302404f91ca024201fc1f3009e00fc05080a309ea025c0f581e90d01028e027803f0142028c0f9823b101a07b411b86b4814708dc33440a1802e00fe01f81f30476203404dc5f50c0e05bc2f34003902a204400187d4809f07cc027805f012f08ec4064091887207d406b893480070c24001406d863e0b0a009c1ff02de201c0f48012806301b4011402584a213a40d18203060a00c4131802508120242012c26304a2080c012409184a2024204ac1e902f20ddc2bb40918406025407d4047808e063444d404d83d20132047c17310b2126443d84f9100e0f84393404d82de066c47a893c807f013434d81e90d950006000803e810f02cc127407b83c201ec1c68385043e029a041c0df09c21b940b786ca80ff1c4c37e81790d5901be0f481ed0bdd01b6036806f00fe063c0b683090e8501fe3b383090e8101be2818195032616aa036c06f06121f54036874480ef0504316403d919e00f2038c1d50e9d01be0b6881080cf018414d874e80bf11842fb405d85de116a026c1ed03d619e2024c5d903d6177a021c31b110900ce08a89370e9d00c648e8115048d009e07e87e702e21aea00fc3ef040a081c18380cf0195005e00885d902e617aa009c4a90946126c25781b9020e0e62008c1751251003e28e84f306a900361f9812307ae0f54491400b840e01da003c42901d10016006800b000a001c29440058016001429481d703ea028405481e5077e10341d1804d061a241c2094005801600342948005000f0f0c0074005801a002c135843900ce14a40038149081a0e8c0028087001d002e006800f001a002c218840d078e095421c80d103ea052c3fc400b801a003c005800d08721034009826d04d2005c11c8151081a0e8c0088729028602ac29c401180c20e8c008888f028d005e13484b304de02bc1a18239019a0172009c43901a210cc46a88e50696046407b80ae80170034005800f877a056a005c439001a01bc12a840d0682003c1368269096608e421783470066040c0a582970b02026c08b832f0016004c1d18011103621040b380a2802701c4085807e80230e8c0c3400f881a00341a0843901a210cc20383a302fa08e41f1872910360e5c05180db0d1e05fc267400d801a004429483bf001e004c00b830b012213d40b1866d08921cb200bc3f30cae04c405180170cfe017c341401782620fcc013817107aa03ac35b401380920042007c011001a0d040078013002e13d409686730272025a00bc00d00220d04007830b002703cc041813100261a141fd801e802705c404b86b8801f0d0429480130786003a008c00d0022005c185809109ea19ac1fe8122802f195c00b8131011e05c40214017881a005c344867d0d060bcc1fe882f03ca00c200bc657002e09a412884390d621af435b83fd0f0a0bcc28e882f09e6079414a8145061e1ae2047c67f0b1219f200bc171026100460068017002203041a084f5025a19b42c4866a8023005c008867f0cfa1a0c321842501dd004600b800d008605c400883410db6023a060c30b0019023e079853880870fcc35886b30d6e192c3c2833f01e9009e29c8131084a05c4113401f81e6030c3434017881a009c00f400d87e6003433380430a520efc02480170d5e1a5c351805f884a03aa00bc3bf0cce0fcc047805f07aa0354295810f0892028c0b780170da1017e2068667077e023c02f83a30786039c29c405f8cce15f402f408f8d7e1b840f48184809314a4204825109d204943e14043801a0fcc02483d507fa1be4349865f0d82036c0f480428093179c02480d90be9012635f868b0dd61bcc36e81e9023500361f9808f032e03042948341077e003c00686970c921a9435482fb00910036084870f07e603540068538801f09ac101800f002503060cb808f081a007c073811d018214f434940c181ce03fc060411d8682042207fc53d01b6043a060c12b0a7a))) (q (ReplayFast.packedGroup 6 0x640088021003e00cc118803906da09c406480b700260eb4023842a80330c0c00b80410016009410e822f001e000c026800107e2018c1b682b710c20e3c03c88e5019e0062005c00f000601d400f800a8007005c007804d00820884024804f111a0c0c00b8041001e01341108049009e22340018015065e0e1402281e101da05a40b28051000200ac029842900da0ee2001c017001e01341108049009e23ec15b804100560094000803f006e089400e800280ab005c020822302760092003c001000e015444b8112806f005c11082ed009100960008045004900b601b8017801e005a002c02d0009015603880048087029c002403d80860012003c0070079005600a800480a7001c04c4051922a0012026c5590009012e445800480931d3c0024047800e095a022c435000901062028004807f001c0ab403b800e188201bc007046900be003861c802f14b40024007800a0c6c0034003800a001c0f98049002e1d8c3f780030149009e002800703e600660548005000e055c00c400180020012010c051005d004e009802700410096012838e806b219c0094033881202e2017c055002500b621a891501da02041c7402b80220c1a014c31f0201004e1998012804f0c04009402383ba01da00ac0010089004617e801280030c6400a855905520d14025802d005202a4011874f077e14b42ac82b7068a001c21d840d069a0d7c3ba8153002201ac044802f070a24dc03d891d11f61da404380270bba12b40008314804f001c1a08013084604b401386b50d7e0fd40374027804e020c361802b0d9500be00383450052054c03580230802007c11840298152008c3a7852d0ab20adc1a2802d027e1dd40a680290062001c30e874f077e00dc2f840298e9e24541c28028805b156421d8132804702a42968559000e07cc2998221056e0d04206834d0482008a014c033030613ea013c3f704cd000622980008023024c1b04005807e0014008402585de10ca005c2750016022a00ac00706a5004e00a8013007d00560068013002a1b5c356871103d2023c0cc802d091a24fc0bb80250dfa01fc2718715078602b40584025811e0664274870503fe01342d18715060a18f200ac015004e08da00ac6a90da605bc0238493077e14a437d4013886a0c6c445800700261b8c34381ed0029004e18d8007002622d443c86c880270c6c003861f086a222c18d80070026230401286d50e1a05bc1b940258636230421a888b000e004c3d786328027004c33a4015802a230437140138d521aac05d86988023004c31c800d07ee004431f86290676108421384ab004a0bf401482bd0666003c277803b018a240400d4029802618e431480110c7e108400683f705910096008802f0c7d004e00880130682025c05086290bae0cfc31f863b00be0d9c2484013868200440148623029e0954314863510fa0284009811700ae0b3426c84e5108618c2009c0110c7618fc07280130146139a009c0110c6a18a431f83290c61004631d800d002600943078035015e017c3ef84750932017c2fb80290c4609a412885d7001a18a404b833f036e01640cc81e5049604340084035804a183c00985d70052188c21c80350786101c21982590c52003419f80410c720d0431a80690c61010619f842507ee0bcc1ac878100a6041425a8200806b0034012860f03fa0102012c0290c46003418280250c7a01cc0ff85a30bd1004e0148623001a00d403981ff00260c14020c63d0b4602aa009c00d0c1e17dc009863d012a17a2009c5f7006a01cc01486230872158c1b483c3080e10cc12c801301ae01741738040802700340a58013015500d601486230872003413480250c1e07f402f859301e218f2017c635084600341fb862910fa149427280650c6100a631d800d005221f431a8423005e17a2014c629068218e419d8279001a00d417e805b001e0c1c0628781005202ba02dc00f0bae18a41a086390676003427780c5041e025c08840358c760fd431f86390c520cec2108427095618a431c833b0c7e18c4007803509de038406280b7019603e400d405387ea109a027c385126d00a6129820b01f2014c059824c8037003445d8072800f2214003843d009d001e2968559056e105400d8885017e09540468029015210f4154803110ae0a3414187e1000e0c0c067816b01ba005c00680730056024200dc52d0052006c17e886f00b60a0c46b874e80b7006c21e83e7083602fc44283e3015210f415b82a90062013e0538066803714b401d80bf110a0f8c054843d060e23ec00d80e1009e029c0608189017a00c2027c33305060a241d4874e80370c1c065801b11f602fc44283e3005202a421e840110de106c0ae80a705520624027803080771da40714029887a01f4099809f087a01f41b082f7110a09cc054841b07ce0c1c01d8029013a016a01dc06111f60622014c03b0052026a03ec52d0516221413980c3013e031c3c4818b031202140b483bd09de01f204fc43d013d031e442852d017e02a41f1828d006210f406040c3829e14b41468885087a02fc1f182730152027c47d81890062030617588610742218a05fc0a9110a003431781730c1a07f410640bd856e156203ec29b108a12f2030c06102c101de1d883ca8047008c0c080310622137c264821500f901c60eb8070803300640188076814f) (q (ReplayFast.packedGroup 3 0xc401784c10be10006007804d056e005c005886104460004001800f004d002e0058011000a000c00788cb0b720c1a008c01700060104103813d0461002e0028003001e01041f6823100aa00aa004c003001e0134020820304e200f4028804904620fac1bd80230011001600980c9002a002c062800d00e6006c25284bf00220014010801904b20b2c07280348033003c001801f0115001600080450082006402580048033003405480010031004600a801b094a12fc00680730152000c00083ef0022022c00cc259117a00ec19a87808027032c001800f009a000405a82b70552009a005c00f00060114020800b045e) (ReplayFast.packedGroup 1 0xb400780450086002403980a9001a00040028003001e0134015830705fe002c1548055056e096413a8029000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14871 : (runProg 6 (evenMask 217) (s14871,get4 s14871 0) p14871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h54 h56 h64 h76 h84 h86 h90 h98 h100 h106 h107 h110 h111 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u34 := (R u98 Z1712 98)
  have u97 := (R u106 (R u100 (R u98 Z1740 98) 100) 106)
  have u102 := (R u106 (R u100 (R u98 Z1749 98) 100) 106)
  have u114 := (R u106 (R u100 (R u98 Z1752 98) 100) 106)
  have u66 := (R u106 (R u100 (R u98 Z1753 98) 100) 106)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u82 := (R (R (R (R (R Z916 u66 66) u84 84) u86 86) u90 90) u114 114)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s14871 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z7495 u82 82),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u57 Z1248 57),(R u127 (R u121 Z3045 121) 127),(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107)⟩,⟨(R u71 Z330 71),Z1633,Z3498,(R (R Z5075 u84 84) u90 90)⟩,⟨Z651,(R u121 Z2128 121),Z3823,(R (R Z5536 u102 102) u114 114)⟩,⟨Z943,Z2644,(R Z4226 u86 86),(R Z6837 u52 52)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z7582,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1372,(R u62 (R u57 Z3129 57) 62),(R (R Z4831 u12 12) u76 76)⟩,⟨(R u71 Z366 71),Z1791,Z3550,(R (R Z5141 u84 84) u102 102)⟩,⟨(R u7 Z710 7),Z2304,Z3866,(R Z6359 u82 82)⟩,⟨Z1064,(R u100 Z2700 100),Z4394,Z6895⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z7761 u28 28) u52 52),(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1470 u30 30),Z3318,(R (R Z4904 u84 84) u86 86)⟩,⟨(R u65 Z431 65),Z1897,Z3616,(R (R Z5216 u86 86) u114 114)⟩,⟨Z774,(R u127 (R u111 Z2430 111) 127),(R (R (R Z3984 u12 12) u76 76) u86 86),(R Z6750 u82 82)⟩,⟨(R u7 Z1137 7),(R Z2851 u63 63),Z4631,Z7038⟩⟩,⟨⟨(R u7 Z306 7),(R Z1579 u63 63),Z3415,(R Z4973 u114 114)⟩,⟨(R (R Z544 u76 76) u107 107),(R u111 (R u71 Z2012 71) 111),Z3727,(R (R Z5334 u90 90) u114 114)⟩,⟨(R u1 Z814 1),(R Z2506 u110 110),(R (R Z4042 u12 12) u76 76),(R Z6794 u82 82)⟩,⟨(R u71 Z1174 71),(R u57 Z2946 57),(R (R (R (R Z4757 u12 12) u76 76) u84 84) u102 102),(R Z7308 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z7508 u82 82),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u121 Z1279 121),(R u127 (R u121 Z3057 121) 127),(R (R (R Z4794 u12 12) u76 76) u90 90)⟩,⟨Z334,Z1643,Z3505,(R (R Z5081 u84 84) u90 90)⟩,⟨Z657,Z2198,Z3829,(R (R Z5726 u102 102) u114 114)⟩,⟨(R Z967 u84 84),Z2649,(R Z4256 u90 90),Z6874⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z7595 u28 28) u52 52),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1377,(R u126 Z3208 126),(R (R (R Z4857 u12 12) u76 76) u102 102)⟩,⟨(R u71 Z370 71),(R u100 (R u98 Z1847 98) 100),Z3568,(R (R Z5166 u84 84) u114 114)⟩,⟨(R u7 Z722 7),Z2320,Z3875,(R (R Z6563 u28 28) u52 52)⟩,⟨Z1075,Z2748,Z4408,Z6900⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z1496 u125 125),Z3335,(R (R Z4915 u84 84) u114 114)⟩,⟨(R u106 Z473 106),(R (R Z1945 u34 34) u54 54),Z3642,(R Z5239 u86 86)⟩,⟨Z787,(R u127 (R u111 Z2443 111) 127),(R (R Z3992 u12 12) u76 76),Z6760⟩,⟨(R u7 Z1145 7),(R u127 Z2869 127),Z4655,(R Z7178 u28 28)⟩⟩,⟨⟨(R u7 Z317 7),(R u127 Z1583 127),Z3427,(R (R (R Z5057 u84 84) u86 86) u90 90)⟩,⟨Z615,(R u71 Z2019 71),Z3738,(R (R Z5366 u90 90) u102 102)⟩,⟨(R u65 Z853 65),(R u121 Z2544 121),(R Z4080 u102 102),(R Z6800 u82 82)⟩,⟨(R u56 Z1195 56),(R u121 Z2957 121),(R (R (R Z4766 u12 12) u76 76) u84 84),Z7328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z7515 u82 82),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1341,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z4815 u12 12) u76 76) u102 102)⟩,⟨(R u7 Z341 7),Z1654,Z3515,(R Z5095 u84 84)⟩,⟨(R Z678 u30 30),(R (R Z2263 u36 36) u42 42),Z3854,(R Z5826 u114 114)⟩,⟨Z973,Z2657,(R (R Z4292 u90 90) u114 114),Z6886⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z7641 u52 52),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1393,(R u127 (R u111 Z3257 111) 127),(R (R (R Z4874 u12 12) u76 76) u107 107)⟩,⟨(R u1 Z392 1),(R u100 (R u98 Z1857 98) 100),Z3593,(R (R Z5193 u86 86) u90 90)⟩,⟨(R u111 (R u71 Z740 71) 111),(R u111 Z2336 111),Z3879,Z6719⟩,⟨Z1088,Z2758,(R Z4524 u102 102),(R Z6955 u82 82)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u126 Z1530 126),Z3357,(R (R Z4931 u86 86) u114 114)⟩,⟨(R Z514 u12 12),(R u7 Z1981 7),Z3649,(R (R (R Z5262 u86 86) u102 102) u114 114)⟩,⟨Z804,Z2467,(R (R (R Z4006 u12 12) u76 76) u102 102),(R Z6769 u28 28)⟩,⟨(R u71 Z1158 71),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R (R Z4735 u12 12) u76 76) u90 90),(R Z7202 u82 82)⟩⟩,⟨⟨(R u71 Z321 71),(R u127 Z1592 127),Z3446,(R (R (R Z5062 u84 84) u86 86) u102 102)⟩,⟨Z628,Z2030,Z3761,(R Z5392 u90 90)⟩,⟨Z877,(R (R Z2582 u52 52) u54 54),(R (R Z4128 u84 84) u90 90),Z6812⟩,⟨(R (R Z1229 u84 84) u86 86),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R (R Z4775 u12 12) u76 76) u86 86) u107 107),(R (R Z7409 u52 52) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7520 u52 52) u82 82),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1359,Z3117,(R (R Z4821 u12 12) u76 76)⟩,⟨(R u71 Z362 71),(R u1 Z1672 1),Z3530,(R Z5119 u84 84)⟩,⟨(R Z703 u110 110),(R u106 Z2280 106),Z3861,Z6031⟩,⟨Z1023,Z2662,Z4342,Z6890⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z7723,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R (R Z1444 u76 76) u84 84) u90 90),(R u127 (R u126 Z3294 126) 127),(R (R Z4887 u12 12) u76 76)⟩,⟨(R u65 Z424 65),(R u100 Z1863 100),Z3610,(R (R (R Z5199 u86 86) u90 90) u107 107)⟩,⟨(R u71 Z748 71),(R u62 Z2358 62),(R (R Z3976 u12 12) u76 76),Z6732⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z2770 u125 125),(R Z4548 u102 102),(R Z6980 u52 52)⟩⟩,⟨⟨Z267,Z1553,Z3385,(R (R Z4946 u90 90) u114 114)⟩,⟨Z531,(R u7 Z1993 7),Z3671,(R (R Z5292 u86 86) u114 114)⟩,⟨Z808,(R (R Z2478 u47 47) u64 64),(R (R Z4022 u12 12) u76 76),(R Z6779 u82 82)⟩,⟨(R u71 Z1167 71),(R u57 Z2940 57),(R (R (R (R Z4751 u12 12) u76 76) u84 84) u86 86),(R Z7238 u28 28)⟩⟩,⟨⟨(R u71 Z326 71),Z1606,Z3469,(R (R (R Z5067 u84 84) u86 86) u114 114)⟩,⟨Z635,(R (R Z2080 u102 102) u120 120),Z3778,(R (R Z5458 u102 102) u114 114)⟩,⟨Z926,Z2632,(R Z4162 u84 84),Z6832⟩,⟨(R (R Z1233 u84 84) u120 120),(R u57 Z3020 57),(R (R (R Z4784 u12 12) u76 76) u90 90),(R Z7489 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7497 u82 82),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u121 Z1274 121),(R u121 Z3046 121),(R (R (R Z4791 u12 12) u76 76) u90 90)⟩,⟨(R u71 Z331 71),Z1637,Z3500,(R (R (R Z5077 u84 84) u90 90) u102 102)⟩,⟨Z652,(R u106 (R u98 Z2171 98) 106),Z3824,(R Z5560 u114 114)⟩,⟨Z954,Z2645,(R Z4235 u86 86),(R (R Z6846 u28 28) u52 52)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z7584,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1373,(R u62 (R u57 Z3130 57) 62),(R (R Z4836 u12 12) u76 76)⟩,⟨(R u71 Z367 71),(R u100 Z1797 100),Z3563,(R (R (R Z5142 u84 84) u102 102) u114 114)⟩,⟨(R u7 Z713 7),Z2313,Z3868,(R (R Z6395 u52 52) u82 82)⟩,⟨Z1067,(R (R (R Z2714 u84 84) u114 114) u120 120),Z4396,Z6896⟩⟩,⟨⟨(R (R Z166 u12 12) u36 36),Z1487,Z3319,(R (R Z4905 u84 84) u90 90)⟩,⟨Z436,(R (R Z1919 u97 97) u102 102),Z3617,(R Z5222 u86 86)⟩,⟨(R Z779 u12 12),(R u127 (R u111 Z2435 111) 127),(R (R (R Z3986 u12 12) u76 76) u90 90),Z6751⟩,⟨(R u7 Z1139 7),(R u127 Z2862 127),Z4644,Z7055⟩⟩,⟨⟨(R u7 Z308 7),Z1580,Z3422,(R (R Z5006 u102 102) u114 114)⟩,⟨(R Z545 u107 107),(R u71 Z2013 71),Z3732,(R Z5344 u90 90)⟩,⟨(R u1 Z823 1),Z2507,(R (R Z4044 u12 12) u76 76),(R Z6795 u82 82)⟩,⟨(R u71 Z1175 71),(R u57 Z2948 57),(R (R (R Z4760 u12 12) u76 76) u84 84),(R Z7309 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z7510 u52 52) u82 82),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u121 Z1280 121),(R u121 Z3059 121),(R (R (R Z4797 u12 12) u76 76) u90 90)⟩,⟨(R u7 Z336 7),Z1644,Z3506,(R (R (R Z5082 u84 84) u90 90) u114 114)⟩,⟨Z663,Z2204,Z3830,(R (R Z5732 u102 102) u114 114)⟩,⟨(R Z968 u84 84),Z2651,(R Z4260 u90 90),(R Z6879 u52 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z7603 u52 52),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1388,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R (R (R Z4868 u12 12) u76 76) u107 107)⟩,⟨Z386,(R u100 Z1849 100),Z3570,(R Z5167 u84 84)⟩,⟨(R u71 Z733 71),(R Z2321 u47 47),Z3876,Z6713⟩,⟨Z1077,Z2749,Z4416,(R Z6918 u82 82)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z1497 u125 125),Z3351,(R (R Z4921 u86 86) u90 90)⟩,⟨(R (R (R Z487 u66 66) u76 76) u90 90),(R Z1948 u54 54),Z3644,(R (R Z5241 u86 86) u114 114)⟩,⟨Z798,(R u111 (R Z2449 u107 107) 111),(R (R Z3994 u12 12) u76 76),(R Z6762 u52 52)⟩,⟨(R u7 Z1146 7),(R Z2874 u120 120),Z4658,Z7179⟩⟩,⟨⟨(R u71 Z318 71),(R u127 Z1586 127),Z3428,(R (R Z5058 u84 84) u86 86)⟩,⟨Z620,(R u111 (R u71 Z2021 71) 111),Z3739,(R (R (R Z5367 u90 90) u102 102) u114 114)⟩,⟨(R u65 Z854 65),(R u121 Z2548 121),Z4092,(R Z6802 u82 82)⟩,⟨(R u56 Z1197 56),(R u121 Z2961 121),(R (R (R (R Z4768 u12 12) u76 76) u86 86) u90 90),(R Z7353 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z7516 u82 82),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1352,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z4818 u12 12) u76 76)⟩,⟨(R u7 Z342 7),Z1655,Z3519,(R (R Z5096 u84 84) u114 114)⟩,⟨(R Z700 u110 110),(R (R (R Z2264 u12 12) u36 36) u42 42),Z3858,Z5830⟩,⟨Z976,Z2658,Z4316,(R Z6887 u82 82)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z7688 u28 28),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1427,(R u127 (R Z3259 u125 125) 127),(R (R (R Z4877 u12 12) u76 76) u114 114)⟩,⟨(R u1 Z398 1),(R u100 (R u98 Z1858 98) 100),Z3595,(R (R Z5194 u86 86) u90 90)⟩,⟨(R u71 Z742 71),(R (R Z2346 u110 110) u125 125),Z3881,Z6720⟩,⟨(R (R Z1098 u30 30) u54 54),Z2761,(R Z4528 u102 102),(R (R Z6957 u52 52) u82 82)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u126 Z1536 126),Z3359,(R (R Z4941 u90 90) u102 102)⟩,⟨(R Z515 u12 12),(R u7 Z1984 7),Z3651,(R (R Z5286 u86 86) u114 114)⟩,⟨(R Z805 u76 76),Z2472,(R (R (R Z4014 u12 12) u76 76) u107 107),Z6770⟩,⟨(R u71 Z1161 71),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R (R Z4742 u12 12) u76 76) u107 107),(R Z7203 u82 82)⟩⟩,⟨⟨(R u71 Z322 71),(R u127 Z1595 127),Z3447,(R (R (R Z5064 u84 84) u86 86) u107 107)⟩,⟨Z629,(R u56 Z2044 56),Z3762,(R (R Z5397 u90 90) u114 114)⟩,⟨Z879,(R (R (R Z2586 u34 34) u52 52) u54 54),(R Z4131 u84 84),Z6814⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R u62 (R u57 Z2966 57) 62),(R (R (R Z4777 u12 12) u76 76) u86 86),Z7412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z7529 u28 28) u52 52) u82 82),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1363 u28 28),(R Z3118 u122 122),(R (R Z4824 u12 12) u76 76)⟩,⟨(R u71 Z363 71),(R Z1787 u36 36),Z3531,(R (R Z5121 u84 84) u114 114)⟩,⟨(R Z704 u110 110),(R u106 (R u100 Z2282 100) 106),Z3862,(R Z6195 u28 28)⟩,⟨Z1032,Z2663,Z4344,(R Z6891 u28 28)⟩⟩,⟨⟨⟨Z141,(R Z7732 u52 52),Z141,Z141⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),(R u126 Z3302 126),(R (R (R Z4892 u12 12) u76 76) u114 114)⟩,⟨(R u65 Z427 65),(R u100 Z1869 100),Z3611,(R (R Z5200 u86 86) u90 90)⟩,⟨(R u111 (R u71 Z749 71) 111),(R u62 Z2362 62),(R (R (R Z3978 u12 12) u76 76) u84 84),Z6741⟩,⟨Z1129,(R Z2771 u125 125),(R Z4594 u107 107),Z6988⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),Z1574,Z3386,(R Z4955 u102 102)⟩,⟨(R Z540 u76 76),(R u7 Z1996 7),Z3677,(R (R Z5318 u90 90) u107 107)⟩,⟨(R Z809 u76 76),(R u111 Z2485 111),(R (R (R Z4026 u12 12) u76 76) u114 114),Z6780⟩,⟨(R u71 Z1169 71),(R u57 Z2941 57),(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),(R Z7253 u28 28)⟩⟩,⟨⟨(R u71 Z327 71),Z1614,Z3471,(R (R Z5071 u84 84) u86 86)⟩,⟨Z644,(R u57 Z2095 57),Z3780,(R Z5482 u114 114)⟩,⟨Z938,Z2640,(R Z4171 u84 84),Z6833⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R u57 Z3021 57),(R (R (R Z4785 u12 12) u76 76) u90 90),(R Z7490 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z7499 u52 52) u82 82),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u121 Z1276 121),(R u121 Z3048 121),(R (R (R Z4792 u12 12) u76 76) u90 90)⟩,⟨(R u71 Z332 71),Z1638,Z3501,(R (R (R Z5079 u84 84) u90 90) u107 107)⟩,⟨Z653,(R u106 (R u98 Z2177 98) 106),Z3827,Z5564⟩,⟨(R Z964 u84 84),Z2646,(R Z4248 u86 86),Z6852⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z7586 u52 52),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1375,(R u62 (R u57 Z3131 57) 62),(R (R (R (R Z4850 u12 12) u76 76) u102 102) u107 107)⟩,⟨(R u71 Z368 71),(R (R Z1817 u97 97) u107 107),Z3564,(R (R (R Z5159 u84 84) u107 107) u114 114)⟩,⟨(R u7 Z716 7),(R Z2316 u47 47),Z3873,Z6407⟩,⟨(R Z1070 u86 86),Z2719,(R Z4400 u114 114),Z6897⟩⟩,⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),Z1490,Z3326,(R (R Z4910 u84 84) u102 102)⟩,⟨Z440,(R (R Z1920 u97 97) u102 102),Z3619,(R Z5227 u86 86)⟩,⟨(R Z783 u12 12),(R u127 (R u111 Z2437 111) 127),(R (R (R Z3988 u12 12) u76 76) u90 90),Z6753⟩,⟨(R u7 Z1141 7),(R u127 Z2865 127),(R Z4650 u114 114),(R Z7174 u82 82)⟩⟩,⟨⟨(R u7 Z314 7),Z1581,Z3424,(R Z5030 u114 114)⟩,⟨Z599,(R u71 Z2016 71),Z3733,(R (R Z5346 u90 90) u114 114)⟩,⟨(R u65 Z849 65),(R u57 Z2509 57),Z4064,(R Z6797 u82 82)⟩,⟨Z1182,(R u121 Z2955 121),(R (R (R Z4761 u12 12) u76 76) u84 84),(R Z7322 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z7512 u28 28) u82 82),(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1310 u28 28) u30 30),Z3071,(R (R (R Z4804 u12 12) u76 76) u107 107)⟩,⟨(R u7 Z339 7),Z1649,Z3509,(R (R Z5091 u84 84) u102 102)⟩,⟨(R Z676 u30 30),Z2242,Z3833,(R Z5823 u114 114)⟩,⟨Z969,Z2652,(R Z4286 u90 90),Z6884⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z7632 u52 52),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1390,(R u127 (R u111 Z3254 111) 127),(R (R (R Z4869 u12 12) u76 76) u107 107)⟩,⟨Z387,(R u100 Z1850 100),Z3572,(R Z5170 u84 84)⟩,⟨(R u71 Z736 71),(R u111 Z2332 111),Z3877,Z6715⟩,⟨Z1079,Z2751,(R Z4434 u107 107),Z6919⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z1498 u125 125),Z3353,(R (R Z4926 u86 86) u102 102)⟩,⟨Z493,(R (R Z1949 u34 34) u54 54),Z3645,(R Z5245 u86 86)⟩,⟨Z799,Z2454,(R (R Z3996 u12 12) u76 76),Z6764⟩,⟨(R u7 Z1148 7),(R u56 Z2888 56),Z4666,Z7184⟩⟩,⟨⟨(R u71 Z319 71),(R u127 Z1588 127),Z3443,(R (R Z5059 u84 84) u86 86)⟩,⟨Z625,(R u71 Z2022 71),Z3756,(R (R (R Z5384 u90 90) u107 107) u114 114)⟩,⟨(R u65 Z856 65),(R u121 Z2551 121),Z4116,(R (R Z6804 u52 52) u82 82)⟩,⟨(R u56 Z1200 56),(R u121 Z2962 121),(R (R (R Z4770 u12 12) u76 76) u86 86),(R Z7398 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z7517 u82 82),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1353,Z3106,(R (R Z4819 u12 12) u76 76)⟩,⟨(R u7 Z343 7),Z1656,Z3522,(R Z5097 u84 84)⟩,⟨(R Z701 u110 110),(R (R (R Z2268 u12 12) u36 36) u42 42),Z3859,Z5833⟩,⟨Z982,Z2660,(R Z4328 u102 102),Z6888⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z7695 u28 28) u52 52),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R Z1441 u76 76) u84 84) u90 90),(R u127 (R u126 Z3291 126) 127),(R (R Z4881 u12 12) u76 76)⟩,⟨(R u65 Z415 65),(R u100 (R u98 Z1859 98) 100),Z3596,(R (R Z5195 u86 86) u90 90)⟩,⟨(R u71 Z745 71),(R u62 Z2351 62),(R Z3903 u84 84),(R Z6729 u52 52)⟩,⟨(R (R Z1100 u30 30) u54 54),Z2764,(R (R Z4530 u102 102) u114 114),(R Z6969 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u126 Z1542 126),Z3382,(R Z4944 u90 90)⟩,⟨(R Z518 u12 12),(R u7 Z1987 7),Z3663,(R Z5287 u86 86)⟩,⟨(R Z806 u76 76),(R (R Z2475 u47 47) u64 64),(R (R (R Z4016 u12 12) u76 76) u107 107),Z6772⟩,⟨(R u71 Z1163 71),(R u57 Z2938 57),(R (R (R Z4745 u12 12) u76 76) u114 114),(R Z7204 u82 82)⟩⟩,⟨⟨(R u71 Z324 71),(R u127 Z1598 127),Z3454,(R (R Z5065 u84 84) u86 86)⟩,⟨Z631,(R u100 Z2061 100),Z3763,(R Z5425 u114 114)⟩,⟨Z882,Z2613,(R Z4136 u84 84),(R Z6816 u52 52)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R u62 (R u57 Z2970 57) 62),(R (R (R (R Z4778 u12 12) u76 76) u86 86) u114 114),(R Z7421 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7578 u28 28),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1368,(R Z3119 u122 122),(R (R (R Z4829 u12 12) u76 76) u107 107)⟩,⟨(R u71 Z364 71),(R Z1788 u36 36),Z3534,(R Z5125 u84 84)⟩,⟨Z705,(R u100 Z2285 100),Z3863,(R Z6255 u28 28)⟩,⟨Z1044,Z2664,(R Z4346 u114 114),Z6892⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z7737 u28 28),(R Z162 u12 12),(R Z162 u12 12)⟩,Z1447,(R u126 Z3303 126),(R (R Z4896 u12 12) u76 76)⟩,⟨(R u65 Z428 65),Z1871,Z3613,(R (R Z5201 u86 86) u90 90)⟩,⟨(R u111 (R u71 Z751 71) 111),(R u62 Z2364 62),(R (R (R Z3980 u12 12) u76 76) u84 84),Z6744⟩,⟨(R u7 Z1132 7),(R (R (R (R Z2821 u86 86) u102 102) u114 114) u120 120),(R Z4603 u107 107),(R Z6990 u52 52)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u86 86) u102 102),(R Z1577 u63 63),Z3388,Z4959⟩,⟨(R (R Z541 u76 76) u107 107),(R u71 Z2007 71),Z3679,(R (R Z5321 u90 90) u114 114)⟩,⟨(R Z810 u76 76),(R u111 Z2487 111),(R (R Z4030 u12 12) u76 76),Z6782⟩,⟨(R u71 Z1171 71),(R u57 Z2942 57),(R (R (R Z4754 u12 12) u76 76) u84 84),(R (R Z7255 u28 28) u52 52)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z1628 u28 28) u30 30) u64 64),Z3472,(R (R Z5073 u84 84) u90 90)⟩,⟨Z646,(R u121 (R u106 Z2115 106) 121),Z3782,Z5486⟩,⟨Z940,Z2642,(R (R Z4192 u86 86) u90 90),Z6834⟩,⟨(R u57 Z1239 57),(R u57 Z3022 57),(R (R (R Z4786 u12 12) u76 76) u90 90),(R Z7492 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z7503 u82 82),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u121 Z1277 121),(R u127 (R u121 Z3055 121) 127),(R (R (R (R Z4793 u12 12) u76 76) u90 90) u114 114)⟩,⟨(R u71 Z333 71),Z1640,Z3503,(R (R Z5080 u84 84) u90 90)⟩,⟨Z654,(R (R (R u106 Z2185 106) u110 110) u122 122),Z3828,(R Z5573 u114 114)⟩,⟨(R Z966 u84 84),Z2647,(R Z4254 u90 90),(R Z6867 u52 52)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7593 u28 28),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1376,(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R (R (R Z4853 u12 12) u76 76) u102 102) u114 114)⟩,⟨(R u71 Z369 71),(R u100 (R u98 Z1845 98) 100),Z3566,(R Z5165 u84 84)⟩,⟨(R u7 Z719 7),(R Z2318 u47 47),Z3874,(R Z6455 u28 28)⟩,⟨(R Z1072 u86 86),Z2735,Z4404,(R Z6899 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z1495 u125 125),Z3328,(R Z4914 u84 84)⟩,⟨(R (R Z462 u12 12) u42 42),(R Z1923 u97 97),Z3620,(R (R Z5229 u86 86) u114 114)⟩,⟨(R Z784 u12 12),(R u127 (R u111 Z2441 111) 127),(R (R Z3990 u12 12) u76 76),Z6755⟩,⟨(R u7 Z1143 7),(R u127 Z2866 127),Z4654,Z7175⟩⟩,⟨⟨(R u7 Z316 7),Z1582,Z3425,(R Z5036 u114 114)⟩,⟨Z609,(R u111 (R u71 Z2018 71) 111),Z3737,(R (R Z5365 u90 90) u102 102)⟩,⟨(R u65 Z851 65),(R u57 Z2512 57),Z4068,(R Z6799 u82 82)⟩,⟨Z1193,(R u121 Z2956 121),(R (R (R (R Z4762 u12 12) u76 76) u84 84) u114 114),Z7325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z7513 u82 82),(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1311 u28 28) u30 30),(R (R Z3092 u52 52) u64 64),(R (R Z4811 u12 12) u76 76)⟩,⟨(R u7 Z340 7),Z1650,Z3512,(R (R Z5093 u84 84) u107 107)⟩,⟨(R Z677 u30 30),Z2248,Z3835,(R Z5824 u114 114)⟩,⟨Z971,Z2656,(R Z4288 u90 90),Z6885⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z7639,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1392,(R u127 (R u111 Z3256 111) 127),(R (R (R (R Z4870 u12 12) u76 76) u107 107) u114 114)⟩,⟨(R u1 Z389 1),(R u100 (R u98 Z1856 98) 100),Z3589,(R (R Z5172 u84 84) u114 114)⟩,⟨(R u71 Z739 71),(R u111 Z2334 111),Z3878,(R Z6717 u82 82)⟩,⟨Z1082,Z2757,Z4442,(R Z6922 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z1499 u125 125),Z3355,(R Z4929 u86 86)⟩,⟨Z506,Z1977,Z3647,(R (R Z5260 u86 86) u102 102)⟩,⟨Z800,Z2465,(R (R Z3998 u12 12) u76 76),Z6766⟩,⟨(R u7 Z1149 7),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z4675 u114 114),(R Z7186 u52 52)⟩⟩,⟨⟨(R u71 Z320 71),(R u127 Z1589 127),Z3445,(R (R Z5060 u84 84) u86 86)⟩,⟨Z626,(R u111 (R u71 Z2023 71) 111),Z3759,(R (R Z5391 u90 90) u114 114)⟩,⟨Z875,(R (R (R Z2581 u34 34) u52 52) u54 54),(R (R Z4124 u84 84) u86 86),Z6811⟩,⟨Z1203,(R u121 Z2963 121),(R (R (R Z4771 u12 12) u76 76) u86 86),(R Z7400 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7518 u82 82),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1358,Z3115,(R (R (R Z4820 u12 12) u76 76) u114 114)⟩,⟨(R u7 Z344 7),Z1658,Z3524,(R (R Z5109 u84 84) u114 114)⟩,⟨(R Z702 u110 110),(R u106 (R u100 Z2279 100) 106),Z3860,Z6029⟩,⟨(R (R Z992 u28 28) u52 52),Z2661,Z4340,Z6889⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z7716 u52 52),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1443 u76 76) u90 90),(R u127 (R u126 Z3293 126) 127),(R (R (R Z4883 u12 12) u76 76) u114 114)⟩,⟨(R u65 Z418 65),(R u100 (R u98 Z1860 98) 100),Z3609,(R (R (R Z5197 u86 86) u90 90) u102 102)⟩,⟨(R u111 (R u71 Z746 71) 111),(R u62 Z2356 62),(R (R Z3974 u12 12) u76 76),Z6731⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z2766 u125 125),(R Z4535 u102 102),Z6978⟩⟩,⟨⟨Z247,(R (R Z1547 u86 86) u90 90),Z3384,(R Z4945 u90 90)⟩,⟨Z519,(R u7 Z1990 7),Z3670,(R Z5290 u86 86)⟩,⟨(R Z807 u76 76),(R (R Z2477 u47 47) u64 64),(R (R Z4020 u12 12) u76 76),Z6775⟩,⟨(R u71 Z1165 71),(R u57 Z2939 57),(R (R Z4749 u12 12) u76 76),Z7216⟩⟩,⟨⟨(R u71 Z325 71),Z1600,Z3458,(R (R Z5066 u84 84) u86 86)⟩,⟨Z632,(R u100 Z2074 100),Z3776,(R Z5457 u102 102)⟩,⟨Z917,Z2625,(R (R Z4146 u84 84) u102 102),Z6818⟩,⟨(R (R Z1232 u86 86) u120 120),(R u62 (R u57 Z2972 57) 62),(R (R (R Z4782 u12 12) u76 76) u86 86),(R Z7449 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7581,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1369,(R Z3120 u122 122),(R (R Z4830 u12 12) u76 76)⟩,⟨(R u71 Z365 71),(R Z1790 u36 36),Z3547,(R (R Z5140 u84 84) u102 102)⟩,⟨(R u7 Z707 7),Z2295,Z3864,Z6307⟩,⟨Z1049,Z2665,Z4392,Z6894⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z7739 u28 28) u52 52),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1461,(R u126 Z3306 126),(R (R Z4899 u12 12) u76 76)⟩,⟨(R u65 Z430 65),Z1879,Z3615,(R (R (R Z5202 u86 86) u90 90) u114 114)⟩,⟨Z758,(R u62 Z2368 62),(R (R (R Z3982 u12 12) u76 76) u86 86),Z6748⟩,⟨(R u7 Z1135 7),Z2825,Z4624,Z7037⟩⟩,⟨⟨(R u7 Z304 7),(R Z1578 u63 63),Z3390,(R Z4960 u114 114)⟩,⟨(R (R Z543 u76 76) u107 107),(R u71 Z2010 71),Z3725,(R Z5332 u90 90)⟩,⟨Z811,(R u111 Z2489 111),(R (R Z4034 u12 12) u76 76),(R Z6791 u52 52)⟩,⟨(R u71 Z1172 71),(R u57 Z2944 57),(R (R (R Z4755 u12 12) u76 76) u84 84),Z7294⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3473,(R (R Z5074 u84 84) u90 90)⟩,⟨Z647,(R u121 (R u106 Z2119 106) 121),Z3783,(R Z5494 u114 114)⟩,⟨Z942,Z2643,(R Z4200 u86 86),Z6835⟩,⟨(R u57 Z1242 57),(R u57 Z3034 57),(R (R (R (R Z4788 u12 12) u76 76) u90 90) u102 102),(R Z7494 u82 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14871 ok14871)
