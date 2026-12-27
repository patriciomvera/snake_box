import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s24003 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117009265149542484) (lf 155653) (lf 155653)) (node (lf 90067113590792198824411146) (lf 1144019866924793920) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1745107) (lf 828747003763834900) (lf 1745107) (lf 1745107)) (lf 3449251)) (node (node (lf 1155211) (lf 1116994970222805032) (lf 1155211) (lf 1155211)) (node (lf 12953460911) (lf 747672313188892680) (lf 12953460911) (lf 12953460911)) (node (lf 120960373571738) (lf 6272631660065350516762) (lf 120960373571738) (lf 120960373571738)) (lf 3244351)) (node (node (lf 14295408787) (lf 123157516910646) (lf 14295408787) (lf 14295408787)) (node (lf 12953559197) (lf 134703463465030) (lf 12953559197) (lf 12953559197)) (node (lf 15503777959) (lf 8191327236412815376420) (lf 15503777959) (lf 15503777959)) (lf 3539321)) (node (node (lf 6375612447) (lf 8412553067204515938358) (lf 6375612447) (lf 6375612447)) (node (lf 125908377215173) (lf 104462731952136) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108019663920054450) (lf 1071975470918910040) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 94567328825388))) (node (node (node (lf 1335435) (lf 1144039659006836836) (lf 1335435) (lf 1335435)) (node (lf 11068532859376786292772) (lf 1117002666804428872) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 121510330671253) (lf 91269397528596) (lf 121510330671253) (lf 121510330671253)) (lf 3260687)) (node (node (lf 774698310208405636) (lf 136347495612456) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34638307680279) (lf 1103475377126588436) (lf 34638307680279) (lf 34638307680279)) (node (lf 140202833862815) (lf 11006148640) (lf 140202833862815) (lf 140202833862815)) (lf 3440973)) (node (node (lf 12416376981) (lf 116561118134336) (lf 12416376981) (lf 12416376981)) (node (lf 140200686117023) (lf 6051162634893771505672) (lf 140200686117023) (lf 140200686117023)) (node (lf 109412288176133265261609002) (lf 972878685722574886) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3539327)) (node (node (lf 10625756950164884652048) (lf 1144014369366655030) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 56630687948871) (lf 81373255860236) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986798647) (lf 8191327255104513048646) (lf 7986798647) (lf 7986798647)) (lf 15435874311))) (node (node (node (lf 9463472261) (lf 123155772080156) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488486564) (lf 9371954912317672259668) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53332287348821) (lf 855766396733489174) (lf 53332287348821) (lf 53332287348821)) (lf 3490077)) (node (node (lf 1695903) (lf 136350985551916) (lf 1695903) (lf 1695903)) (node (lf 7010591510958326464662) (lf 16442933274) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1859683) (lf 1071975465952673824) (lf 1859683) (lf 1859683)) (lf 3514795)) (node (node (lf 10404098780955983101962) (lf 14227783764) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1441187619047604256) (lf 738665108095631368) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13503516619794991923246) (lf 972878685991010346) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1008892087498440732)) (node (node (lf 1351717) (lf 9371810782835944980538) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 891789696731185164) (lf 14564270279) (lf 14564270279)) (lf 1040507) (lf 1008906381149601846))) (node (node (node (lf 1122439) (lf 954857684640038952) (lf 1122439) (lf 1122439)) (node (lf 11879702695) (lf 1144040757645852758) (lf 11879702695) (lf 11879702695)) (node (lf 15101272265) (lf 999900282413105174) (lf 15101272265) (lf 15101272265)) (lf 3326251)) (node (node (lf 1812111379) (lf 1116987273641639980) (lf 1812111379) (lf 1812111379)) (node (lf 11585104749883086422042) (lf 1103503965503078436) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15369789605) (lf 96768029491236) (lf 15369789605) (lf 15369789605)) (lf 3457387)) (node (node (lf 1279039888305586188) (lf 136354475212896) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13624713411) (lf 7969741112153366380552) (lf 13624713411) (lf 13624713411)) (node (lf 1007715) (lf 8191327243009885143088) (lf 1007715) (lf 1007715)) (lf 116557292929064)) (node (node (lf 88858040197222780681601030) (lf 9371972912422530613306) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1695823) (lf 882806691430170636) (lf 1695823) (lf 1695823)) (lf 14093884496544902398014) (lf 109960491614280)))) (node (node (node (node (lf 548883) (lf 9329000534) (lf 548883) (lf 548883)) (node (lf 102815948431523) (lf 9371972915721065496640) (lf 102815948431523) (lf 102815948431523)) (node (lf 1728659) (lf 7969687075554907602964) (lf 1728659) (lf 1728659)) (lf 3211529)) (node (node (lf 1155085) (lf 1026930672914726952) (lf 1155085) (lf 1155085)) (node (lf 864788446912544912) (lf 1103490769484300296) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1810589) (lf 6272640667264605274138) (lf 1810589) (lf 1810589)) (lf 3408193)) (node (node (lf 954848892909928580) (lf 136351656640566) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356244535) (lf 1507451) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711999717) (lf 93469628776486) (lf 16711999717) (lf 16711999717)) (lf 3391869)) (node (node (lf 6375596055) (lf 7822284278442500816950) (lf 6375596055) (lf 6375596055)) (node (lf 1026930679425286276) (lf 8191246156226359771144) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2040053) (lf 7969903271426765963326) (lf 2040053) (lf 2040053)) (lf 12214919222))) (node (node (node (lf 1597603) (lf 139647305891946) (lf 1597603) (lf 1597603)) (node (lf 97318390292621) (lf 9150611991234194735176) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002017000365523092) (lf 972878684514615316) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195157)) (node (node (lf 1187979) (lf 1117019159478976552) (lf 1187979) (lf 1187979)) (node (lf 11437260579116744491030) (lf 1103489670777962516) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1843297) (lf 11811553312) (lf 1843297) (lf 1843297)) (lf 3391829)) (node (node (lf 14564139159) (lf 126456722931776) (lf 14564139159) (lf 14564139159)) (node (lf 140200551833775) (lf 76974940848136) (lf 140200551833775) (lf 140200551833775)) (node (lf 7315742821) (lf 107763280150566) (lf 7315742821) (lf 7315742821)) (lf 1105931)) (node (node (lf 2885984291) (lf 9150611981338590085174) (lf 2885984291) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 6125012663782550487052) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16712130743) (lf 1106026))) (node (node (node (lf 10000375941) (lf 136349911810076) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488437388) (lf 9150621005030519259220) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526963769431) (lf 828752501456273430) (lf 66526963769431) (lf 66526963769431)) (lf 3277089)) (node (node (lf 1140957193) (lf 8486340038001930223660) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651826838) (lf 134702925594656) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6913024035) (lf 91270471270436) (lf 6913024035) (lf 6913024035)) (lf 3424613)) (node (node (lf 12550643867) (lf 14227947604) (lf 12550643867) (lf 12550643867)) (node (lf 106115691389105) (lf 891787497707929608) (lf 106115691389105) (lf 106115691389105)) (node (lf 17114718383) (lf 118758665027626) (lf 17114718383) (lf 17114718383)) (lf 85771235967004)) (node (node (lf 125905692565667) (lf 9371846811632964010042) (lf 125905692565667) (lf 125905692565667)) (node (lf 119310502109321) (lf 6272631652368769122316) (lf 119310502109321) (lf 119310502109321)) (lf 208915397509228) (lf 1144014369970962486))) (node (node (node (lf 1122313) (lf 13422362664) (lf 1122313) (lf 1122313)) (node (lf 12819226795) (lf 9150612004428334268512) (lf 12819226795) (lf 12819226795)) (node (lf 14967087315) (lf 8191246163922941165590) (lf 14967087315) (lf 14967087315)) (lf 3178801)) (node (node (lf 12013707411) (lf 9150611975841031946284) (lf 12013707411) (lf 12013707411)) (node (lf 105015911276699) (lf 1103500667102363686) (lf 105015911276699) (lf 105015911276699)) (node (lf 9003074083391570215076) (lf 891813892295540772) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342703)) (node (node (lf 103914386186381) (lf 136354743648356) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161600707) (lf 7010528434717234380808) (lf 14161600707) (lf 14161600707)) (node (lf 679987) (lf 972881985465417790) (lf 679987) (lf 679987)) (lf 125353654517800)) (node (node (lf 1035923583015338118) (lf 1116994970223198266) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989319) (lf 7453376395475658784780) (lf 6375989319) (lf 6375989319)) (lf 140204310257855) (lf 1035937874518523976)))) (node (node (node (node (lf 1204357) (lf 1035951068658057312) (lf 1204357) (lf 1204357)) (node (lf 837764100167843978) (lf 9372062987713613070400) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12544308436063486623764) (lf 855765297221861396) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3178765)) (node (node (lf 3020136461) (lf 1026937269984591912) (lf 3020136461) (lf 3020136461)) (node (lf 3691405331) (lf 134699569905676) (lf 3691405331) (lf 3691405331)) (node (lf 1826911) (lf 972878684917268506) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 10256777031044682629126) (lf 116560715481146) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638576148511) (lf 16443277380) (lf 34638576148511) (lf 34638576148511)) (node (lf 2040037) (lf 7453277330577507614758) (lf 2040037) (lf 2040037)) (lf 3506557)) (node (node (lf 14966579355) (lf 8486367065097252634678) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 130851011411976) (lf 1630279) (lf 1630279)) (node (lf 8523817079) (lf 8781623061066245931070) (lf 8523817079) (lf 8523817079)) (lf 13422878792))) (node (node (node (lf 1409359877) (lf 85767678656540) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511141) (lf 1008922871206690900) (lf 103915728511141) (lf 103915728511141)) (node (lf 48934106488855) (lf 111060607123476) (lf 48934106488855) (lf 48934106488855)) (lf 3211543)) (node (node (lf 1695889) (lf 105564659515436) (lf 1695889) (lf 1695889)) (node (lf 105015777091763) (lf 134702523662358) (lf 105015777091763) (lf 105015777091763)) (node (lf 193520556818464) (lf 972881979022753824) (lf 193520556818464) (lf 193520556818464)) (lf 3359063)) (node (node (lf 14564139145) (lf 116561655005256) (lf 14564139145) (lf 14564139145)) (node (lf 9371810785588751548574) (lf 81372987424776) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7315693613) (lf 118758396592166) (lf 7315693613) (lf 7315693613)) (lf 85770966990876)) (node (node (lf 12013838499) (lf 9372062982216054931510) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 7010456379322219577356) (lf 1646665) (lf 1646665)) (lf 2039929) (lf 16643981323))) (node (node (node (lf 13221666949) (lf 8486322014807327686684) (lf 13221666949) (lf 13221666949)) (node (lf 7449485359) (lf 1026943867054456918) (lf 7449485359) (lf 7449485359)) (node (lf 66526426865737) (lf 7969741119849947774998) (lf 66526426865737) (lf 66526426865737)) (lf 3309863)) (node (node (lf 3288473609) (lf 8486367059599694495788) (lf 3288473609) (lf 3288473609)) (node (lf 16711622839) (lf 1103473179177041956) (lf 16711622839) (lf 16711622839)) (node (lf 1035953273856082082) (lf 7010528450110397169700) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3359079)) (node (node (lf 1286173) (lf 15301640278) (lf 1286173) (lf 1286173)) (node (lf 106115624304816) (lf 828752500516749320) (lf 106115624304816) (lf 106115624304816)) (node (lf 1958065) (lf 104465416306736) (lf 1958065) (lf 1958065)) (lf 94567328481320)) (node (node (lf 1026915284114751620) (lf 102261695627322) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 7969732107153134878732) (lf 1663051) (lf 1663051)) (lf 1941725) (lf 1035930178205564986))) (node (node (node (lf 9731907717) (lf 15301640232) (lf 9731907717) (lf 9731907717)) (node (lf 16040583343) (lf 1144039658134257764) (lf 16040583343) (lf 16040583343)) (node (lf 14832787611) (lf 8191327228716233981974) (lf 14832787611) (lf 14832787611)) (lf 3408183)) (node (node (lf 14161207443) (lf 1116987273641803820) (lf 14161207443) (lf 14161207443)) (node (lf 855787295844221082) (lf 1103512761998884906) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 13208400242012121219142) (lf 1071957877390688292) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424627)) (node (node (lf 990878240020267148) (lf 139653412798566) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8338874188302428700867) (lf 96766150443016) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2007251) (lf 13289062470) (lf 2007251) (lf 2007251)) (lf 136348770959400)) (node (node (lf 26940786663461) (lf 8265042170506912530496) (lf 26940786663461) (lf 26940786663461)) (node (lf 14966972619) (lf 118756651761676) (lf 14966972619) (lf 14966972619)) (lf 140204243140798) (lf 116557292945492)))) (node (node (node (node (lf 1204359) (lf 1035953267949748324) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 8486457146985404858440) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330785989) (lf 6125057704176870785044) (lf 121510330785989) (lf 121510330785989)) (lf 3293453)) (node (node (lf 95118293082253) (lf 1144030862041055272) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550824099) (lf 1103500665357533196) (lf 12550824099) (lf 12550824099)) (node (lf 15101321423) (lf 122056126218266) (lf 15101321423) (lf 15101321423)) (lf 3408201)) (node (node (lf 10671546515) (lf 12483117114) (lf 10671546515) (lf 10671546515)) (node (lf 106115691405495) (lf 16443326538) (lf 106115691405495) (lf 106115691405495)) (node (lf 136354878750920) (lf 855785095410728998) (lf 136354878750920) (lf 136354878750920)) (lf 3408255)) (node (node (lf 53328528793629) (lf 8412670160794827784246) (lf 53328528793629) (lf 53328528793629)) (node (lf 47834058006599) (lf 6272559594774731063308) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523800679) (lf 122058944790596) (lf 8523800679) (lf 8523800679)) (lf 15033491552))) (node (node (node (lf 2483134469) (lf 105563585773596) (lf 2483134469) (lf 2483134469)) (node (lf 130304007577741) (lf 1144030862041071700) (lf 130304007577741) (lf 130304007577741)) (node (lf 103367511432038939215151174) (lf 8781623037976501747732) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162395)) (node (node (lf 1302663) (lf 123156845821996) (lf 1302663) (lf 1302663)) (node (lf 135802505339063) (lf 134700509429786) (lf 135802505339063) (lf 135802505339063)) (node (lf 123709958095064) (lf 999907975236206624) (lf 123709958095064) (lf 123709958095064)) (lf 3375457)) (node (node (lf 118759605059720) (lf 126457259802696) (lf 118759605059720) (lf 118759605059720)) (node (lf 1581121) (lf 82472499068936) (lf 1581121) (lf 1581121)) (node (lf 15906676909) (lf 7305703380186586021930) (lf 15906676909) (lf 15906676909)) (lf 10470121500)) (node (node (lf 15235080355) (lf 8265006138411358617658) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 747674506507845644) (lf 48933166948361) (lf 48933166948361)) (lf 206716307144792) (lf 900819990092513334))) (node (node (node (lf 73735) (lf 1116978477548617756) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 1035953265466703958) (lf 4228243495) (lf 4228243495)) (node (lf 15101272277) (lf 855785094336987158) (lf 15101272277) (lf 15101272277)) (lf 3162411)) (node (node (lf 11879456905) (lf 8412670155297269645356) (lf 11879456905) (lf 11879456905)) (node (lf 34638576050203) (lf 1103489671851704356) (lf 34638576050203) (lf 34638576050203)) (node (lf 13134604253569890156580) (lf 7969759141945038684196) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3539303)) (node (node (lf 18143888187405) (lf 17046683734) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 828753600028393480) (lf 5033746499) (lf 5033746499)) (node (lf 1007735) (lf 107763951239216) (lf 1007735) (lf 1007735)) (lf 100064886702120)) (node (node (lf 56627600613411) (lf 1008908578226700346) (lf 56627600613411) (lf 56627600613411)) (node (lf 5033730061) (lf 7305676342096147333132) (lf 5033730061) (lf 5033730061)) (lf 2089087) (lf 1116998269764829248))) (node (node (node (lf 106507) (lf 17046683688) (lf 106507) (lf 106507)) (node (lf 26941055115281) (lf 134704670924888) (lf 26941055115281) (lf 26941055115281)) (node (lf 14966939803) (lf 855768595756744730) (lf 14966939803) (lf 14966939803)) (lf 3359035)) (node (node (lf 1220629) (lf 105565330604086) (lf 1220629) (lf 1220629)) (node (lf 12953559227) (lf 1103500667773452336) (lf 12953559227) (lf 12953559227)) (node (lf 15504007367) (lf 7969885242734605287460) (lf 15504007367) (lf 15504007367)) (lf 3424633)) (node (node (lf 990895282651824268) (lf 7379535399074901999670) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 6778593349) (lf 12349145096) (lf 6778593349) (lf 6778593349)) (node (lf 2023603) (lf 13557497930) (lf 2023603) (lf 2023603)) (lf 819749699509993516)) (node (node (lf 1333091880732508196) (lf 954868681233039424) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16040845519) (lf 8781623033578455236620) (lf 16040845519) (lf 16040845519)) (lf 3227907) (lf 1026937272333533268))))) (node (node (node (node (node (lf 286725) (lf 123154362794070) (lf 286725) (lf 286725)) (node (lf 90068884478223274941366282) (lf 9150593972437638709312) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916739) (lf 7010456383720266088468) (lf 14295916739) (lf 14295916739)) (lf 3547567)) (node (node (lf 1269899) (lf 105558888153128) (lf 1269899) (lf 1269899)) (node (lf 12953460909) (lf 1103478674856214536) (lf 12953460909) (lf 12953460909)) (node (lf 122059885199514) (lf 6493992588950267789338) (lf 122059885199514) (lf 122059885199514)) (lf 3309887)) (node (node (lf 10537312389) (lf 125356540198966) (lf 10537312389) (lf 10537312389)) (node (lf 12684992669) (lf 108864000188486) (lf 12684992669) (lf 12684992669)) (node (lf 131407143297191) (lf 8781623046772594769956) (lf 131407143297191) (lf 131407143297191)) (lf 3187075)) (node (node (lf 2080595991) (lf 8486340043499488362550) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182341) (lf 107761266884616) (lf 125908377182341) (lf 125908377182341)) (node (lf 991349) (lf 107764890763326) (lf 991349) (lf 991349)) (lf 1008900883859898412))) (node (node (node (lf 1597579) (lf 1117019160485757030) (lf 1597579) (lf 1597579)) (node (lf 11068532857727317475340) (lf 8486511190180933402696) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 9003002018649834406084) (lf 93468420816916) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3293455)) (node (node (lf 774704907278172292) (lf 139646433148968) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 30239992635415) (lf 1103478675661520916) (lf 30239992635415) (lf 30239992635415)) (node (lf 17114587343) (lf 792724797103849504) (lf 17114587343) (lf 17114587343)) (lf 3457357)) (node (node (lf 14563860629) (lf 12885606464) (lf 14563860629) (lf 14563860629)) (node (lf 140200551866551) (lf 6124949611188743929864) (lf 140200551866551) (lf 140200551866551)) (node (lf 109412288176133265261412394) (lf 1071957877524906022) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 85771235328007)) (node (node (lf 10625756967207516225552) (lf 9150593966940080570422) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98531217785703672605851654) (lf 7969660049559096819724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986667575) (lf 122060286967896) (lf 7986667575) (lf 7986667575)) (lf 15436144742))) (node (node (node (lf 10000343173) (lf 125354795368476) (lf 10000343173) (lf 10000343173)) (node (lf 8707655931444491223180) (lf 8486529211176512684116) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48934106603593) (lf 10066591766) (lf 48934106603593) (lf 48934106603593)) (lf 3522845)) (node (node (lf 1695919) (lf 139649520484396) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651925158) (lf 1103500666297057306) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6913040483) (lf 6272640672762163413028) (lf 6913040483) (lf 6913040483)) (lf 3539297)) (node (node (lf 10404224882845061103626) (lf 123159530176596) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 175926222913568) (lf 747672307484590088) (lf 175926222913568) (lf 175926222913568)) (node (lf 13503584176538181550126) (lf 7969849217236121141290) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1008892087766876188)) (node (node (lf 55528357437477) (lf 900822185827434554) (lf 55528357437477) (lf 55528357437477)) (node (lf 119310502125705) (lf 9395503116) (lf 119310502125705) (lf 119310502125705)) (lf 1007723) (lf 1026920779927552054))) (node (node (node (lf 1237127) (lf 1116987273641295912) (lf 1237127) (lf 1237127)) (node (lf 12819243183) (lf 136347495776342) (lf 12819243183) (lf 12819243183)) (node (lf 16711950553) (lf 104463671476246) (lf 16711950553) (lf 16711950553)) (lf 3391789)) (node (node (lf 1812127763) (lf 8412724198492798189612) (lf 1812127763) (lf 1812127763)) (node (lf 105016045559963) (lf 1103478676869480486) (lf 105016045559963) (lf 105016045559963)) (node (lf 15906676933) (lf 7969786163542802956324) (lf 15906676933) (lf 15906676933)) (lf 3244399)) (node (node (lf 86322065875085) (lf 139653010145376) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 8191102041038283653128) (lf 14161584323) (lf 14161584323)) (node (lf 1007699) (lf 8781623053369664536624) (lf 1007699) (lf 1007699)) (lf 9060401192)) (node (node (lf 88859811084653856798556166) (lf 1035930175990972474) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214727) (lf 12349177868) (lf 5302214727) (lf 5302214727)) (lf 14093884496544365527102) (lf 1008916276754251848)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348502523990) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6862972516324592599178) (lf 9150620994035402981440) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1744981) (lf 747678904554356756) (lf 1744981) (lf 1744981)) (lf 3227913)) (node (node (lf 24740957921293) (lf 1117002666804314152) (lf 24740957921293) (lf 24740957921293)) (node (lf 1466419) (lf 16442785800) (lf 1466419) (lf 1466419)) (node (lf 15101305045) (lf 6494019610548032061466) (lf 15101305045) (lf 15101305045)) (lf 3440961)) (node (node (lf 1237015) (lf 139650191573046) (lf 1237015) (lf 1237015)) (node (lf 69823350956091) (lf 134705074077790) (lf 69823350956091) (lf 69823350956091)) (node (lf 2040039) (lf 7969759143044550311974) (lf 2040039) (lf 2040039)) (lf 3416479)) (node (node (lf 6375858207) (lf 864791189785149494) (lf 6375858207) (lf 6375858207)) (node (lf 8412670170696942895236) (lf 111059801817096) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2007269) (lf 118760007204926) (lf 2007269) (lf 2007269)) (lf 12483354682))) (node (node (node (lf 7158066364012550996100) (lf 1144050653854679160) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059301) (lf 9150620998433449492552) (lf 103915460059301) (lf 103915460059301)) (node (lf 9003002018649834291348) (lf 107762072190996) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3227925)) (node (node (lf 1187975) (lf 136347495776296) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503578662) (lf 16442884116) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690018337) (lf 108863999754272) (lf 53332690018337) (lf 53332690018337)) (lf 3424597)) (node (node (lf 12416360585) (lf 12885770304) (lf 12416360585) (lf 12416360585)) (node (lf 140200551833759) (lf 6051198663690790535176) (lf 140200551833759) (lf 140200551833759)) (node (lf 893035) (lf 108862791794726) (lf 893035) (lf 893035)) (lf 102263909990407)) (node (node (lf 2886000675) (lf 9371972910223507357750) (lf 2886000675) (lf 2886000675)) (node (lf 1035937878814244998) (lf 6272586616372495335436) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 17114783975) (lf 868363))) (node (node (node (lf 11074117765) (lf 139648446742556) (lf 11074117765) (lf 11074117765)) (node (lf 3288719403) (lf 9371981933915436531796) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882121) (lf 90170020102166) (lf 66526426882121) (lf 66526426882121)) (lf 3195173)) (node (node (lf 2214731789) (lf 837764095804915756) (lf 2214731789) (lf 2214731789)) (node (lf 9076653868811560468630) (lf 108859503460384) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789635) (lf 7969741127546529169444) (lf 15369789635) (lf 15369789635)) (lf 3457381)) (node (node (lf 12550660251) (lf 136353669906516) (lf 12550660251) (lf 12550660251)) (node (lf 106115557171377) (lf 9127067656) (lf 106115557171377) (lf 106115557171377)) (node (lf 1144045712428351662) (lf 891813893100847152) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 1116978478555529244)) (node (node (lf 125905692565637) (lf 954865382698156090) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490495625) (lf 828752500785184780) (lf 13490495625) (lf 13490495625)) (lf 2007277) (lf 1144014370239397942))) (node (node (node (lf 9740061023700435124228) (lf 14227767336) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16040452267) (lf 9150621011627589025888) (lf 16040452267) (lf 16040452267)) (node (lf 14967087307) (lf 111060741341206) (lf 14967087307) (lf 14967087307)) (lf 3244337)) (node (node (lf 14161191059) (lf 9371972904725949218860) (lf 14161191059) (lf 14161191059)) (node (lf 105015911211163) (lf 134702523826218) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892455) (lf 909828290805055524) (lf 1892455) (lf 1892455)) (lf 3482023)) (node (node (lf 103914386137229) (lf 139653278580836) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235342531) (lf 93467615510536) (lf 15235342531) (lf 15235342531)) (node (lf 111830139851395718072385586) (lf 891820490707484740) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 126452897726504)) (node (node (lf 1035927981061849222) (lf 1144016568390074426) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449731143) (lf 108861046964236) (lf 7449731143) (lf 7449731143)) (lf 140203773386943) (lf 109960223342664)))) (node (node (node (node (lf 1335429) (lf 123154631311456) (lf 1335429) (lf 1335429)) (node (lf 837765199679471754) (lf 954873077937373256) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12544308434414017740820) (lf 891794094777696276) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3195149)) (node (node (lf 80999653353768227677749252) (lf 1035944469373550632) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550856883) (lf 1103472078054785036) (lf 12550856883) (lf 12550856883)) (node (lf 53332690001999) (lf 104463939911706) (lf 53332690001999) (lf 53332690001999)) (lf 3162439)) (node (node (lf 10256777044238822162438) (lf 123157785346106) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 69823216705591) (lf 13154345028) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876169) (lf 96768163708966) (lf 1876169) (lf 1876169)) (lf 3539325)) (node (node (lf 12819095703) (lf 9150449851752004452406) (lf 12819095703) (lf 12819095703)) (node (lf 43435608825923) (lf 8191327221019652587528) (lf 43435608825923) (lf 43435608825923)) (node (lf 8121147495) (lf 108864805060676) (lf 8121147495) (lf 8121147495)) (lf 13422911560))) (node (node (node (lf 2483101701) (lf 1116978477548240924) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 1026937269984608340) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641470535) (lf 118757188632596) (lf 52232641470535) (lf 52232641470535)) (lf 3227927)) (node (node (lf 1302667) (lf 109962706092076) (lf 1302667) (lf 1302667)) (node (lf 101717107957927) (lf 1103489670912180246) (lf 101717107957927) (lf 101717107957927)) (node (lf 193520556769312) (lf 13153894432) (lf 193520556769312) (lf 193520556769312)) (lf 3424599)) (node (node (lf 101165137297544) (lf 13422477384) (lf 101165137297544) (lf 101165137297544)) (node (lf 9371810785588751483038) (lf 675614713043927048) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 892973) (lf 122056931524646) (lf 892973) (lf 892973)) (lf 85771235426332)) (node (node (lf 15235063971) (lf 7379562422871689527354) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964805) (lf 7305604284502109274124) (lf 48933166964805) (lf 48933166964805)) (lf 1693419988264583256) (lf 16644137080))) (node (node (node (lf 13221798021) (lf 9150485866255372320796) (lf 13221798021) (lf 13221798021)) (node (lf 3154468903) (lf 123152416637014) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769417) (lf 8191102048734865047574) (lf 66526963769417) (lf 66526963769417)) (lf 3326247)) (node (node (lf 3288604689) (lf 864785693569187884) (lf 3288604689) (lf 3288604689)) (node (lf 16711688377) (lf 1103478676735262756) (lf 16711688377) (lf 16711688377)) (node (lf 1876069) (lf 7305676355290286866468) (lf 1876069) (lf 1876069)) (lf 3408231)) (node (node (lf 18143888236565) (lf 15435874390) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115624272048) (lf 7305649318299359805448) (lf 106115624272048) (lf 106115624272048)) (node (lf 1941681) (lf 7969849220534656024624) (lf 1941681) (lf 1941681)) (lf 1105960)) (node (node (lf 125355399856260) (lf 1116994970223034426) (lf 125355399856260) (lf 125355399856260)) (node (lf 7181295691) (lf 91268860657676) (lf 7181295691) (lf 7181295691)) (lf 1941693) (lf 105562176667712))) (node (node (node (lf 13490069641) (lf 15435874344) (lf 13490069641) (lf 13490069641)) (node (lf 8781505959783715651750) (lf 9372063007504822370404) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832722075) (lf 747682203089240090) (lf 14832722075) (lf 14832722075)) (lf 3424567)) (node (node (lf 12013756563) (lf 1144008871808679980) (lf 12013756563) (lf 12013756563)) (node (lf 855787295844155546) (lf 134702523875376) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 13208400242012121219110) (lf 104464611000356) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3252619)) (node (node (lf 990895282651873428) (lf 16643981418) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1613893) (lf 7969786148149640167432) (lf 1613893) (lf 1613893)) (node (lf 2007219) (lf 972886383511928902) (lf 2007219) (lf 2007219)) (lf 139647037456424)) (node (node (lf 22542605918217) (lf 900825485704495168) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714443) (lf 122055186694156) (lf 16040714443) (lf 16040714443)) (lf 140203706269886) (lf 116557561380948)))) (node (node (node (node (lf 1335431) (lf 125353654567012) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 9150539933640156676168) (lf 24741897609229) (lf 24741897609229)) (node (lf 117112149942421) (lf 6493992585651732906004) (lf 117112149942421) (lf 117112149942421)) (lf 3162383)) (node (node (lf 95118293049477) (lf 123151745466408) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550824083) (lf 134700106776596) (lf 12550824083) (lf 12550824083)) (node (lf 17114603743) (lf 747687700647411744) (lf 17114603743) (lf 17114603743)) (lf 3424585)) (node (node (lf 12282159251) (lf 136351925076026) (lf 12282159251) (lf 12282159251)) (node (lf 140200686117051) (lf 16443441240) (lf 140200686117051) (lf 140200686117051)) (node (lf 61030076801099) (lf 882806693175001126) (lf 61030076801099) (lf 61030076801099)) (lf 3441023)) (node (node (lf 35736342732817) (lf 9150539923744552026166) (lf 35736342732817) (lf 35736342732817)) (node (lf 56630151028807) (lf 828743704692031500) (lf 56630151028807) (lf 56630151028807)) (node (lf 8523800663) (lf 130855037943876) (lf 8523800663) (lf 8523800663)) (lf 15301927012))) (node (node (node (lf 2483200005) (lf 109961632350236) (lf 2483200005) (lf 2483200005)) (node (lf 103915460010125) (lf 8412724220483030745172) (lf 103915460010125) (lf 103915460010125)) (node (lf 103367511432038939215151126) (lf 693636808134836246) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3244315)) (node (node (lf 1433735) (lf 125355869110316) (lf 1433735) (lf 1433735)) (node (lf 101717107859607) (lf 765696606900404250) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101313244) (lf 14496235552) (lf 15101313244) (lf 15101313244)) (lf 3408225)) (node (node (lf 118759605043336) (lf 13422641224) (lf 118759605043336) (lf 118759605043336)) (node (lf 35738356162593) (lf 8191029983444245594120) (lf 35738356162593) (lf 35738356162593)) (node (lf 1957999) (lf 7969786166841337839658) (lf 1957999) (lf 1957999)) (lf 819740903416971292)) (node (node (lf 12013887651) (lf 8412580091001303466042) (lf 12013887651) (lf 12013887651)) (node (lf 1477229061188665412) (lf 765688905285763084) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 16712130745) (lf 954863185889493046))) (node (node (node (lf 188423) (lf 9150593952646429409308) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 1117018059967332438) (lf 7449468967) (lf 7449468967)) (node (lf 14564368585) (lf 891813891356016662) (lf 14564368585) (lf 14564368585)) (lf 3195179)) (node (node (lf 96766755176584) (lf 954857686116761644) (lf 96766755176584) (lf 96766755176584)) (node (lf 11585104751532957909034) (lf 1103490771363348516) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 107598678076771388835266596) (lf 8781415881189735350308) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359083)) (node (node (lf 1279039888305635348) (lf 125359358771296) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5570617411) (lf 7010510420318724866056) (lf 5570617411) (lf 5570617411)) (node (lf 974947) (lf 108863462883376) (lf 974947) (lf 974947)) (lf 102263909990440)) (node (node (lf 30239724216359) (lf 9150593969139103825978) (lf 30239724216359) (lf 30239724216359)) (node (lf 182526178574404) (lf 7969759128750899150860) (lf 182526178574404) (lf 182526178574404)) (lf 69826438225983) (lf 1144019867529101376))) (node (node (node (lf 221195) (lf 954865381221548072) (lf 221195) (lf 221195)) (node (lf 11215841098488869093392) (lf 134699301470216) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122060556353738) (lf 891797393312579610) (lf 122060556353738) (lf 122060556353738)) (lf 3391803)) (node (node (lf 1243008891726479364) (lf 109963377180726) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12685107373) (lf 134702926594110) (lf 12685107373) (lf 12685107373)) (node (lf 15504007335) (lf 118758262374436) (lf 15504007335) (lf 15504007335)) (lf 3449251)) (node (node (lf 2214846491) (lf 7822257256844736544822) (lf 2214846491) (lf 2214846491)) (node (lf 55531042054213) (lf 972878683709308936) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859795) (lf 14497022040) (lf 1859795) (lf 1859795)) (lf 837764098019508268)) (node (node (lf 1333091880732491784) (lf 9371900858127027437632) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1728595) (lf 82473304375316) (lf 1728595) (lf 1728595)) (lf 3260675) (lf 1035944471588290644))))) (node (node (node (node (node (lf 286731) (lf 125353386082390) (lf 286731) (lf 286731)) (node (lf 96218878664867) (lf 9371954901322555981888) (lf 96218878664867) (lf 96218878664867)) (node (lf 14295916691) (lf 7305604288900155785236) (lf 14295916691) (lf 14295916691)) (lf 3383707)) (node (node (lf 1400971) (lf 1116998268757737512) (lf 1400971) (lf 1400971)) (node (lf 11879686289) (lf 134702523547656) (lf 11879686289) (lf 11879686289)) (node (lf 1843421) (lf 828752501724708890) (lf 1843421) (lf 1843421)) (lf 3350935)) (node (node (lf 14295474325) (lf 126456051843126) (lf 14295474325) (lf 14295474325)) (node (lf 864795044787617948) (lf 1507445) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9076870067985174806694) (lf 6494019617145101828134) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3219847)) (node (node (lf 4228112411) (lf 9150422830154240180278) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276696404162) (lf 108860778528776) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 958565) (lf 108864402407486) (lf 958565) (lf 958565)) (lf 94567328989228))) (node (node (node (lf 1335443) (lf 1144040758250029158) (lf 1335443) (lf 1335443)) (node (lf 11068532859376786243596) (lf 9150593976835685220424) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 9003002018649834406036) (lf 96766955749396) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3326223)) (node (node (lf 385055) (lf 1117015860944044072) (lf 385055) (lf 385055)) (node (lf 34638307581975) (lf 134702523645972) (lf 34638307581975) (lf 34638307581975)) (node (lf 17114587295) (lf 11140382752) (lf 17114587295) (lf 17114587295)) (lf 3490125)) (node (node (lf 12416376969) (lf 123158187999296) (lf 12416376969) (lf 12416376969)) (node (lf 140200551866543) (lf 6272523563778688778248) (lf 140200551866543) (lf 140200551866543)) (node (lf 109412288167125515646877738) (lf 104464745218086) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 85770966892555)) (node (node (lf 1335331) (lf 9371954895824997842998) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 82472767504396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17114800375) (lf 130856380121176) (lf 17114800375) (lf 17114800375)) (lf 15435874315))) (node (node (node (lf 11074084997) (lf 126454307012636) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488486540) (lf 9150611997831264501844) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526426882133) (lf 999881586956828694) (lf 66526426882133) (lf 66526426882133)) (lf 3178785)) (node (node (lf 7600842271574581133446) (lf 837764094462738476) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653869361651925142) (lf 134701180551200) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7181475939) (lf 828753601907441700) (lf 7181475939) (lf 7181475939)) (lf 3375461)) (node (node (lf 10671595675) (lf 125358553464916) (lf 10671595675) (lf 10671595675)) (node (lf 106115691421881) (lf 765686706262507528) (lf 106115691421881) (lf 106115691421881)) (node (lf 17114718439) (lf 8781505956480817807402) (lf 17114718439) (lf 17114718439)) (lf 1026906486276390940)) (node (node (lf 10773096719422698307588) (lf 900822187169611834) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13490512009) (lf 972854491231813644) (lf 13490512009) (lf 13490512009)) (lf 1007675) (lf 100064887128118))) (node (node (node (lf 1368199) (lf 12214255656) (lf 1368199) (lf 1368199)) (node (lf 16040468655) (lf 1144050653250650198) (lf 16040468655) (lf 16040468655)) (node (lf 16711885001) (lf 107762206408726) (lf 16711885001) (lf 16711885001)) (lf 3457325)) (node (node (lf 10134659219) (lf 9150593961442522431532) (lf 10134659219) (lf 10134659219)) (node (lf 103916399583387) (lf 134702523793446) (lf 103916399583387) (lf 103916399583387)) (node (lf 15906676901) (lf 855785095276511268) (lf 15906676901) (lf 15906676901)) (lf 3285391)) (node (node (lf 103914386186389) (lf 126459138850916) (lf 103914386186389) (lf 103914386186389)) (node (lf 15235326147) (lf 8781397851398063046664) (lf 15235326147) (lf 15235326147)) (node (lf 811091) (lf 891817192172601406) (lf 811091) (lf 811091)) (lf 123154362794024)) (node (node (lf 127005875298467) (lf 9150620990736868098106) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989323) (lf 104463000387596) (lf 6375989323) (lf 6375989323)) (lf 140204310388959) (lf 1008916277022687304)))) (node (node (node (node (lf 1106053) (lf 136348770959446) (lf 1106053) (lf 1106053)) (node (lf 783720904639398026) (lf 9371981922920320254016) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 48933972254741) (lf 765693303332274196) (lf 48933972254741) (lf 48933972254741)) (lf 3260681)) (node (node (lf 3020038157) (lf 116554004594728) (lf 3020038157) (lf 3020038157)) (node (lf 3959873587) (lf 1103500665089097736) (lf 3959873587) (lf 3959873587)) (node (lf 15101304989) (lf 828755800259641370) (lf 15101304989) (lf 15101304989)) (lf 3506497)) (node (node (lf 47832446984211) (lf 105565599039546) (lf 47832446984211) (lf 47832446984211)) (node (lf 69823350956087) (lf 16443228222) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892553) (lf 828759099599880230) (lf 1892553) (lf 1892553)) (lf 3441021)) (node (node (lf 10671579287) (lf 8265006136212335362102) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276495052932) (lf 118756383326216) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007253) (lf 122058542137406) (lf 2007253) (lf 2007253)) (lf 12483387450))) (node (node (node (lf 1089541) (lf 10469310492) (lf 1089541) (lf 1089541)) (node (lf 95119232770189) (lf 1117002666804592712) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775721031) (lf 8191237155624174780436) (lf 52232775721031) (lf 52232775721031)) (lf 3293461)) (node (node (lf 1302673) (lf 139646433312808) (lf 1302673) (lf 1302673)) (node (lf 11437512780695877238806) (lf 1103500665894404116) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 193520556818520) (lf 1507360) (lf 193520556818520) (lf 193520556818520)) (lf 3473749)) (node (node (lf 14563844233) (lf 136352327729216) (lf 14563844233) (lf 14563844233)) (node (lf 7084410014100092207262) (lf 6124985639985762959368) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7315742765) (lf 7969885243834116915238) (lf 7315742765) (lf 7315742765)) (lf 105562176487435)) (node (node (lf 11208532131) (lf 9150620988537844842550) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177416278150) (lf 6493947545257412608012) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 17114783927) (lf 1138794))) (node (node (node (lf 13221601413) (lf 7822239228152575868956) (lf 13221601413) (lf 13221601413)) (node (lf 3288719399) (lf 1117009263874359380) (lf 3288719399) (lf 3288719399)) (node (lf 53332287332425) (lf 828753600967917590) (lf 53332287332425) (lf 53332287332425)) (lf 3309861)) (node (node (lf 3288473613) (lf 9371783753541599313964) (lf 3288473613) (lf 3288473613)) (node (lf 12953526455) (lf 2007072) (lf 12953526455) (lf 12953526455)) (node (lf 15369789603) (lf 6494019616045590200356) (lf 15369789603) (lf 15369789603)) (lf 3506533)) (node (node (lf 12550627475) (lf 139652204838996) (lf 12550627475) (lf 12550627475)) (node (lf 869299194305118384) (lf 6272631650169745866760) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1958125) (lf 12349472816) (lf 1958125) (lf 1958125)) (lf 1116978478823964700)) (node (node (lf 94569074278532) (lf 9150539925943575281722) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564270217) (lf 7305649320498383061004) (lf 14564270217) (lf 14564270217)) (lf 2007261) (lf 900822189115768890))) (node (node (node (lf 9740205138888510980100) (lf 704552) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819226791) (lf 9150621013826612281444) (lf 12819226791) (lf 12819226791)) (node (lf 14967087259) (lf 118757322850326) (lf 14967087259) (lf 14967087259)) (lf 3309873)) (node (node (lf 10403111059) (lf 9150620983040286703660) (lf 10403111059) (lf 10403111059)) (node (lf 102816351084699) (lf 16443064362) (lf 102816351084699) (lf 102816351084699)) (node (lf 61029808365639) (lf 12349374500) (lf 61029808365639) (lf 61029808365639)) (lf 3359091)) (node (node (lf 121506572181645) (lf 15435907174) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161633475) (lf 828759097586614280) (lf 14161633475) (lf 14161633475)) (node (lf 2023669) (lf 13154844740) (lf 2023669) (lf 2023669)) (lf 9329000488)) (node (node (lf 1035927981531652230) (lf 9372062984415078187066) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449862223) (lf 7969885229540465754124) (lf 7449862223) (lf 7449862223)) (lf 140204243271902) (lf 1117002668079775816)))) (node (node (node (node (lf 1597573) (lf 1117015861950873696) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 8265096218100487585864) (lf 1417261) (lf 1417261)) (node (lf 12544308436063486509076) (lf 9932374036) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3244301)) (node (node (lf 86321394720901) (lf 116555346772008) (lf 86321394720901) (lf 86321394720901)) (node (lf 12282388643) (lf 891789699885613068) (lf 12282388643) (lf 12282388643)) (node (lf 69825498701911) (lf 108861986488346) (lf 69825498701911) (lf 69825498701911)) (lf 3227975)) (node (node (lf 10256777044239291965446) (lf 125356808634426) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 96114251527134608588390430) (lf 1103500669115629636) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 16711983305) (lf 7969786164642314584102) (lf 16711983305) (lf 16711983305)) (lf 3359103)) (node (node (lf 14966579351) (lf 9150485880549023481910) (lf 14966579351) (lf 14966579351)) (node (lf 47833655337027) (lf 8781623031379431981064) (lf 47833655337027) (lf 47833655337027)) (node (lf 8121147479) (lf 7969885260326791331908) (lf 8121147479) (lf 8121147479)) (lf 14228185172))) (node (node (node (lf 4630585349) (lf 94568469331996) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577765) (lf 116555346788436) (lf 130304007577765) (lf 130304007577765)) (node (lf 47834326425623) (lf 122055723565076) (lf 47834326425623) (lf 47834326425623)) (lf 3277079)) (node (node (lf 1433739) (lf 116559775957036) (lf 1433739) (lf 1433739)) (node (lf 105015777091751) (lf 16442900502) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025212121) (lf 13288128544) (lf 123710025212121) (lf 123710025212121)) (lf 3490135)) (node (node (lf 118757323341960) (lf 123158724870216) (lf 118757323341960) (lf 118757323341960)) (node (lf 9371810785588483047582) (lf 6272568599774962565128) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1941733) (lf 8191327237512327004198) (lf 1941733) (lf 1941733)) (lf 774704906874748956)) (node (node (lf 11476983971) (lf 7822284280641524072506) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 84671790792716) (lf 40136939708425) (lf 40136939708425)) (lf 206716307161204) (lf 17046757502))) (node (node (node (lf 7231862348606289805445) (lf 954848890023739420) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4228243499) (lf 1117015860944044118) (lf 4228243499) (lf 4228243499)) (node (lf 123709622493385) (lf 828755799991205910) (lf 123709622493385) (lf 123709622493385)) (lf 3457321)) (node (node (lf 9731940489) (lf 900814490588217388) (lf 9731940489) (lf 9731940489)) (node (lf 136352328261814) (lf 134702523777060) (lf 136352328261814) (lf 136352328261814)) (node (lf 13134604257418382426180) (lf 7453250307880231714852) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3424615)) (node (node (lf 18143888236557) (lf 868438) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115490054320) (lf 90169080578056) (lf 106115490054320) (lf 106115490054320)) (node (lf 15973843120) (lf 7305793455477668479024) (lf 15973843120) (lf 15973843120)) (lf 1138728)) (node (node (lf 125355869642884) (lf 1144016568389910586) (lf 125355869642884) (lf 125355869642884)) (node (lf 7181262915) (lf 828755799320117260) (lf 7181262915) (lf 7181262915)) (lf 1810621) (lf 1035933476472012864))) (node (node (node (lf 900799099506311300) (lf 868392) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1450033) (lf 9372063008604333998182) (lf 1450033) (lf 1450033)) (node (lf 14967005387) (lf 765696601867157530) (lf 14967005387) (lf 14967005387)) (lf 3473719)) (node (node (lf 14161240211) (lf 9372062976718496792620) (lf 14161240211) (lf 14161240211)) (node (lf 846779546229620890) (lf 1103490772168654896) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 13208400238163494748198) (lf 107763145932836) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375481)) (node (node (lf 990895282651873420) (lf 17046683754) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4899512387) (lf 882806691161735176) (lf 4899512387) (lf 4899512387)) (node (lf 2023651) (lf 999907981276201030) (lf 2023651) (lf 2023651)) (lf 11543830572)) (node (node (lf 26940786663433) (lf 9150485886046581620800) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966972615) (lf 130851279847436) (lf 14966972615) (lf 14966972615)) (lf 3162371) (lf 1008922873824018516)))) (node (node (node (node (lf 1597575) (lf 1117018060974129252) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 1008916274136924232) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510599237829) (lf 90169885884436) (lf 121510599237829) (lf 121510599237829)) (lf 3211535)) (node (node (lf 6346382602072256233604) (lf 125351037157416) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 837769598262853778) (lf 1103472078591655956) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101321375) (lf 765702099425329184) (lf 15101321375) (lf 15101321375)) (lf 3457353)) (node (node (lf 819742003734659206) (lf 139650460008506) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200686117047) (lf 16443490398) (lf 140200686117047) (lf 140200686117047)) (node (lf 61030076604459) (lf 891813892429758502) (lf 61030076604459) (lf 61030076604459)) (lf 3473791)) (node (node (lf 53330676293661) (lf 9371900852629469298742) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630687899719) (lf 7010429357724455305228) (lf 56630687899719) (lf 56630687899719)) (node (lf 8523800631) (lf 118760544075846) (lf 8523800631) (lf 8523800631)) (lf 15301640203))) (node (node (node (lf 4630683653) (lf 116558702215196) (lf 4630683653) (lf 4630683653)) (node (lf 130303739076749) (lf 1008922871877861460) (lf 130303739076749) (lf 130303739076749)) (node (lf 103367511432038939215052822) (lf 7010456384819777716246) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3293467)) (node (node (lf 1695879) (lf 126455380754476) (lf 1695879) (lf 1695879)) (node (lf 135802102669479) (lf 134702523695130) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101313240) (lf 14898937888) (lf 15101313240) (lf 15101313240)) (lf 3440993)) (node (node (lf 1269787) (lf 136352864600136) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 6272586614173472079880) (lf 175926223028272) (lf 175926223028272)) (node (lf 69826438324327) (lf 909828291207708714) (lf 69826438324327) (lf 69826438324327)) (lf 954848892238331932)) (node (node (lf 15235113123) (lf 8486367067296275890234) (lf 15235113123) (lf 15235113123)) (node (lf 12101460469257547055112) (lf 101164465258508) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 16711884985) (lf 100064618528822))) (node (node (node (lf 319495) (lf 1026906484061798428) (lf 319495) (lf 319495)) (node (lf 7449600047) (lf 1144039658134208598) (lf 7449600047) (lf 7449600047)) (node (lf 16711885013) (lf 12349259798) (lf 16711885013) (lf 16711885013)) (lf 3244331)) (node (node (lf 1204243) (lf 9150539918246993887276) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957909018) (lf 16443015204) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 13134604257418382180388) (lf 828759099465662500) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3391851)) (node (node (lf 1279039888305635340) (lf 126458870415456) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 6644359235) (lf 7305658325498614562824) (lf 6644359235) (lf 6644359235)) (node (lf 974931) (lf 7969885249331675054128) (lf 974931) (lf 974931)) (lf 105562176487464)) (node (node (lf 56628540153895) (lf 9371954898024021098554) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495254454881517580) (lf 96766418878476) (lf 1495254454881517580) (lf 1495254454881517580)) (lf 14093884496544902529118) (lf 954873081225707592))) (node (node (node (lf 352267) (lf 102260353220648) (lf 352267) (lf 352267)) (node (lf 11215908654132681310224) (lf 1103472077786349576) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 122060556353690) (lf 10335027226) (lf 122060556353690) (lf 122060556353690)) (lf 3440955)) (node (node (lf 10182981046450943836164) (lf 116560447045686) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12685107357) (lf 134703329247300) (lf 12685107357) (lf 12685107357)) (node (lf 16040911047) (lf 122056797306916) (lf 16040911047) (lf 16040911047)) (lf 3473785)) (node (node (lf 2214846487) (lf 837769592020877366) (lf 2214846487) (lf 2214846487)) (node (lf 6778691653) (lf 999900281473581064) (lf 6778691653) (lf 6778691653)) (node (lf 1859763) (lf 14899675230) (lf 1859763) (lf 1859763)) (lf 900814492802809900)) (node (node (lf 1400875) (lf 1008911876090413120) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 6125012668180596998164) (lf 5839167571) (lf 5839167571)) (lf 3285391) (lf 116557561544788))))) (node (node (node (node (node (lf 286739) (lf 126452897726550) (lf 286739) (lf 286739)) (node (lf 102816082665643) (lf 1026926275271098432) (lf 102816082665643) (lf 102816082665643)) (node (lf 1728707) (lf 84672327663636) (lf 1728707) (lf 1728707)) (lf 3178761)) (node (node (lf 1663115) (lf 954873077803057192) (lf 1663115) (lf 1663115)) (node (lf 12953460881) (lf 1103489669972656136) (lf 12953460881) (lf 12953460881)) (node (lf 1810645) (lf 90170288537626) (lf 1810645) (lf 1810645)) (lf 3375425)) (node (node (lf 14295408773) (lf 12214681654) (lf 14295408773) (lf 14295408773)) (node (lf 1564735) (lf 2007224) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 7231889380094826070054) (lf 1892581) (lf 1892581)) (lf 3375485)) (node (node (lf 4228112407) (lf 7379562420672666271798) (lf 4228112407) (lf 4228112407)) (node (lf 954873085387358340) (lf 7969885227341442498568) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 958549) (lf 7969885257028256448574) (lf 958549) (lf 958549)) (lf 1116987274916986924))) (node (node (node (lf 1597587) (lf 136348770959466) (lf 1597587) (lf 1597587)) (node (lf 97318390292645) (lf 1026930673317609544) (lf 97318390292645) (lf 97318390292645)) (node (lf 9002984002601856041108) (lf 12349243412) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3178773)) (node (node (lf 81605370723245044590002182) (lf 1117018059967332392) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 65424633159703) (lf 1103486372243030036) (lf 65424633159703) (lf 65424633159703)) (node (lf 1144037465621381278) (lf 101166478606368) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3375445)) (node (node (lf 14563860617) (lf 125357211287616) (lf 14563860617) (lf 14563860617)) (node (lf 140200551866527) (lf 6493884492663606050824) (lf 140200551866527) (lf 140200551866527)) (node (lf 1941613) (lf 7969849215037097885734) (lf 1941613) (lf 1941613)) (lf 9060024331)) (node (node (lf 2617548835) (lf 8486529194683838267446) (lf 2617548835) (lf 2617548835)) (node (lf 927851487757353094) (lf 6051225687487578062860) (lf 927851487757353094) (lf 927851487757353094)) (lf 16712130791) (lf 868359))) (node (node (node (lf 13221568645) (lf 10469851164) (lf 13221568645) (lf 13221568645)) (node (lf 8707709974640019669132) (lf 9371972926716181774420) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53332287348809) (lf 6272631657866327261206) (lf 53332287348809) (lf 53332287348809)) (lf 3244321)) (node (node (lf 1187857) (lf 8264979109117012951084) (lf 1187857) (lf 1187857)) (node (lf 9076626847213796245654) (lf 16443179040) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181492323) (lf 7305658340891777351716) (lf 7181492323) (lf 7181492323)) (lf 3391845)) (node (node (lf 10537361555) (lf 126458065109076) (lf 10537361555) (lf 10537361555)) (node (lf 106115691421873) (lf 792708304429383688) (lf 106115691421873) (lf 106115691421873)) (node (lf 17114718415) (lf 108863060230186) (lf 17114718415) (lf 17114718415)) (lf 1035913685531148316)) (node (node (lf 88255274378863047984037892) (lf 9150485882748046737466) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564270277) (lf 6125057699778824273932) (lf 14564270277) (lf 14564270277)) (lf 1007725) (lf 1116992772206690358))) (node (node (node (lf 1630343) (lf 12885426216) (lf 1630343) (lf 1630343)) (node (lf 11745452199) (lf 1026943867457142880) (lf 11745452199) (lf 11745452199)) (node (lf 1117015867454554312) (lf 108861718052886) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3522861)) (node (node (lf 10403094675) (lf 1026915280154820652) (lf 10403094675) (lf 10403094675)) (node (lf 105015911276715) (lf 16443031590) (lf 105015911276715) (lf 105015911276715)) (node (lf 15369543845) (lf 882806693040783396) (lf 15369543845) (lf 15369543845)) (lf 3309935)) (node (node (lf 121506572230805) (lf 15301689444) (lf 121506572230805) (lf 121506572230805)) (node (lf 13624729795) (lf 6494019600652427411464) (lf 13624729795) (lf 13624729795)) (node (lf 811059) (lf 12752191550) (lf 811059) (lf 811059)) (lf 125353386082344)) (node (node (lf 819750800901554310) (lf 9371981919621785370682) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731147) (lf 107761535320076) (lf 7449731147) (lf 7449731147)) (lf 140204310388927) (lf 1026930675263766600)))) (node (node (node (node (lf 1138821) (lf 139647037456470) (lf 1138821) (lf 1138821)) (node (lf 837765199746654346) (lf 1144019866924957760) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12544308436063486623812) (lf 101165002129428) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3293449)) (node (node (lf 3020005381) (lf 1008922871206674472) (lf 3020005381) (lf 3020005381)) (node (lf 3691405347) (lf 76973665943564) (lf 3691405347) (lf 3691405347)) (node (lf 14832803997) (lf 93468823470106) (lf 14832803997) (lf 14832803997)) (lf 3522881)) (node (node (lf 10256632915856606773254) (lf 109963645616186) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576148527) (lf 13154295876) (lf 34638576148527) (lf 34638576148527)) (node (lf 16711999689) (lf 7305703377987562766374) (lf 16711999689) (lf 16711999689)) (lf 3473789)) (node (node (lf 12819095707) (lf 8412580088802280210486) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276696404100) (lf 122054918258696) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2023543) (lf 8191327250706466537534) (lf 2023543) (lf 2023543)) (lf 12886007872))) (node (node (node (lf 872488965) (lf 954848888546983964) (lf 872488965) (lf 872488965)) (node (lf 103915460059277) (lf 9372062992111659581512) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232775720983) (lf 108861583835156) (lf 52232775720983) (lf 52232775720983)) (lf 3162391)) (node (node (lf 1433745) (lf 100067101294636) (lf 1433745) (lf 1433745)) (node (lf 11437512784544503480342) (lf 134700240994326) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1585320401457315872) (lf 12751192096) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3490133)) (node (node (lf 14564139157) (lf 139650862661696) (lf 14564139157) (lf 14564139157)) (node (lf 9371810785588751548590) (lf 6493920521460625080328) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 893029) (lf 8191246172719034187814) (lf 893029) (lf 893029)) (lf 126452897726475)) (node (node (lf 11476967587) (lf 9371981917422762115126) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177349128326) (lf 828747003226963980) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16577781943) (lf 16644104312))) (node (node (node (lf 11074183301) (lf 819740899860201500) (lf 11074183301) (lf 11074183301)) (node (lf 4228259887) (lf 9372062998708729348180) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769429) (lf 91269531746326) (lf 66526963769429) (lf 66526963769429)) (lf 3162407)) (node (node (lf 2214731785) (lf 8412580083304722071596) (lf 2214731785) (lf 2214731785)) (node (lf 136902151184567) (lf 134704670638112) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504007331) (lf 828755800930730020) (lf 15504007331) (lf 15504007331)) (lf 3539301)) (node (node (lf 6862900449933387776138) (lf 15033172054) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115624304824) (lf 6493992579054663139336) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040960177) (lf 7305766433879904206896) (lf 16040960177) (lf 16040960177)) (lf 1144000076588236828)) (node (node (lf 125355869642914) (lf 9371900854828492554298) (lf 125355869642914) (lf 125355869642914)) (node (lf 972888033719779464) (lf 90169349013516) (lf 972888033719779464) (lf 972888033719779464)) (lf 2007229) (lf 1026922978950807610))) (node (node (node (lf 79791760605864921497911300) (lf 15033172008) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040452263) (lf 1117018059967381604) (lf 16040452263) (lf 16040452263)) (node (lf 14832787659) (lf 122055857782806) (lf 14832787659) (lf 14832787659)) (lf 3359031)) (node (node (lf 12013723795) (lf 9371981911925203976236) (lf 12013723795) (lf 12013723795)) (node (lf 855787295844221098) (lf 1103500667370799146) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 61029808136231) (lf 972878685588357156) (lf 61029808136231) (lf 61029808136231)) (lf 3391859)) (node (node (lf 846763051944411276) (lf 136354877866086) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235375299) (lf 7305703361494888349704) (lf 15235375299) (lf 15235375299)) (node (lf 2007267) (lf 1071964475802632260) (lf 2007267) (lf 2007267)) (lf 136348502523944)) (node (node (lf 8486322024707295297670) (lf 900825484362317888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198023) (lf 8781559983183671934988) (lf 13893198023) (lf 13893198023)) (lf 140204243271870) (lf 1144024265575612488)))) (node (node (node (node (lf 1138823) (lf 1035953267681312868) (lf 1138823) (lf 1138823)) (node (lf 26941055131685) (lf 8412670170690432434248) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307530437) (lf 972858889278324756) (lf 119311307530437) (lf 119311307530437)) (lf 3260685)) (node (node (lf 95117487743109) (lf 1117009263874179112) (lf 95117487743109) (lf 95117487743109)) (node (lf 12282388627) (lf 16442818572) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701855) (lf 118757591285786) (lf 69825498701855) (lf 69825498701855)) (lf 3260743)) (node (node (lf 84023517546408279781031942) (lf 126456320278586) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 96114251522628260181950494) (lf 16443293766) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 2040009) (lf 8781442903887011250214) (lf 2040009) (lf 2040009)) (lf 3383707)) (node (node (lf 14966841503) (lf 9371846809433940754486) (lf 14966841503) (lf 14966841503)) (node (lf 56629748359235) (lf 6124985642184786214924) (lf 56629748359235) (lf 56629748359235)) (node (lf 8121147447) (lf 118760409858116) (lf 8121147447) (lf 8121147447)) (lf 1106006))) (node (node (node (lf 1409392645) (lf 100066027552796) (lf 1409392645) (lf 1409392645)) (node (lf 103915728511117) (lf 1117009263874195540) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232641372183) (lf 8191327227616722354196) (lf 52232641372183) (lf 52232641372183)) (lf 3293463)) (node (node (lf 1695883) (lf 11543429164) (lf 1695883) (lf 1695883)) (node (lf 105015777091735) (lf 1103500666028621846) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709958095064) (lf 972886377069330464) (lf 123709958095064) (lf 123709958095064)) (lf 3318163)) (node (node (lf 118759605059732) (lf 125357748158536) (lf 118759605059732) (lf 118759605059732)) (node (lf 9371806279240076607646) (lf 7305586267904576503816) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1941677) (lf 8781623047872106397734) (lf 1941677) (lf 1941677)) (lf 10470088732)) (node (node (lf 12013854883) (lf 864793388808405050) (lf 12013854883) (lf 12013854883)) (node (lf 48933166964745) (lf 7969687071156861091852) (lf 48933166964745) (lf 48933166964745)) (lf 1693419988264583256) (lf 837769595577647158))) (node (node (node (lf 1105927) (lf 9150539909450900865052) (lf 1105927) (lf 1105927)) (node (lf 7449468971) (lf 1144037459110920278) (lf 7449468971) (lf 7449468971)) (node (lf 136904298930389) (lf 96767089967126) (lf 136904298930389) (lf 136904298930389)) (lf 3522857)) (node (node (lf 11879456909) (lf 9150485875051465343020) (lf 11879456909) (lf 11879456909)) (node (lf 1531963) (lf 101166076616740) (lf 1531963) (lf 1531963)) (node (lf 13134604257418382426148) (lf 93469494558756) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3457383)) (node (node (lf 15944730714125) (lf 16643981398) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 7969732104954111623176) (lf 4765294659) (lf 4765294659)) (node (lf 958515) (lf 7453367408067613327408) (lf 958515) (lf 958515)) (lf 100064618266664)) (node (node (lf 30239321546787) (lf 8486511182484352008250) (lf 30239321546787) (lf 30239321546787)) (node (lf 113263322349706) (lf 7231889365801174908940) (lf 113263322349706) (lf 113263322349706)) (lf 134156258083004) (lf 105562176831552))) (node (node (node (lf 1138699) (lf 16643981352) (lf 1138699) (lf 1138699)) (node (lf 35737416605737) (lf 1144050653250650218) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967005339) (lf 101165404782618) (lf 14967005339) (lf 14967005339)) (lf 3522871)) (node (node (lf 7748434236364146507923) (lf 102266795671606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855786745484361882) (lf 16443113520) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 13208400242012120989734) (lf 108862657576996) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3408249)) (node (node (lf 8117414155484147122316) (lf 139654620758136) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5704851525) (lf 891813890416492552) (lf 5704851525) (lf 5704851525)) (node (lf 2023635) (lf 1071965575314260038) (lf 2023635) (lf 2023635)) (lf 11543863340)) (node (node (lf 26940786647049) (lf 9371846814931498893376) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714439) (lf 8191327223218675843084) (lf 16040714439) (lf 16040714439)) (lf 3195139) (lf 1008922874092453972)))) (node (node (node (node (lf 1204363) (lf 1117018061242564708) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 1035937872303800392) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311307415701) (lf 6494001592850987663380) (lf 119311307415701) (lf 119311307415701)) (lf 3244303)) (node (node (lf 702640716170477700) (lf 7114244136) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1499191) (lf 1103473178103300116) (lf 1499191) (lf 1499191)) (node (lf 140202833862863) (lf 792723697592205344) (lf 140202833862863) (lf 140202833862863)) (lf 3490121)) (node (node (lf 10134659209) (lf 109964048269376) (lf 10134659209) (lf 10134659209)) (node (lf 140200686117039) (lf 16443621486) (lf 140200686117039) (lf 140200686117039)) (node (lf 109412288176133265261609034) (lf 12349390886) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3506559)) (node (node (lf 10625612834976808796176) (lf 1116992771199778870) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56630687883331) (lf 7305577262904345001996) (lf 56630687883331) (lf 56630687883331)) (node (lf 7986798679) (lf 122059079008326) (lf 7986798679) (lf 7986798679)) (lf 15301959780))) (node (node (node (lf 4630814725) (lf 10469687324) (lf 4630814725) (lf 4630814725)) (node (lf 6936768500368374268044) (lf 9150593983432754987092) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1777753) (lf 84672461881366) (lf 1777753) (lf 1777753)) (lf 3391773)) (node (node (lf 1433759) (lf 11543593004) (lf 1433759) (lf 1433759)) (node (lf 105015642841239) (lf 1103489671180615706) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101296856) (lf 999917870841004064) (lf 15101296856) (lf 15101296856)) (lf 3490145)) (node (node (lf 85231410240267290920763402) (lf 139651399532616) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926223028256) (lf 84671522357256) (lf 175926223028256) (lf 175926223028256)) (node (lf 69826438291535) (lf 12349423658) (lf 69826438291535) (lf 69826438291535)) (lf 85771235803164)) (node (node (lf 8338730055520019054755) (lf 9150449853951027707962) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490512069) (lf 855760899175350284) (lf 13490512069) (lf 13490512069)) (lf 1121531563521802424) (lf 100064886964278))) (node (node (node (lf 581639) (lf 9372062967922403770396) (lf 581639) (lf 581639)) (node (lf 11879702699) (lf 1117019159478976598) (lf 11879702699) (lf 11879702699)) (node (lf 136904298930377) (lf 972878684648833046) (lf 136904298930377) (lf 136904298930377)) (lf 3309867)) (node (node (lf 1543675923) (lf 1026915279752052780) (lf 1543675923) (lf 1543675923)) (node (lf 11585104751532957843482) (lf 1103500666968145956) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15369789637) (lf 7305703376888051138596) (lf 15369789637) (lf 15369789637)) (lf 3441003)) (node (node (lf 1279038238836817932) (lf 15033253984) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13356277955) (lf 91268592222216) (lf 13356277955) (lf 13356277955)) (node (lf 974899) (lf 118759067680816) (lf 974899) (lf 974899)) (lf 109960223064104)) (node (node (lf 30239724199971) (lf 1026922976736215098) (lf 30239724199971) (lf 30239724199971)) (node (lf 182526178525196) (lf 7969786150348663422988) (lf 182526178525196) (lf 182526178525196)) (lf 14093884496544902529086) (lf 109960223178824))) (node (node (node (lf 614411) (lf 102261695397928) (lf 614411) (lf 614411)) (node (lf 11879702701) (lf 1103473177297993736) (lf 11879702701) (lf 11879702701)) (node (lf 122060556288154) (lf 972862187813208090) (lf 122060556288154) (lf 122060556288154)) (lf 3473723)) (node (node (lf 10537312403) (lf 12214517814) (lf 10537312403) (lf 10537312403)) (node (lf 12953559213) (lf 108864000139334) (lf 12953559213) (lf 12953559213)) (node (lf 16040911015) (lf 130852890460196) (lf 16040911015) (lf 16040911015)) (lf 3506553)) (node (node (lf 4228128799) (lf 8264979114614571089974) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182403) (lf 1071957875511640072) (lf 125908377182403) (lf 125908377182403)) (node (lf 1728691) (lf 999917876880851032) (lf 1728691) (lf 1728691)) (lf 954857688331354156)) (node (node (lf 58827831877675) (lf 1116998268757917760) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839151123) (lf 6272586620770541846548) (lf 5839151123) (lf 5839151123)) (lf 3318163) (lf 1117009264881107028))))))
set_option maxRecDepth 524288 in
private def p24003 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b52359c6fb0d651a6e37d869a8ce71bec33946c18df61b22348c70b0e11198e38586628c7f1c2c31f45f98de617e2315c6f30c55186e381861a8beb1c0c2fa468f8d221a3a333c6910ccd195e34886568c871a4432146bf8d821afa357c6c10d5d1a9636086a48d3f1b0434f46418d821902370c6eb0dc11b5e37586d68d471bac351469d8dd61a72365c6eb0d9515ae38b856a8db71c5c36d46d18e2e1b42342c6850dd11ade35b86e68c9b1adc32646498dca19222fbc7050bed192e382864a8b931c4c2e4470d8e221722384c7090b911bb638785c88bf71c342e4456b8dda15aa005c5fb001517e62fc800a8bef17dc00545f58bea002a72fc0cf00b2397a744c2690636084a716c0e300b638b26f9c48f1be539260328e488bc317042f04de7810a379a6f1c0851bc5028e04080a283cf01940f343d7810e0f5a0f7c06503dd07ae03281ea83d301940f441ed80ca07b2109c0850425082e042820a841b0214106420f810a083a108c085042110962c684248753019c1d4411d80c6047204ec081013913a62c584e88857163421544278b1a109a211c58d084510a62c6842880eb018403a45bf8b1216fa0a7c083029d0eae03383aa875b019c1d64dc586ce37126dfc0451b7d27f603289fc9d0f132c1b84e5f9cbe01aa742c2150399199637586649c73034471c417185fe09020b7c1710baa05ba72cc1f104f5393e0c28e591c9e067a72cc18500ba0a9472c40a18102085405043af80ce0eba340c6330d0118e638186389d07037c0874e81804e0e3273fc51705a939be0d6826f00ca39ba73ec029071939ee0d681d29b6f02146db4e7984d6152a310c061008a01d2053c621014d39de09282ca9cd301747344e7588c212fa739c3c500e939c619d819e9cdf13fc0f446938d26181a736c08504be0312735c285018919b6053866d0221000e15280028c47029c31186b70dce150a32ec60b0cb9189631280a69c6301640884e238a0e074a30dc61b014d1bbe38586ef0ad519ae02c81f3006601aa328c28306a118de305866a800f033c0fa824d0007016431b86b70ca2078400380031c4518de02c860f0c6e38c2734c0e3030601f416c82a5027e3964733c6330c75389e00580a71c4e17da714c0851c511a0e0d782448c7b1a0c35b863c9ccb012c11681af0399187630e80a68c5318a407d4e639c960d0a730c0d70511397e71f819e9cbb0164064809300da396e30586149cb3038c087420185b2080272bc07d0401390e2c18e429cab09dc1a14e5386160cf233dc70b0cf5394602c80cf02fa067c0878e4f8c66191a32fc65f0d6e1862726c0d704660a22719c08101ae08cc7194e4b8df21a2a724c26103cd391e2da8e458b921bdc38587088cab1bac32a4e438b2216d237cc6fb0df1390631180a69bf70b341a746b58d6a1b0438f46a98e161aa233ccdfb0cf117862cd84950bc138160c783368e2b1c5c38a8e048c5318a438286088cb31c0c32c4e3f8c8e182e379860a9c7301740fa8e38822f016c053866d022d38f638b86789c7702040504e39806201aa309c7050c2519a6334827a9c6f18142f04e358b0618147024e338096027232dc7050cb505de020804302ed187e30f80a68d2b1bcc34a4e3180d600040874e2f8cda029a2fec5fd014d18ce37986328cdb18cc379861e8bfb17f431045ff8bfe19b270fc53d117918be381862e9c37143403a463580d6029c70d86068bfb17f431a810e813f020404f464f9c3e193a716c183021d38ae381864e9c5306bc10946938e061a4a713c7050c39389605682889c47043c0358e218c5e387e38186069c3b1c1431441d5810a075236ec70b0db90756134820e839f073c00981d48cd3029c3348e1b8e06186a70cc0ad015e0cda70bc5910bbe36b66d685b29c2b019c1af83aa9c270054708c0290399383e2cc8daf8bbe181638a86050e0f1c1c2e443318b2236ba197c331017e0cba706c0c1066519de2a285ee8c07180c33b4e0b836e06e42c04c5183ba3142704c5a508ba162416985be9c0f164c2d94e058b2237c2300c6010df216ca701c59f073a10e2700c58905a216fa6ffc0c3094d0b3e2d48589059e16fa6fecdc7005537ee30286869bf316742f04df78d0e19be38b866e9beb067419f4df3820a05ca6f8c5c10bc11bc6378856a8d571bec3554def8b4a17ba6f6c3490aaa17442de84be8d631c5c3584deb85e20bcc14c820c9bd337a42c04281850e0a04062454d8a9a175a6f4c025004e13426f3c1bd04d608326f2c3010bad378e133820c9bc316cc6efc4ad0df21bec35e4ddd8b3a0c341554ddb8b0e110c1fe840e9bb3004401383869baf0c6c1784dd584f6193c38186689ba70bec17a4dd185fe175a1d3c067074d1a5e34b8dcf8dca18d26e6c0b7017a00aa6e5c58509ba37262e486c90df61c326e3c1b1036616026e2c06707de0e9a6e1c3f9018937062c485a50b7d36fe03080d900e936f603083cb00e936ee2e4833d0e121c2c3444db98606175a6dbc26b041d36d62c185b509ae36ce37b86c78e161b1a6d8c5c90cca1bac3874daf8b6a177c6d6c6f51b571c5c38a4da78b06114c2dc45b78b06165c2db44058806101401549fd836a099c0f749f1888e369a4f7c9ef0892112c4f849ef93de114c4fe4da993fe280c22389f483f307740fc45b38b0616ca6d3c39d0775) (q (ReplayFast.packedGroup 6 0x1c8c39983d307aa0234047817d01c6075c7134b9d85b20d143b680b50042079c04283491ee214d43aa881b9eda3dcc39d476d83fe1eb21a2c2d9068a07fc10a8081001e00840418f710a6a1d243b681d1174e206a1a2c0850106323a16cc081010a020c1a58b9d05b22eac04080830436085c5d642d9868a1ce43cf82d917312e761a2834b0e7208540078021039a320c7b9879f05b30b645ce479f99163d823aac75503861e7a5ffc4c509ad2eee0438083093611fa5ccc08517fe2e640aa815718192e665ff8081010a2e640a98bba9ee702040428bc902aa32727b8c0870106175c2b88480974f02440e18ba69edf0c040408083091205d27b6ccd1188e0a946614c8b810e020c2438f6c97572eac10e8c8a990702040428083174e320410c8c829edb10042404f6b801e00840e64abb8166007c08e42e18b8a021404182e115763a0a7b4cbef048d3d9e29b82448cff1b8433f4c758dda1b2c26a4bff810202140418bab18ea05645ff4f658f8a0c4c4144f63848e3d4e007802103a53b6676c8520982317143484bbf8eee14b43d64bb18b8a3d4a5cec08101062ec45ce8c1102ae2efa5d8cbb118f13d8600f800f02113d7e29687c49ebb1ff422788129eb70204041848d02e92ed60ac81531769300e782840e9763300c0ac8bb0973b054c0aa8b9c978b055c5e24f5984ce06d40f44f5784c23d32443c89106f2221a7aac55b0aca10e2707c5c10a5a14f47074f538a5a07fc3838e3d05b53d460dd81bd0b013d3e2c081bd05e93d360d681e89e9701740d385f49e93038c3364f4780fe0f9430d4f4589562e3a0e2c1f3034e07127a1c0d7045238ea7a0c18f05d6053a79fc3f707593cf612f8227035e082a38ac7150de93cee6d985b489b7131426d4f399e62031404182f49e6f0df41bb87e6855f39142db42a98552157c1574e578d0a198232fc1ab0126197c72b413f8306038c09f4f3584c60a2272dc2191c72396c0494f338d7e1c32798c08504d20312797c5f70c1119b602d866c9e5b060c09f8e670221197632e8e569e5706ac72b4f298352086c72b418d831a03b408e4f0d87de3c32717c17d1c5e0452793c18f05d609a41964f2581ae38ea791c31905260bba790c307069d34660ee8d189e3f130c26b4f1d87fa11042084f1b8da21b1278cc3fd1e311c7e35f871e9e3311042f084110d561c6a78bc48b0bad3c56073814e9e2709a419a4f1189320f5a787c40108453c361b383a89e171b0436f4f098a6a175a1c7c3030a6e175a1c2c385002a0e3a783c053071d3c16357870c9e07121c20084249da714a47694f018d521b1c26a8565081d3bfe20084289dfb0c2c16f45238e0e1b6c2914efb870210aa77cc6ed0dc2149277bc49108f93bd62448eee9de71aa424a8ef18d7612b2777c14908f93bb62c885b29dd71bdc2d94ee9899a132c0154ee7880211ea735c27f1cd53b9617d85d69dc715240624e4b9c960cfa770c459096d3b7e08284249dbb11142d94edb888a3b4276cc6e10dd93b5e09781729dab0a0c2aa4ed380fe01f47654ed19c8a16ca767c5e905e13b360ce815c9d9713142924e0584d20bac70240058c3e00140f14ec980220732763c04d013d0c5e16c83169d8b013c0e94ec3806e016c0658ec10df618bc3084ec182b2024a5f7c58b03a51a4e2468178874700d41da83a30d2601b25f4cbef09de2fa275fc46109793af606c8dbd808e36f275dc33b1d7305fc72f4eb7830e0a9408740f5829e03d423d4eb5879a01d2759c04d1c753ac611b85d686d70dac1b485809d5f151c2f641e1834e19ac32781e09d5b0d2c2eb4eab8aa6175a754c0491c753a9e199833505fa3a82132c26505113a960cb832c9d470b640c2813e9d430a4c17a4e9f860614dc1234e9d832e370a74dc3f5075d370e1388dc29d330fd41d64e979c7e068274ac35f1d270fd41d34e91805e01aa747c6ed0d460f72746c29f06593a2e27e83ae847b04446e7800a847708f411d85d69d0738f43834e73853e0b5272ec35f070d38de01483889c6b16242eb4e1b9c360cb2718c01b03993886025809e9c3709c42f642438082027a11fc2430ba608fa70bc35f077e0e2a6fcc5eb04e20cd2315cdc909b5185e273838a8c2b038c0bd86150c22185c31986390c92043c09f819f053e0b5c19c832c81f718ac07d4da986be0e2a4f7c04901451c5e2e483658d1e0cfa1b1c36506c61602389c21501391c460358e211c59181630285dc8e1f1c3435f84ac85830b042bc82c88e17170471b420180fa0802384c5c11c691c1603c8e5c86631704198470393de36a237dc17d1d051bce0308e1a8de3019c73946eb82fa38c2003c17d000d1ba602781cc8dcf170470b46e58b8237e2037c05900dd01ae02c806a80db016403645238b86148a292c5c30a4914862e185208a3f170c28f44d98b0a136226dc58509b504fe03d813e83c301740f0420380fa080a0a0c07b0281050e03d81428747017c1d1409380f2024a1d2c05f0749078e02e81e28223016c088411380b6044a08ac05b0229043e02d810e882b161c20a44138b0e104a208c587082116d62c185b48bbb17042ee42db8b8a0b6a170c5c505c10b7e2e282de85bb171416e45b98b0616e2207c587081d177e2e085de8bc717042f144dd8b0a137226ac58509a9135e2c284d68dab1bec37846c98df6) (ReplayFast.packedGroup 6 0x367a403c5170ebd1ff6033806300c22e4c59d843117111fde0e880610fee2df40e887f70ff920061db84310fbd1ff603180671afe35d463083b70862145c3ef47fb900e1ef40ee87628fef02f405c85bf0b4a129a0e8c1d1017202f425385bd1af91fce18686e50fcb0cf43f0c68f0e411f4618d82f906a11f3624485d68ecf0194031832305260b2a3b0c1f503e63372164c7b9051707743f441d1887e119422e85bd1afa1f442d2850b0a221d843e7801d001a0e2c03082c903a21fa43fd881706f62dd40f98ce683a30074006838b03ba074414542c980ce01845bb81f319d1074627781d085170194031828b05921ee20e8c06700ca018c03081d1073a17ac16487bc8ec30074006838b00ce1d8c3af87610ed61d9c1ce837b1ad50a2e03280630fbe1f743f187e90fce167c2c383fd03ba130c3dc8323058e1f3414585c50dde3bc23e8c0651a3d1f3e006801b03a51f2e28881d28f8b173c7b447c38af615fc0df47bf8426083414987bb85f60bc23dbc1a704b6078a3cfc3f707511e4e2d685ee8f1b382c0f3466180fa01ec5b582eb167d194e02d81891c8109e61b7858081e303c408e420381aa01d2047c05f09de01fc28e81ab011e078c13c8652811f023c101866104f31a142a0408f84f2023c2a047859c9616e23c1c1651e291e062c0877f87e60dbc1eb477d87a211fa3bdc6ed0dc2147a16ec13d05b91de617c8f228eef018c03081348edb1bdc36384d48ed30be42eb475b8a8a16ac2f647498a5e1d223acc37b0eab131426a474f891a12ea3a6c5ad063a17c23a4c37909a91d1e2e985d102ea3aa40b9474580223a0239cc531038609dc112472b861a0cfa19bc4591e050b6602680a283a335bc5bf83b51aed023622e85be8117160c2298ed080ef0234045877b0f6e2aec05a80a90102003c01081e70eb6347c0ed81dd0fa21bcc28387cf03a2070c5a88bcb019231240418c85010e33ac3e8872b0f6e02d40598077054a339419b81830bb2151416c8cf087cb147468b43458d6210ea045c3e501160234242808701060d12045c3e507a6022c04687870e9a024439c81ff104d1ce6040808517a90f9664583e48cef16ac33b43e581160f9404687390a261dc440087870046003c010881f071a07441be81c319cd1ce64008023001e1ce43f6473f838613721f2cf6f19160f9439f83e5011a0204011800f0f021fcc28b87e101220ddc1c38be08e87021c041848908fd1cf65d283d918c90f967b783e48e470d6471343e599160204011800f010a145c1c387230fca1e0c3a187f706ee02441f28bd68e4702343a385bf087e322c2e2873d0efe161c1fe87230e1a1abc207837708ca1df239ec08d0e8e16fc64585c50102021429987450e7a1ff404881ff17a91d162c38f050e891d1e05b80b3010e020c2bb85a5094e120a3a2c3fd0882103c23283770f251cee79984ae8e730e1c399c3771ad90d162408577061f118c2df408b8b8a160c3bb808b1ebe322c3dd87bf05c3165476d408b8eee022c0468f6f068a1ccc18781ff0a5a0a34040808505c22f540aa8ca6861f022c4098777068a021c0418533177611fc4148f65061d1cce3a1828d0b061d245d8831317761d3a1a2c77701163dbc242808d0e8602440408085068a2f52258c6af081d0f960ff88128117022c7b7873886230df4207408b8e66022c64587ba861f1244384408b957602343bb85970b061714043808100ee021404185330e1a1a4435f86f70b661124404828d03fe2ec46468c5517aa34f4188830f011605547a483e509611cce3bb844f0b0617143998f5f0f8a1c1c34881ff0db61bdc2d9855b0b1e157c2c8852117621f2c29d83070bdd1cce2c185c50b6e1bdc5df869087cf303c60081551735023616987b3011a0f9c1ea87790b2e17142c18e470e4714ac3c2467d8102003c042802103a6091a311c081010a091411f85391ea5146e22a842287cf02343bd83d585fe020404282831ecd0236046878c87a70c047ad42d987ce188a047c6b71c81023655d8f6f07a6023404787330f3e2e62047c021042a003c0e6808f016a00840f380a9001e021466183d5199a07d416c8b4c87ab020c0428c81016a00840f383491035023e05a802103ce02141ea851b1a12020404281f3011e2cd4592834916d22d1415281550e75146e0958b990e710f56054800f010a020c64481f3167a0b662898074811b0f4c04682d30f663dbc0108215001e07441ea82d90a361d1216cc2150042003c0e882d90e66146e3aa808501063dcc64042d98a62021404385d10386335466d82d90a36135c3678667044209d42aa43d5842a008400781d107a62aec16987b31ede160c05a80b3010a14ec1ea87230cfa0cc419b88210386334233ec2150042003c0e880b503ce0214041867d038632046618f730e7615140ee87468cfb1f0c2cb828d05b619f433982ab03ba151440c4723842a008400781d1060e1d5405a802103ce0214041881b19010f5610a8021001e074405a81e70b8a02143ac8769051a14c41ea82db060e1d547b643d58b063a0a1e9c08d05a61ecc1a2c1ff05b317142c187c50b2e121c2428f5d0a663b42047c1f303e22d9a046cabb1ede08540078021039a2e7416c83450eda02d401081e7010e020403b80851ee214d43d68755199a3dcc66a8bc919863274623824d0e76))) (q (ReplayFast.packedGroup 6 0x1c460338019049a09641298d4f1e8234e2118c30b17c1082e5a481a301f21cd41058801011205640b7806500ce34ac398871103ea2f541188d5a90031cd40338beb041617542e78b4903462e24388c0cf006202ec05c806700ca018c6958c67192a33dc0be815303e6397c398871106720bf414f82a5065a3612105c0671796082c5f5473583460b9607c88008417068c0ac85d3169202e403380190416053c17d82e50e6a30046a3420b80ca019c69580bb0156006c17e83030602082c6a38c0f0512356a611ce8d1b09303e0ac80cf0062396a5e5c0b901560064006816917960272600c219043630022fcc63301be1bec0eb85f8981b39cc7614c018baa173c0338bd51792337a59ac0bb01562cd25ebc1f319bd2f560068e30979302ec0558ead05112eee055800d045a02720d5c07d035617da5c4c00d003608ec0e64b878af610a25bfc42f088e112c0e88814854701845a541a3834601845bc82a3034604bc5bf4b7d80c6018459c47f987621fe2003c2a5000d1ba674b806a8347068c3748b8900ce30ba0d1c2a303460ed4615812f0dd32df40d1c2a3076200740068387083e0e245c381a300c2139c598806500c62fec6108c1d086e1ba25cec0bb01563ab47588288970f019c6178b87171304bc1514b878762007400683870546107c4004abb803a0034404c41d070d1d761ce8d2c8eaf16542d9442d80320034084435b833a12ca151c2a303461244033875d097a10b41ad8d9d0762019c03187570772364c6338421085e1fc2216c491097a0ec403088090eae0edc21683b30fe210845c1480980ca018c00d8abb076a365c6988c6d177610dc67d86e983e61d8a151c1a30dd20a8c55d8b490922018421684b710112d26033806117090a8e0338063170e0a8c5ce8c671ab610bc5a44b8780ca018c1db8d3118da2e1c6af400181a207d4126861b0cda181c000806a970f10dc5a4c1f50ec52cde24884b88dd31ba43aec06716fe30bc1db8c328dd3068c248806100362cdc5a484b70dd21d741ad8abb085a202640184ab16951d7603280630eba0edc6368bad086e1d8a3aec34b017602ac03382a319ee07cc14487630eba1d94181844710112d260338bd51ae20edc6bd4b378762019c7558bb317922c5c1da83b71b2d2aee0308b8c86b71244033806300c22d245c38f45166e10bc40141a38762068c55d8c0117ae0ed41db835b1712365a1adc35b157612fa40dc81b0bad2f5e0d1835b157630041d88067173a0ee45eb8d928dd308c437441e183e60782600cabb06b6068c0338061170a01845c6806107620ecc5eb8b8297c31c547214bd7971212fa5eac06116f12f2e17d814e8cd308743344bc980ce01845468a8907662a1a5d9c01d001a16342c5838a971300740068421070d1fee1d887fa9577068c55d8b888ff33cdc1bc87f88ecf16b43b34b779eaa13c255dc1a315760dcc033812f16ed2aee1ad81a3076204bc22c87fb1ad92aa6067806500c631946948cf502fa1a523fdc01d001a0e1a34ace970cd50d760f98cec86b72aec3cc42a7854a3612151c06700ca34aa0d1c067185e2dfc55d81a3076a30ac1518b6918390a8e0328c2103e61d920d1c3b116fe0ed455483b7157602ac0328063003a00341518bfb184230ac61984b5182a033c0be84590c2e1fec1c58c1d0bae134c01981a703e619ac304860d0c9619240e381a1034608540a88339013a0c145d081550436301c1728c22854730dc6168117803a003422c8386801313bc12d861f0d2a0e94004835d06b6045c15382a30b6615ac37a4b7f80c22cc255dc06109522dfc59884a915751dbe0ee876e974f131429484d695772dfc55d4b9b8e9606743ec4abb83a201845c48abb17192e26030812f16f12dfe5cd8b89025e2dfa5c4cba7076e2e245d94bc1898613525dfc25900052ece5d383b7076a2e6c0e880650036365c5d98bbb89ce3b125d9c76f175b33ec0f98d30975713bc6984ba783a22aec5cec0671b392e6e0338c2f076a0edc6158b9b173a1f3c60e4b9d80ca30840f981d117312e6e0328c2103a2139c60e81f317331dbc5c4cddf0b712aa600e800d0b1a162c1c58aa896ff309c031806102720ec40e88467083e2df60338b779ae22dd61da8d6c8c2f0074006861696e703f4205846696d3139c3e74b45968a31ec0ab8bc0968b05640a98bb2967b162c7844b3b8b22177259ac23705112aee2298447101520a60e88466904f0bf41994821817a00741eb481f821204ca40dc4e307111cfe298873e90330ff4701481385fe0a0c1aa480782fa186a400c06300c204ca3fdc01d001a138c1c547f783a61f8e29c85d687470ff420742c986ae0e8a145ccc703ee343a0e8c7f705a20744164828b0a2e019c032806300c22d7c62788011a551f06032806116be33240fb8d128eaf1d5c3f1844310051d5e220844d0fbd0b263b28807088e1d8a145c28b0a161f0422387fa8517142c28b82c883a31fdc168828b03a2204c3ab481783e207cc5b948098e62067465b475780ca34c4006801b0a22074c28580610eae33ec0f98b8c8eaf1d5c404876a902318dc13d48098172019c0318c6d1b3a0a942778d8b1bf236923e0c7c103ba2042145c1d11b4607443cb87fd0fee019c03280631012314c63483b705a2145c3af87b90a160a2a409c2d30fed202603387970862) (q (ReplayFast.packedGroup 6 0x117407e80a50c4e18bc2fa81df0df5024e79984b280170ec40308b4b1652002c5b88abb1766082a005c3b100c22e2c1f1807f00ca2d7c06f824d001610dc08b8abb176602ac00681d108ce105c2408e3b17961f8a005c17d01a619b2004c1cd09d1001600080610126001403c807b16522f2c59f40058126000c000800500c200245b8824d0546034c0be81a301be015c0058b83027e0d5c01e81aa827f018402b8b8316d60d5c01e85f7034e2d541158bd48127000c000800500c200245b8824d0e6a0a8c069817d0346037c02b8b8306ae00f409f81d70126002c0cf81ab0bee05440ac8b6b034e2ca45dd8b5483af018400d807d00f61cb45b58b3f059a0d447448e04827f001412680d30176018400d833b170204fc03e866104262daa09fc061170600f41ab817d000a037c02b800b1c3a06ac5b5813f06ee03f2005c6310016187209fc061003205440a98f41167d029606f861b0c4e2dca049c6470c8a18cc30d800b87320442004c0010cba1cd40d182a30b7a00242a980610b9e17541a58b35179218a4594400980c200045c1800300c200040d187350cba15445c883eb000a13bc2de82a304ea037c1ab8a8b1d56002c2838093001210dc32c869707490026000865d087e01845c784b500122e643b2409380c2003403e807916d63d0c59440098346000c000805700120de440e400b800600040d187350cba00142de82a300c209d402b84ef0e5e1dac4118b830013096c27783eb01be0d5c01e85f90dc6150c72186fd0caa07ec0d3800b1b9e196475b8be0800b01940308b5e8003000c1da81a30062197439a83b100ca1cc430b8001014a033c00480051a52024c035820b16d21f02049c3b500ca04fc6944005819e0ec41da873100ae001404981d7027e082c6ac41d78cd6082c670413f876200c406f863a800b05f406780df1c7207d412686070c1618bc71586eb073a0e64002409382fa033c1d883b50e62037c02b8b690416356471c81f5049a181c30587270c3e18bc1cc86ea80130ed4004809316d22f9a049c3b500ca024c5b48d288127056403c80cf0062015c006801b027e01ac0eb86310c263a1404941d782fa033c01880df0df61bac0ed81d7072a0e64713400981be002406780bd017201945e98bcf03e619ac303862f1c5619643758eb717e60e745f284a70f6e17ac5fa40098b7a033c1d883b50e6200c406f815900121c4403586091c3a2dca388c7110f8100262de80cf07620ed4398803101be015c004813f1c723384388ceab0aa60d2c5e48629842a303209fc1590062037c314400980f20022052c3b1076a00c406f806500ae32cc65280a5178601e40648b69194200260d380090cd60e5479740a5814a2da465040a580ca329401881f3034e04fa004c1a703e601e4064866b0c0e18bc7158f4b02220e5c05281e28003068c00187350cba185c1da83b1003a003400088091965000632e83b11576197439a85bd0762000424784668003197439a8003076a16f45878b1300ca34a40be80cf087e068c0558057001a027c5f3807902b21d043a585b90dfe1afc25683e9086e00040048d590aa2366a30bc48508b212a41d883b50e621c443b186170ff632cc7558713166a1f3c5f3815915511c4e28386e98f2e0e743d14617806202ac032801d001a32a46ac8d13019e05f41c5861709a633840f9866b034e1ba4304815102b2192c5ee8713038d1d8e39880650ea61c946ac8d130c2e07cc670473197662c42392c34b1d551c4622c83b507621c4413a806503ea1f0430b8d288e230344018806b0c0e11641da806500ae1c445b487270ec634a46598399049a201a388c0d1006201ac3038e2b0c5e037c03287fb076a34a46598cf5049a1bac0d3839d03c5197e0ac8153176d19760d180f90eed18b635f868c827f02ac00e800d071238ec09f84d3042a18b432681c68cb3062421b81108c77182470e813f81560074006809f070e054409f4615843a024a249c37b0886365207dc187177d000e00180fa854f02ac0068e3a8417154c5ce40fb80ce32d2001c06700c6000c07d820b02fa319a105cb490346033c01883b100ce01940318d2b18ce356c06f8e3903ea093430386e90c5e12a43758b7f1b3a1c9c249413f881603f207dc0fb0006082c5a481a300ce01940318d711a56319c06f813f06720d241538e50827f02ec05582890a6e019c58b87cc81f7000c5a481a3019e03e41d8806700ca018c0308725026604d432c8d2b18ce325407d813f05ae185419c83491c9e361230ac06300ce319c0328d2b006202ec05c80570c2a181c249862f04b2308c37d461580c6019c63380651a56033c05d80b9015619ac67b828904663cf410a8beb1a8e024c73486151b0903ee06f803101f618ea32ccb4903460ec400c80b9029e0b5c392806700ca34ac32c825904a636147a08d468cb3018c0338c6700ca34ac0678031001a006c249866b19ee073410a8233044e2fac32f8d46892705f406f80cf0062015c30386090c1a18bc30d8e1d0c921bac07e81a1081612a4249882880072d240d180cf017202ac033806500c60064006815102b2054c6958c6717d632540be809d029e085416b80031c6608a467b8d470cd6069c129865c8007006405c814f05ae018c0338c6700ca34ac6ad87111c7207d400186071b0a19647a08f2b1a8d) (ReplayFast.packedGroup 6 0x1d6c23784fb1dca11cc5be83070c021db434546018c0225cc3008b7d060e320c3dfc95f108e24ac58789068c0307f41e8860086971cec288834b1292141c28881fd07a21db64eb8b8b128d0d2e39d8c890b162f14104820710aa0bec4b9895f108e25d422785911dca141c239896d0eda24ac14187bf120e144c776887512760d4437b86f503ba0ddc18386a90cde0d2c155476d92ea16445b58b490ed9323e5a483d699130f440fe873b0b162f143004b6b84ea2daa5e2c4851dc92dae227819d1789180629585871716141c4b7895d089e180239dc2fb0e76322427dc31b16d617c4239857909f5322639d81fd05f60f4439682830ff6161c644837d0a5e1c3435283dd011209240e08dca9913161c4b385230a763b5239dc1fd05f60f4439d846f191132361be800a99131d6c3fd8c3f0b0e31fc3fa896d190b0df43c0c52f001511be2c485a50f8a38d42f682e708de1e02641c323190316b42f84c7f92ce25945c5c52b1715294e21f8a5318f7121425b4c618a563b4239dc1fd10aa0bec1e887fb18c238d4242873a98ab0df41d1473b8b0e1cb462a895f12ce211c495897512aa067422084950a5e1cea62ac5870eca249c4ad895108823152630c3d103fa1fec61f85870e5a315c4b3895517220ff41be852f1805315e2c3852b0eca206c34889510ab61bdc76e4c558a561d94421895b12a225ac0ce8c53892a1cea627c96712ea312e29787628a4714ac2914c4986ce0fbc1eb481b8a56206a529c44f088a294c3b28a50988f170c2958690987f25a43fa897290ab12240a4885486cb0d9439046138c2617c261bc53b0ef530d616a8132985b170c26285291847372426b4c0f8a521d8a3bdc5c3098a14a43bd4c0d8fea1e72600c19d197d2fd62c68ee48c03160c2e1881b0bf6156c3004bf38e3e12b25f5c0c106692f9e36f86c10ea92f962c1858512d12f5e00087ee97ab0c3455447eb80021faa5e7c5830f5d2f2e2ca8712979309a40c78332978b398c2d94bbf889228ca5ddc5291d952ede2ce830d0bbd2ece1b98754973b1abc3664b998b56141253aca750e3520a62e088288f7f0c643df4b91888a25520b0c19d02c12e2e263881a942711242298a12971316947574b6996d23aba5bfcf010ded2df62f885790f752dce00a81d296d717c45b4c56d0bad2d261f98554967f006c05d82128e2b1c542d94b35873a13c2599c59512b12ca61bd8dda947b02ec01549f98d5e1bfc703485588fa15c4772468b947a21544fc8a4d146a37d42ca84490c021a2a587c19d089e2aa255dc9750bc22552554ce4b0b6d29d637c8e4293af160c2c3894a90531a4437b8e42903b016c717481b8b863be2404c2cd0581201e0008790900712544aa480180021f723fdc94512921fd62c2876482b706740ad47f19466111c50b47e3889a110449947cf836a099c10947c58b4a17c23b6c55504d6141c2a5476b93ae14f44ee47658b8614a42628ef88ec717042c88ed08eb339142dc47278e4e36642558cb28e9725a429489728e8306740ae47358b8a170c48c4731889e11044ab45238b86148a397c44d089e24f2396c5c10b8625d2393c40d186a12ac60a471388923b42047c24b011d04fe069813e8e23172c3e241a1819e068218bc255062d082e294820a83b702040ed47058a521d620e2c03303891bee0718f2c8de300dc760420184aa080231dc02f0e090cc62c183308a37122c28d4609891218ea159c4870c1106de0db82b289b714a426d46eb861a1b92371c05b0df51a5e06c86f089f70be46eb40ab89f602aa101c0410405198630e86551c75197e1eb840106c210a232ec3d700520db477782108cab004c00a864b841a030c1eb46458ba217b42f9857705d611f231dc14908fd18d62e985d10c530524313c47d0afe0bd2305c5d10c15187605780b1041a00a41eb461b87f209ac062461788021856082842882bb1724321815c8c2715e4177460b88aa12da304c149038d17e614982c2896b0c743c943a5838614c478f439784c207b21cac0250022074a159c2b303d50e3e0d681ea869715a420742a38afe0b1a145c0311d75090e027810884170df426d41fb8cbe2f1463f41df8b3e16542cd8a7483b7018406a8dc283af035412141c7880211f2002c591000906ae0da8de283470a2c0fa8bd6828720b441a81c31085045e246838e815715d42b7857b1c16029613081e88143399c0a1407b8a5e1352005c59309861db42da400380061fd422487f08007113c22288028003197403180610002000c03d80a116660ec400e800d076a045c052800b070d028603d80010006068c0d583b1076a045c067803100c602ac032801d001a029462783870712107426984e71d56312c62b81f3034e19ac30486130c9604fc0e380a1174906ae030800100c62ce203dc73500c60184000800303462ce42ea85cf0ba6018c0328031014a313c5b48c4b03e6310c067866b0c0e1824309807b18ae2e745e48ba5042a3b0203dce2b00c6019462781a7049a078c1cb813f174a2f2c61f807b01c23d2a09fc1590c29045e0318bb3156503f60fa824d0c6902960318b7d076a3192005c41d103500166d685dc8003068c00187350cba0004002882107620074006838901be0ec4032806100ae0074006800b00f200dc5c58b5f16960f8c1ac817d02b2032c1c3840b08b2)))) (q (q (ReplayFast.packedGroup 6 0x170c29384c70a3e1b8465bc5870dd91efe29a85c30f7e14f4653cb6b12c91efe2e18b6b12d513ee29a853707a222ec46184c506fa13ec1be850b0a1a230445984510e7513ee29b85351176131429384fb0a3e1efc36f4c9d83ba21d264ac1c310e932263bd8c7e986f14a429688ba966b131c29e8b3496fb1afc5be4c03892a1c2a5bec49509592876222845114392da62c38c028c532df449744fb9c3e230a0dec5a50bd9022e04581bd09f6192c3148c830eb60f4445a8949128a251c47e852d0b8616145298c371295294e2d085851c8d192e3008a528c53022c0de8c890b0e18a4423864b108518a624482fd0c522da432e4c89837a022c6444c8d8d961d52644c75b07a2322435044fb85f213ea350c8bf0a46259c4b6837d0122130c1ee87bf0d4132263ad83d118ae14ac2c3875b0f9631fe2e1896512d2131c37685a50dc217b429d851e986f169461b85ec98af14ac2e185870d221bdc3e589651897164c2da48359176323445e41bd837a25240de83d1106a141c288894d161f170c295894713ae2c3a41ac1bd07a220d44a689451296161461fc77b0a7a142c4a34bd58b862f162c18e46906b160c29585c3129a2514262877b0bf614f4360894708e71d242868930837b06f4314808b08e6161c1e8872d109620d4423852b178a141c5878844978b211c39683d110862dae1be852b0b0e1c342fd87650d4a1b041ee821b041518a624482fd0c5111ce045847316d509e61b6827896d7161c1e8872d117e14cc04886550e1a1a941ee83770a2624ea587c6ed0dc22152529c7b907ad1a2e222844f14a1192e294881a88e7161c0de808b0d1618041eb864b161e175423982f30a22141c18388c112ee383c4b7464b8a56170c2c383d10c961c3437686a50dc2141c2898a5310aa1d8c2288938961f162c3b487b88c0300a400a86008f73030c05887b894a70f4404883dd06ee144c49f464b918614ac3254855898e14f428f464b8b0e192c45b481b86fa1fee26285c318e91a2e345808b0a56170c3fd858707a225a445d80910e1a1a941ee83770a2e24da3fdc52b0f951a2e295868b0f970df426285c30b0e31d23dfc6c100f51a2e2c3896b12a2192e222876284bf198412f44c185fa052423e85710bad097e17e814902e906f61e8808b03fa192c0de87fb0116192c0de81ab03fa31241e8825f0d161efc26088468f7f12240a487690ae211f2399c2f905260c6417845238a5e14cc473425f8116097a260c5870a46206c3b2853b0982210c63f8489029214142bb847c8d17022c345864b037a07f41e8873284bf18743df83d70052083412f826b0aa91efe06187b985122d22399c5870e5a30fc32a87650a1631fa345c08b0c9606f40fe868a8cab161c32a468b8e5a161c1e88c57117e25d452985330ec5192e01280270c95195645f89670a660df40488e8e837b19540de80290c030dbc1b08008837b0f5c6e681bd035e0d2a0aec8bf0a6602440ae434b89d2144c1c3434180021ee2045c2fb010e21541a5808b1c6a11cc17982f505320a4c1a0860117120f5c00e80151cd61f2c1204601992a322419a4341815a03041eb8015013e1f2c123408b81160bec42a834b0682184c27d830717161a2c4a585830b86248441e89430a5611be0ce87168683022c4a48855011620f442a808b05f60d2c64483d10b8624844eb894d0a56172437686cb0682250c5e2858b128a13143bd87490a7a24c4286894686831a3c0ce834105261cac47e408b85f621541a586010c26320c27d83071716022c3df897281170bec1a588550c022e2c04584fb19061d6c237858b1dca0b5423982f50af23abc1eb83610a261ccc41d446f8a5611ba554c4c50edb0df403d446f9092210c6468844811718041a582fb09f6320c3ad8855192a022c237858b1dca07b423982f50af23abc1eb83610a260b5449488f910ce247c0ee83771a3511be295892d124a249c494844f06fa2dfc703408b85f6184c1838c830eb60f4423785130b86161c0458961033a1cbc587408b8b86161c045895d126a164c29584511da1022e2e1819d089e2aa448288fb0a56164c045446f85f6170c2c3876d08de14ac227819d0d222aa437b8e07120918063008b6b12be2f142c5858712ce25cc4ba8b9118952dae5b58b8b890a12ea5b5c6010b86161c4b089630b2214ac7688839888a253a300c855069612a43008839108e215417d8c89125625cc0ce844f05f6162c4ba8bd51dca241c2398ea090730bec1a58855191212a45b58b8b1071325605780c304fe0f5c1228015013d32261418b49048209141eb804b0052027c0578ed51c46152a5c5c849089e212c2c885b30dea36ac6448837061a2e2a644c2fb05260bbc1838b8b8bc220fa5b5c34b0c022dac496892f0a56164422785c30b0e3b425bec53d12512dae2c38b6b0b8625dc29585c90e0e0d046d582930a0e24244b7853d176d2dae227819d0b86161c587c52b01250d06321868f033a0bec6e982ef027a0c1c7668341011209d4122460186960f44300895f05f611be2e1858712b614a423746018c0225cc2278587189d18061a583d10c020bec3b6c5c30b0e25a43a5846f8e1a1bb41be86a50d960f7423784da8c03170c227852b0c011cee03d8db31dd918062c3875888df07040448246869707f442a82fb07a21cec2c58bc50696) (q (ReplayFast.packedGroup 6 0x145c3df8945091e05242008b0f0901052e31382fd0f962524675814a96271204082865e8f971efc29187cb06f2170c2c28b6a8f971efc28b86270a46170c2c285fb0d8224c45d9814a8c4f145c3df85230816161c1c287cb0c4e289c1bb8b128c4f1f2c2c385c3126e113429186268f97102c1c285870a461f2c1be893b1627113458986269bcf0df450945238a56148a6f1c36b075d30b62c28c2c9baf170c2c38dc90415370e1bb8d969b5b160c3b14d9f889a3bcc6ed4d9b80a638441c34d9987ba10426cac2f51e260bc26c6c2770fe5150e4a488fd1282170c2a14ce58162129a330c31b19c9189e34886bb0292122417e84ad092205d4313866108fd35de19a8dea94ef17042e18a768f7f12243df4d6f87e20f5a6b5c3771bb5353e2e186908d4711341bb840f07b61a8c3564d478a5614cc45f4a55802600a41c34a3f8aba2da2518c277067919060598640942b16b416a4a1387fa2da200bc083002e343a397ca150e5e284c6a34a1d99e20bba50aca15143a295250aca31147e112c50a4a55944a110c52a4d47946e111c50d400980520054265800899d7123c082845d1be605e475980d519d604ec168818c9a7b0fc41f981bc9a73165c68dc59511fd345e1f884a69a270bf40b947598b061d62687c2f105e602146784d099b1a12ac6574cf185320a6c0154ceb82f2035409a4ce585e60bc4042857919c933a618d834e99cf004c71d4ce5863637ac179826b0bdd336e1778de70b01313e18d85f097eb0d841eb48f38a5614cc479414b891e052a3f2c52b0a6623c23dfc2fd16791d06247810508b610aa389c7e50bbd190605f81971bd5150e2cb871289b7371c0e6414b88ba052a1eec0f902e5057e149832305e105762c9825682970414215400b8116121c770808b090e002c0a582f91c6a14d45fa414b81161634243800b19c210043df847d027a0acc0af87411256211c4af89670e5a06742c2815c8017022c243840108fa052c09e82b302be16341e8800b0ed2149c29b853509b6211c45f8be50e5a0f72005c08b090e100423e813d0566057c4b9892b108e257c2a189670a5e19043ad896d1896002c37b83730c7e10a407c815a8c83259c29785830e5a1c346278641087e336c0ad4ce18a6e3b923a0c5350e81303e298876282bf022c0af851117eb145c587c45d0fe9294e18685e08c2b123c30a485583560bba420c73b0af2141458781ab04da0bca39dc2f505e209a4106460b8b26165453042578b063b420afc5c3011616341e88401090e0acc23e813d04ae1da429385370a6a057c5f2884907ba23020afc08b0802121c23e814b04ae16343b484db0a6a0acc2c1815f1086212c39d860b1082303c224883e8e77210c2c18a530fe9057e12b808b0802121c23e814b0b1a1da426d85350a6e149c09e85c307a2057c42a8bf50116163424387690a6e14d41e885c3080211f409e852702be131439d859108b6108c1b98c7e8e771fd439d88b297eb0f4404585c30802121c23e813d0b1a1da4293858307b9294e21f8c0e90ab14dc4618583185a070c43c415f8b06339c0af48459b6616ca0afc6ed0b921a8c321815e8feb121c20084231e061dee1b0861380a20e2226dc31b0c25095e045848709b6095a3a0cee50c9714d432545438a6a192c29a8ce089b714d4325853517e9095e04582b319ca1004243847d04ae170c5f2874b11822124496813d1dc22584048874088e714a423943dd8e1a024432086a502bd095e672808b056630dc12b884301160acc1e883dd108a160c2e185fb0d821314286874910750f762e185830e0e1b6c42a8a531096320c41b425799ca022c200848708fa0b5c61b8583027a170c1e88ee10bf61c3437c86c10c821a9467483dd1d9a056c67380f90ef61fd421284290cbe095c21f837307c2381c3b184db0a86395c79443dd87ba22c2674c8b907bb02440afc3dd02be0dcc07c842899cf024445d4ce58a6e3386045848717e9337622d842499b703e47814cd5833a1caa668c4870802014c02784288c0314d43004ccd861a36ea664c2771b7532de2c482930b521602653c5371da932366ef8eec99130a4c17b4c7f8a523cec3aa473b887e0de439d4c578a621a4261fc37b0e0a12c625886cc96d737243aa4b0f83ce1412188c6f70d520c4252bc52f06fa2da2467c44d06f6103a41ac53d0b321772350c37d1e0119560e18db48c8b0df464686ad081d18d62228a5689f714bc34844738a5a233a045c08b0a4e172c2e8853509f611cc64187bf12921d6c2e18945128e23f4529894a88e7022c27d85350a4e0f443968949129a2514239894b0a6a25142c2894907a230fa239c4c50b0a16c458785fb0d8211ca27dc08b0a6a14dc1e884fb0eb6187432a86a1108d18762e886350cba0fcc3224613904214dc2e980870be6184c1f985490c3a03123dfc5a50f8a2e242f683d70efe0db423e82e90b01195604584fb07a2170c3ad85350a4e19545b5858718ae31fa32ac75b0b0e14d429b85270caa23042d285ed0a76322232ac5370a6a1d6c293883489f7022c29b83d1194e13ec42385350a6e1cb432a44fb8f7e13ec2e1808b0a6e329c1e88b6b0a6a210c04885350a4e0f4465b86a307ba0ddc28689368f7f1efc27dc4fb0115331e24a85dc994f174412f86348f7f170c045853507a2329c1e8808b0f7e) (ReplayFast.packedGroup 6 0x124edc855127d271624a894110aa24ca4c9ca6b0661232628388c8930b26144c949798dee1c04331868f044a14b44f98e531389220e18589788cf3276c24a89d285bf246c1858a310cf20b7a3b0c88316a21d846624b7b880229825b6ce3b16d702bc056833296b3253449f8ddb12b128ee534855491eb246c0ff897291df206c3b58628919301345898f25119123b622c84be91cb05a42eb48d191c2125447242318462001214bc295052d233603280bb1475232629a8b590aa908c64688231119214f4465415d82ba2334468876b11e214f447648d191a2234a466c0050bc62fcc472415d919a23d447788f30b8a05725accb13009a29a471d4abb823604d2534c0af0162152a528cda511bf176c6c54883957629a214bc2970055023e0c0808e90fb228443e88df1105282e13781e88bc717742f1859913ca0c2c50549c19382294450849bf891e100424081631e05264e4df831313252cee6908cef03e62dea589c3030a6a162c3e64a0f8c52206c49649c19422270450785830b8a31823b5ce43000a2f8437f830b0d7e12b43b546298c5224aa3b5c76b13b12c3e4f4853d13c92aee0fb81f116b129d63f18941088e24c2539c6af0dfe258c6d3893e94bf297c4ee4a6d825a05ba535c30b122525f6185830d12f929a6686876116d926d614e8362931326d41898988930b0c341858984939b27344e3844313a519ce339871a94cf03a4075858094c3122423d4a5f939221544e74a518b262832523c8a503ba29aa51dc06301720ccc16049a9813205d2475c40908f9182e2da8e430c15239e2c98a6091bf0c2c19848d991f20c4c486485586ee11346cb4841891a175a410c923061a23fa40dca7516751efe04c82448efb119c09a4765801a00740308067071a0f3a3a3c40707ad1cfe2cc8a5e8e773c442404715815e02b419a465d891a12fa28fc4c50a3d153e2a785d685c3098c19a41238296048c2bf8715091a0524240882107a6123417e81491dea127424c865d05c1153e18d83510a9e17ba38ac14b091a15cc17e85d70afe1cec38a814a8e770a4c2bf814b091a0bf40a48ef5090212740438d77015e1d1a38ac49b1de91c265ab81f51995197676b84be8247052c1ee812305fa12340a4873b05ea344c0ba80131e86097e1aa812f097d048e17e814905ea19746ca82fd029612340a4873b02e60bd40d5802904be126425f83d7024604bc2408577058d19760a5848d0182127432e86088d6b1234345c463097d117e22f84be8c8b166c35a85dc8bbf1f842ef464186f21cfa30ec3250a9217ba2a1c49f0be50f760a5848d0936182430e84c0855f123c212414b82961efc4ad87bf0296259c322814b0f7e150c3b287bf02960abc17e814909120bc418386410a5a236447588df07ba3c62320c2fd02920bc418382af0c820fec24487bf0296191434585830b861c3452386af1b311a2e3458bbe8a870a4c45d854312a119562c18bca8a8711246d942af8a8619142c185c302961efc4818c37055e11244a846458f7e052c5f342e185020d520a5c14b11ce15fc0a486411dea128c2448b128297052c4af814b1172191417085910caa21ba170c76502960b844b146458296191235ac6b50875195626285290ca90d162c8871482971d940a54299868a1bd20a5c2990bb2052c17e814909120bc41838709116a0f74587470985fa052417a81fd05e20c1c24485310bb217042c286910dda1c2438c86e109222aec3be8bba85331d9414c42b3864616b442a414b82920acc0a5476582920ace17e82f10b1a100415986410bd22daa188c52910350a66170897502960b844a6844f05fa052417a81fd0912160c2e185290bf61d9435583d109020fec6cc414b85c2052c3df8a77062229cc4748a4514de14b42c38a3b0afe15f414c82930d221c644d4859d14de0bf40a484891dea120424888350bba29b429d8c49108128ee188814b0f7e0b8453b8a7314d229142c38a6f11d214b4348871905fa052417883070bc2296a188c31111cf0b842bf86408623052417e82f505e20c1c0a588e30b0a0b8453b83110bf61aac244897704be05cc24880f906fa1c2c2ae841291c714c429488f08623052c4a542e197fe0c4447387bf1476238c533852d0b86160c1708a5091cf2ffc18887bf128a379c47385c30b06237c29182e09bcf2ffc3df8311128a113c17e814902be259c6d9c5830b8614b4157890297ff0c443df8be7829625a246dcbe71765150e17e854286230c444a186450b0a257c4a785c30a520b82322c14b12c1150e0a4815e86231efc29185430c8a0bf40a4815f089e236c48389550b6e0ff418848db8b860bf40a4815f0b0a0abc6f388fe8c8b150c0a589570e6225cc1fe86448a87052c4a588db05fa05240af854291b714c429488da8a8716142a1481b8b6636cc5ff465785020d42105cb9d041507e6367865703f1052e40d814b0f7e256a6f9c48f1be5206e0a5881b12bd215614988550bf1206e244881b1be71004601481b8a5216140a5881b128537ae2a983548d3f1a7c3664d17888231521b2c3650bc133ae2cd859d11fd300e082845d0849234629e88d0976713142904b6b9e9e1cea12fc4890292097c23f46418912052417e8ef50902190468b4a47948e28cc2cd8c02961f230c78c88b68f9709ac6f7462783ba13ca0a5c14b0c4e))) (q (q (ReplayFast.packedGroup 6 0x1e043cd42c780ca018c2be8575058d25e678d84f4924b0a3418482aa921f14a436386dd1e3e23d63aa81c103fa0902479c6f70d520e8a477cb8709d1205600187ff08822052475c503141504fe01b813e8a3f14a428f48e7891e300a3aac52917651bc6294875483b7065c0ed40cb81961bc2016c489005905162e0814491cb121c787430f8b520b4418745fd80b617f2468c0451bf923262c28c568e3f12b438f8df090fb121443e48c7873a35ca1c3c051070d23162a38ee286430c8418f80c490fb126c25d484185f233a2414c19d095d1ee6041808709011dfe6bf84371ae5005e17e8083010a02cc05a8ea7002d1dae06a8e3a8e430c2c4874693816a28f2343c57d0aea0b12314c16f031a04ca2f1c3010d25125e6778a1080132c4c00443fb899a18a20efc1df11cd0c5e1428a3a85eb091c124827f042505b624a870e8013141c2c5853502da1224004843f092e0bd4420864b07f50bd617a897713ae05b417a858b0a6a125c2f18009087e12244e68317097212443f2892d0c7b0c2c38543fb88023c0c0b2848085eb0bd42c1858b0a6a125c2f188f3028a3914305422183fe088217ac58b0a6a125c2f18009091205b417a83fb0c7919e62c188288c7b10fc33c830b0c7a12e217ac58305ea1a1a24bc497001210fc0828f02892f1cbc004c5070b1614d400485e3092e23cc0a28c60892f002419b84968cf3160c33c88ca8d0f160c46986798a5620a224bc00902da14d42c585e3092e23044eb892d12360c2c4b78e0f12e5178e17e8840866f041419b4009801225dc0a588f30eb205162e285c313d5002628385e3028a00222f1c14b02da19e449685e312c119e6004816d0cf22dec248814b11dd19e60b685350f722fd22f1c91b06162ffc3438dab0bc2255a1fdc58305eb14cc414415d8106021417a4009801225dc33c800914ee05b43f28507091205741fd894b16d20ddc49e415d82ba29dc3f289d70e0e38f43488719029629842408491027a178c5078b0f11ea3bf2314c5350c5105760a5815c8cf305b432545db8d2a15520aec8d102b909960cb82f0828f051c69d8bdf0436338a0a3c147042e08745ed414797a2086466c400994e6052c28380090a6a09943b585550a761b9c1858147118909960b685070efd062e05480b50511051e77686ff0b2217042c18ed10a5a27645be89d0814b0c244854009801205b40a5850704ca09d42dc86f70e021aa4347833d014a119c4ed837316b102963b585db08ce3692016c14711d500260b686951032052c390850704ca27040048151141e12442338a610af6101c0168d9b0cf100b629a84e906963af4009802d014a062a40cc60107ad1a5606186948eff052c4e084978b06125a39fc1ff05b51cee05f8e248e432dac79a426594d2099234ac0b10511198e0128ec88c7b12445f04629802600a41a544979a8e1d8a0c5c4971b1618a40c5817f197d18a631485db1b4518a66818b95198234dc3148bf8892f362c24b8b931a0232fc69a81f31d71125e24b85db1a062e546608d3703e6397a314c0cb0d29185e06f81108bbb0a0c1244009801205b6244816c8a9709a4109433191ea23020b6c535060205b216fc48f167905b62c585d6801300244648145891e185a004c0090a6a162c17e88410e5e002446481450a6a162c17e884105be13a426584cd08ce026c1018331027605b477243318406020416a833101fe29aa198cabb026a018c01542df8012051429a858b05fa2104233822d05fa080c19882df02750cc611681631ba60a4c16a8d7a85bf0b5409a8293056e0bba0a2c5350b160bf4420814a801300242468145087e12fa0a2c009119214d42c5814509d2132c420816905bd0c5e0ef873e85bf15ec246873b08f908c61618129059505160048b130a0e14d42c5804b039a00940e0848d04060224420816b097612fc248849d028a04cc08e8231035a06c40258b6d05850516248804b039a06b40d881c101120b5409481451b8e08c62c7823105be16cc4bb42df8dea1ac44ac894d12e2206449f4231846218a449642318462252c16f89f30bb90b7e38d87210d661a3c16f830b17fd0b7e4e989e51032271a118ce4304622f8400286f70dea0c2c29d86630d62155413a8979044a14b44e889e31032272a0a2c57716da0b2a047c26d03d10026397800916262324283808f02890a2e138854a81c30384751863d062d023e02581cd035a3994244820302a238ec05680b101ae2dac53483d70752119c4ed84a708fe058c16f8a0f011e36446b18d37198230e45ca81f505150b7e5f3808f06623642047c5db07da32c46a98d871a86349c0478d88828b23242838b13001214d42c584e9118e15ec244887d14c211f41eb877f028a030c19982df08ce294243ec4891ade21f216fc15d027a283c3b588f505be21da463c8f312ee160c2dc86f708ce304452f487d91ca120233cc9c512490cc62338be7061619e472183310e020c2c34788c5132612544e18bcb092a395443e48c5918e12544624a7394e6253449f837716b133be4f683091361331606b8a3a98c31d644bb4c3786160cfa5ffc8c1146221da004cb13119214d40044be7997e363c19d8d6097972eec19d8bbf9b062e041da8d8497772dc46ac83b51ab52d466b7848094d7201c01549f39be20c2c58749db929a276c4b146298c52) (ReplayFast.packedGroup 6 0xa4013829c829b0bec0a6820914390536015814d1a1d035e12380d7013d177e18585df186d274e1be894a82bb15cc2e785cb010a02040ae824500ed27462c4858d12821cc44a748b990de256c0e188b8939b273421f85cd0b121cc425f894e939b16344a046d98c061b6234bc58b008a074c0d781cf0b9e172c1018dbf04890f162e785cb078a1a5c1018244939716344a149c580a6270e73e81d2937b0ee458841e3849a078a4dacacd09562c7230bc1870c2d202e2618c748ff714a43fd40038006202a4c9c58b0b1a36a24c8c5cd097d189e2d0862685db0bb423b8cda924b026412448f584da1e32479cf011dd523b61048dd290572d541db8cf6904b004c71b4265832209921cfc1dd073d208e01480210036004c17e8a1c90230c741a947ff8b1a121c2eb47d38ba21754122476b80821daa382c70508a221123e4c7ff0f921f4a407c21d019a3752404c48f085120162e785cd02e51ffe0ac87d28ffb05640a98ba88fdf28344de831313211f8613582128fbf16840ee89248e571f8439547d78fae2e7a3eac7d5172d1f6e00a80748fb32e8c6048155182d1f5e609815518091f565fe815518151f4e5de8153175d1f260ab8c768f8f070c4b447b59206070c4574791808a136a3b1c0330ec51e2e019806c857b07b40f482bd1c151e2607181108f03371c7624773860205d23b7c17f18791d8e0fb806a8ea3065407847298022009c1c4471d8052009c4da46e9891623b2133cd1d054a35920dac1b504ce079a1b3c3ef06ce0eba055c0ab1eae13a2370c3611add05c629b81708d33121424d847c8ca309bc0f6406f81a2204403745b78af611f4240836f1add16be36b871c8ad70b341a944d7898a1b2c37088f509ad12be17f8650886b11144798eec840f081c0a544319c1607aa18cc085010208fc3a841c7890e071a16ec6a90d310a662448e3483a314dc6e840078f32001c0e882990f6a10fc3ab84951bbd0a6600381d100021f7c407843f0b061d8c297851310090746003879900021ebc0e884650fdd001e3bb87b501f202f405c84a70f3201940318019001a006c14c810902a21e5c24a87fd03a2205469a8c71000232fc06782dd0632096400381e11ac234040e68215046618ec5fb42dd892a0d1478c87fe855b018c030813885331e6405e80b9094e019c03280630802121c23e82dd03a21e5c2cd87af0892368469a8c71086a0a643c484390e6e0ab4600878e85bb1e6424a879680af015c16e843f00c601842dd813880af1e6416e805708921e5a02bc2dd00ae15dc3cc8431095e2e6a218c05705ba10fc0318061027228544058799017a02e403380631056129c6228431197112be257880a8ad31f8461b44af887e10e440a42dd85ba12bc0e887ae899315e42bb81491dea0bf476744af80ae0b742578799017602e4264880b0b4a16a419a8993101e0c3400087ef08ca16ec6b444c989920b743cc882b0b5a015c2d588230aee0b543e38799092202ec05c806700ca018c2b58c5b1a3a0a942b4832d1dea2e6c655456b80ca018c21b876f189913263cc84950b4a16a42d387c900021fbc2328495104a019403189c30ee512be3cc87d903a216943ed84950fa50b7602b878f095e12443cc857709921e242db86f70dfe1c0433d86bf0d1e0b74184878b1dea0d6c39b42dd8ad63bd4244878b08fa0a3416e456b9bea1cda2b4c06700c6316421b8d64899316b44e28796895f1e6402b858f017a02e42d986f51b5612bc2d785ad094e13243ea87db106a1f5a264c5ad0b1e16cc37f86bf105215dc3da8737068a0c2c77a878a895f201c3cc858f0b661bfc35f84c910521e5c37b86a900ae15dc39b84af051e1e52257c5b1095d132602b878e895f018c0308f1d01f230d2178c14905fa0bc221cc48f1dbd0c6603280631a6a0a9463842ad8172018c0308019059a0ab418c814f020a04ca156c06500c62022147c48f020a337202bc7970f32015c4e689cb092211242c785b30dfa1bd436b866f051e274c2d687890b561e8c2c782ad0552159c18385f30a7613ca147c58f0b561e8c2d68789092210dc4e884490b661bd433786fd0dae0a3c183831b0f160e7e14682aa851f17cc29d84f680af27344e587990f2e11242c7806700ca274c02b8d2d100e1d5c22d86f50f2a1ac4086c3fd0871015e3cc89cb139a274c2d687890b561e8c3cb84490b06163c03280610b661bd433786b1021a10ec02b8a8116c617942f48b6516b613b4150856a821b15a421a82ac80af163c4e587990f2e11244e685ab0f4616b43c486e90f2216cc37a86b1073e1ca402b843b021a12bc3ca828f0b861ea2257c9cb139a16ac3d1845b11ca0dcc1c08780851f11242c186f70dea1bfc35486bf074612bc01a80cf00da181c2fa828f099215aa4e9c5ad0f1216ac3d189d183ba1d4a4e6c9cb0f321e5c22480bd0172129c3da8495139a01940338d2f00c631a41a28d75054a0b343c449cd8f321e5c3da8495017a02e425389cb089227340328d32939b163c4e687a30b5e1e2414c83fd086a1e540318c7108b6201a4e6c4ef00090a661a282a505321d5a4e5c7990f5e1e5c0e885a5138b12543da419f819e067c71f806c8ee731443b949c380ce019424a8437085e20943b981dd1a591fbe3ef84950fdd27062478de4905720ac24a880a93271ef424a87c88f03)) (q (ReplayFast.packedGroup 6 0x64423d474586d60e9a388c26d1d491b8e49b86d986fa24c233fc8870cfe0ddc444467f86fa221a335c21d0432330a32dce1b0be10f8e184831313ed03f603f83e280b3016407e46598bf6158426a464f873e1b6431342db8a4219fc16d464d85fe0faa31dc36b075518c64be898a8c5f211426e460d8c1a18bc5a381f3194518be0fb81f11685183664f8b4103ea326a2fec1970ced17de2b08db48a0b122c25f450385f20d3a25dc5d5069d0b162bb857f05890d36141834c892f0c0417c814e8873111462a43ef86060fae29b87fe87cf065c25343c586020d421e1c2d50b7a04d20f3c0af03cd0ebe2f5828a8593193430742bb9c1607a20d5c7bb03560bda12acf510425092e0688762848f064c08e42178496085c13d420180c2036406241e1884a10e478a41a9918a15520d0cd97076a2e320b1c7c907cd04563f789e7061226ba07fc9ab14120c244f040f781ee263c18989ba81ef0c34185898081db1fbc186830b130503964c2849680db263418989b880d330c41ec8ba0808301a40208a7b008201b40988a6b159d01b6563804185061624020829f05aa2c1a020c069151629cc096806d01ee29cc09880ff0b9e14dc02081b51c922ac456a8aa5048e2bac0d2805b01be1b8c01d820300fa18c41e183c90bee2c041ab8afc808301b407b8a73026203fc03280e50b9a15b42b985cf0ae20a1429b82c51d6a010412381791e820f3408a819701da0fc424041158b9a16242c684bb08cd03de02280f681ff29cc034812701fd022e1fb808a81ef162c73d408b91d6140c01483ae80db01a4036808b01ee03fe0948a8481ef01a45358a8c811701b40928b0680db01a4545806d160e04ac098821514d62a6455b8ec3155901b6114855100d22a2c0368041078901b62e6858b0ade15b42c485050a3239d454583cd140101a62c4828301ee022c1148b0705aa0a7c03482b5159a033c2a88ae703c2094c12d8af080d32b34583806902522ad45838069025e2aac0be80cf01ee03fc2b9856d0506162458382d500d204a4165829f0066162c06f86e31b9e183403683b10a3215442808b0d163e2c5c1f583ee81ff022c1148aec80d3022c1148aed011601a42c48283160e03dc11482d50bfa095409a858d01ca06240b1829f042a06a407f8ac9155e045455c40ff811616241418b0701ee08a416a85fd04aa2c3407b81a9011601a42c48283160e04d42c680e50312058c16a829f042a03fc55b8ac3022b0b2471640ff956a05fc04580690b120a0c58381350b1a03940c4816302a20b5414f85cd04020684323863301fe0452100c17f01ee06a41418589160e0b5414f82150952272c08a86310cb608045604255853e048415d8a9b15422a9c54f80cf04aa07822fec2830b122c1c16a829f011608a407b80690b9a03e409a82bb14c22b3c5778ae9019e094c0f043ef80fa17f2164c6310cb6080207fc4bf1395022e16480e50b1a08541f7862f021200540288a970b9a16342b8808b01fd18be0a8863b152d0fbe55582c9042a2a5c31d815915990b2607b858b0b1216341d885510a3213ac54b8b1f05922b9c2808359962e0ed44fd42c9819207cc335864f0f6d03fe07f8b1081170f5c6b780c1011608ce0a7847c831301240844113809a162c2c6811281ef03dc2c5858d04fe0a0c56e8b111c9a089c029871107190466028810882270d841c640f781ee08cc56e40f7959a2a5c072821501ee0ed458b8c4901ff0f6458c40f795ba163431d815102b2090c55540ed8b16173c14285371cd639b40408f6281cb162c1ca8add0b1616343a28a5f0506162458382d5053e03b407f80e701ca0044142811901ee044c55f8ab31c5a373c30689bd0f15046606780c9013e2a42089c2830b122c1c16a829f01da04bc0728a5f01ba173407b83b90f16181c31784bf1396044c55a40f7960e03b40978b1a81db03b42b98571023203dc2c4819114e617342c684bb08ce09fc01280ed0ae615c408c80f7031e15b4141858914be01a409982d5059614340f440ed94e6297c2c58395004a09fc0c4811b025203b40f38ac7100a2af456a8aa515ca054c0f9882c8313162c1ca8add14be00cc06e8a7304fe006400f8e6b1502009c0088025156a2aec303862f03120f0458b8659163a0fc42868b1903d201fc1ac8f4b15cd06261f080590b1616242c6838b1622154428c8b1f09d60b2458b83ef07ea140458c8b1d15ce062412d8f469577297c01380110b1616242c6878b0cd60ec4573838b0a32140458883b5162d2a060678acc94e72c6c21f8a6b8b9a298625f89d094bf00441428a8b00ea0f342e68e7514032c6c4e8c9d1139716242c689cb088211244a549cb8b1228044e54a5187ee0eba51ec58905aa2a12500c44512c127ee1c28b108e2300a400a8710932701344c9497f86160c344bf49d581e6053a441c30d1105273e4ce89cf061227ea4d0c9d513420c245004a1d81b2285602380748fb3004c014838a83f707ec3ec4a0f88aa12fa506c081010a3a7a395c72b0dd517f612a85fc8e470c2c6d743df81220f7a1f1c3e30e45276e04280830526374a3ebc157177102d65a287d68167276c0598b21042e2c9a059c21904362d3a03bc0b5016601dc19649f3890a12024f5c08501060c8c64449e586261c2a4f1c08501060bec17949db964a2d3410e8b6693b3) (ReplayFast.packedGroup 6 0x139c70b478b9bb20462064c0c91d211e26186830b11ed0296052891c8bbf27546f4814e81ff06742ef40f781ee03fa38fc13d1ded09562bc85730afe0952077c0ef048d1bd63b184808d870e9c1fa875b07550406080810700551a8629786a08adf166c66342218a5a0882260c56f098105c614181708d7311844c840178046005a0efc5b103bd177629b85dc8d47121c773469f80c22342334c53705e919862978dd6869714d41a540e1830a038200bc00f002d077e2c881de8bbb0bfc2ee465f8a52236a32bc2f90cc119060e781d3035e1f4a31dc1830f1118260668668854715dc15141a18c1206841db83b3170518266ce8d9307722e12260c5750afa18ea22bc26d03d910f6261844508ad0d161be844f11e5043e087895f07fe25cc1a28955089216542d986ff0d7e12ca1a2c609068a25242608967087a0ffc4b9853f86fa14fa304c4c10a5e259a1a2c4c112ce10f41ff897312aa16541a2893b0b661bdc36385830e9214bc2b08690868b0d14495810f12be06743d388468983043c4af8345125613044a4819d108e123c08286411276255421e850712da182437e869d080220241b989f08c83116c77d44c18c8214d41a2892b021e257c0ce884707fe25cc2c1840b1316124424484c1167a1cd41818d470d21190621e86f70c12141c4b6460987fe381c4b9453f96fe16e227bc69f13e10ffe1ff8980893b125438f43ff89ee25242c4849d108e18241ff84f7129214fc1bb864116d1182624485271b72351a24ec10f12be0ffc1a2892b033a12cc35d86a9093914fe1bb810f12be0d1449585c70ac61cd4351840f07a21aa435d84ad096612440ce8609108d13de4aa83451256043c4af8df3108e06741ff8517127612cc35c86c30d1e13dc4838657067e0c1c32f872d0a7d197e1ff86771bde25b429d839d0f6d195e087895f092212544ba8c8317121f1424381c71dce0cac32b44f787fe0d14495810f12be37cc423819d09661ae46d58a5312ea13dc2488b890f8a121c0e38ee7031e002c32bcf150cbd13de1ff83451256043c4af8df3108e067428b893b09661af435983ff0a1625b429f85631c05115624a845488bf168c1ce84c303ba13d21ffc955021e257c2238980873f16841cf434587fe25d41a289670a2225cc087895f0a2624ec229880319190ffe1a28967021e257c283896d08be144425a8973120e21d42c981dd0b6a1bf437a86d70cde1ac41ff893b08a613dc2f9895509220e743c544f7860e0c6c1cf891887ff0d141ff445f868a259c289834512ce141c4b689550b3e261429d893b073a117c4b98e070dfa1bd436b87b709ee12443a68c9d120d117e22f8345868a10f64c28954868b1614087895f13c225cc4aa843d12ea12541a28c0f117d10f64f089730cae1d6c4b68e070dee1b1c261874d120e25542ca85850f5210f445f47a9935e12bc377831b1231195e4aa89e112e61ea43d686570a5e26e232bc735094a128c17c831b0cad2786285896d13c20b4c28b884112761cb424f49e18a1625b439a8517093e24ea4d7c3fd135d272e24a89e4937b151425a4345868a26ee18384ae9373043c32a895e868b0d144ba49af8c9a25224d5c2d31025263e2518eae88af115c1d1498b929225542ca810f12be113c6f04985821e257c224844712e6260628b893a8f57130c3a447a788020a3a395c3011bf511560ce872a83cb07940df425d8986189a087c10f097a10fc087825d0eb625b422a893b08c611644b98955129227e46b5425d8f4e09744b947a78e5a115429f893a8c830ff44aa453f8a22142c4b3896d093f1614261852f1b921d2224ecd6b12a9115e5ce84d488ab118408784b70916252428b89730a1a144c4b68c8512cd10f61d28874886b163478b425d84ba2524245810f1dc1097612e837706fa24ec1ffc51312cd09764ba843512a9066e39a8758821f115c4b9810f03362e444a4419b821e10fc282410f8932127443a849f08ae25cc22a864113021c0434786f50d621bdc363855504ea12443d487ad050239ac49588bf067a395412e817f09361cb44ba8d8d021e141c4648966821f25cc4ba859110ea12443d387ab12da0e9429f89670a26002449d88470336187c31989551c060e741ff810f0879127e22b897308aa19044c087010d1e155424887a90f5a00144ba84a1093e0a04735892b117e21d451883070cee1e4c4b6890705aa0e5c0ee8d228c83115c4b984910a76121425f843f093600144ba462f9a8e095a22bc5171276115c22fc51112cd115e4aa850b12da0e74261859f0e921b1436884f510ea0774187890688ab174429a853712ce22fc24d895508aa25cc22f893b097e115c4a48b290d5a1b2c320887488ab25544ba8537117e14d44b38527130618bc49d845512920df421a462f887e25d44aa859b06f2325431749838ba212fa4c0c75712a90d3617f834c836706cc2708ec4901f07c440748d38a5214c44694225812236c411248eb8b0a161c50b4889849208fc17d87e0910f198c121484593b20daa413c4c30ed91fbe6fb82aa8ee7165c5e246ef8b8a0a3437743c988921d5a199c30b0bc109c61e4838484bf065c2f583f9094e1224138830102f2154412f427184e2065c2f584890ee60524199477382ea1dcc41347c989fe19423dbc59f0d621b445bb478b8b3e3d5427a4763829e))))) (q (q (q (ReplayFast.packedGroup 6 0xffc21a85fb126e02e449a883b123e161400e819d0b921a3c1a1886904ee22ca21ac54f00c2117428243ff8a9e0184083853707de0bec21a82ad126e247c2c282fb0a6e007441d893508de1bb41838def0a76154426b83fe820f01842a7808d020d0e2625287c5031e071a083c0610a9e16942c6845d11ca3c0c38e810707110bb618d82f90b5a1d3425a82ed0ef11a062c689c08c3716b43a682cd131e129414088108a9f153c49e45fb87de052a2aec3f50e89153e2a782ad8a5e0ab22a7c01d03f224ca2a1c1ff0ea9134636286db0ea90b9617284248963271c4fa830913290f665f18d7907b235b2250c4a10be1123e1b9848e887b1c741c44287831e05ca12bc4a106a20a1c14083490a850186030893083f316545e241cd83860e9413b81f880c3095c030893711d6007429785fb0d821aac21e850b039910f63718bc088730ff452b40018002186a214c001120d101600088f68203000408041a9800206a20a6c00102990f260008ee88643000419043498002231214bc001052d0d160008cf086830004798433d80023ce219cc0011cd50c560008e9c8503000414040c580020312015c00100550b960008404855b14ac513425784ae126c23184bc854f1b4c31342698dba1b4a12bc93d126e23ac00e852f0bf61aac21c89328443126c641415389361a643a3847e80c323ac03089370e5e0df4297801d0bf62da4355855d04ae054a0e6ca231a2e287a030c9370a5e126c3ad8060833f03d423f4153944a345c510407b86fa0d042ad855d096201ea09cc6a11dd502f618e872a8177084c3f082690bdd02e6298852911a9019e5d382210d9d019617f835480c7164c5e24061927a24c449c86e3126e10f4499404981460b64024842880af286c1be8a28803b170c087401b893617b2001c76d173a3152000c00100060b4c00183c900ae02ec2df400d876a34a2001c0030ea5001e6b98d2109de3602001c807068a001c2438003001a000416687af179e1ef42d980198dee311c087400d800e0ab422d84890019001e031806100ca04e40328345003a006c22d850d0a261ddc268800100ae0b3422d80070b1a019c0308019003602e414e858108360f3a05cc2f90a9d01961a28799054e02f418a82e5025e015c00381cd00ca000c25686bd0df216e43d7406580020ec419c80b900ca018400c8491189e17c40a783490de218340188181033e1f040a981f3190d02f60e68315017a0cf2216c1f114fd0cf6000806500c229ec392860c862b0a9c006c06300c20064006881e85cb0a9c1724003902a000a05ec2a7068a02f405c833d094e0064006810900ca018c0308133039a2d7c2ec80010672018c0308b3116722d540be80df03e22dc41a48b8104b20a9475b868106290cf61a2800100ca018c030833d0266015c00385f1039a0d24208cb5f16aa07c45b8433d854e10b2172c06300c200640068410854f0d1400381cd0e120b94097833d00020c041538178839b003400d870103991c26000830100ca0184006801b0e12175c5f78ad5150a07cc572470980020c046f546f180ca01843788709165a07c4597470983e607dc60f470180020bfc006801b17de1fda378c06500c2306459581f518351ab660f8b2f03e6306a20ac3b519690f2623182ac867b000400d81711d1212ba163c4871dfd000619e841500020b1c16887af0de21e6c403845b08c21e642c983410f290cf63a98797082a1d5c3cc801b001a000416386f103a60b4403280610f5e1e6c1e484490dee1c04363868f074a1dd419e875f0e110cf629b878f058e001c3b3879900ae006c00686f103a60cf41a18307033a17bc39b8b3f0aa21ab23afc06500c207dc0f88b608eaf0d144034415882a1e8a1a2c95506891bc628988068d5b0c0c1204465821e14ac5e244158a1a201a163c2c7100d10460848134868b118417243418a5e0d12172c5130ec90b1e73f8000854714bc405400180021e54403806300c204e622d8138800300043d782a30f32201c23082ac85471e5c1fe844f0eae1bdc35482e508210006032806300020a8c1638cb7082a233205dc465100d00063c780bb0172145c20a83350682142c000830d17ad000600080650fd234643af43418a2e0d022d3c5a70b7d10566e0843f0a2e018c030851108ba04cc07c86ad082a2002356cf370ff21f7220ac4150d5a1b2c00087eb0de21f9a4b3c52b0eb1257e0fb8b6092ab122c50747bd8b2a165c3de425584d20952247c48f0855147e785851e82af25540ab8155182925565d08153178525263718377128903365f180cd1a9924ee05480748443199c110418782fa061c657492b85f60bba48ccc6d0956310a483c58111ef1024203802a8e7b1cf4635489b888a113c44d469d808a074a075c0eb04851366121811909d10ef61bd84c30d5a1b2c34e86d709b20ef40f984f4811b0b442d4808c8edf17042e289ec830b06140c1817d030e31e20c2c76f02f60614620476f8ede30ea30dc0850c35079e0f3807491e71f1c44048e990f2070c46148e387f2155246dc48902f10eee47188e90a5a29ba16ec4431bb60b741dd48d1860621223f7c7ef067d22fe33787de8ff716143fd4875826a01d406c8d5e908f220c4e448098be21afc248882890070b5409b47b7810208fa3d6c1e91eb2098411f47a9804e005408447a780a6) (q (ReplayFast.packedGroup 6 0x212c497855b06e60de41a1897d0ab216d4243840111ca0b1c37b86ff0a3610fc07c863f0d7e1c7c4b1472d821e1cd4396852f0ff61d641b9843f11c91cb629787fb178a0df43aa46598a5e19e44ba855b8b0619642ad855918e91cae2e2881480f7258c03d894c8b2f0de450c45058986234a12ac4890e8506ee0dd8254899f121c3f441c7890e071a0f2c4cf03c913ce2cd89ca822b0a0c08a449d863a1d5a176c2ed0e650af62cd849c84af0af4165406380c61cb412b8465863a12ba12bc72d00c616c44b9825708ca14bc15f8d390b6a1bdc5e285830b8a244c326807b1249119615f8915120617142cb846484af0f5417f8ca70a8a095c75f8518857f0c6c25740638e5a25cc27987af137a148c28282bf0f2a018c43942bf8a4626f439a82bf00c622f215fc1c3057d13ce39689730e5626f429184f3120d141617c85048e5725cc396872b12e622ec48189150a661dca395c31b0cee148c3958906891f10fc247497586fa2532396c97512e625ac297872d12fb2ccc5e2497b84ca129a15fc2bf0b0637245d3810e9193390c37b85c1119125e6095842a84f3276413c475388a20ddc3a949738a0e25ca14bc38306fe105c2d6858b052e137c2c049758e8e19e222cc4590eed040608082c68ea7160c3a986f70b66156451f47538d521d4a4b9c747003a1d945e2496d81863832475c1a311d62d4a2b5c4b5063a15442b547778eee3c0c47283610c11136653384d88dc327cc370847c92bf295431b41e5852a0792471c8e3094d24c60ee8a4a924b30444884907803a2f12076c4911c0502e631880b9073a03b247bc2031d7a08fa3bac01d0eb11d4e3ba869084271d4c10948ef8a26002218cc0810a3e051c18c48d58aa223522aec5450eb62e64286855c8d330cac34c48eb83462d740f88b6e91ab036c1a444d189a22e9a3ebc5370fad1f7e34886710fbd234e2d081dd12f20e92466cf5101751fbe14687ee919707c4155488183862052153c4c5121e0a9a151c37d05451ff63fe883290c71a8445288a10882225a3fec8ab10c6220444587fd03fe02445ec40c18e020f5c6b780c11e2a11f240fca3714920e7450d4057903e015a315c5850c5523162e285c313d107566db81d50bdd22a6368870689e716542c98a588613130c279406d861225fc03647f58fea1dda44dc8350a7a243c38c480b8b0a202a20acb4b082a32ca0f7c0c303dd223e22188569107362c6c183b31b0921fe1b58dcd1bc51d0e3a1840508f9211e0618bea90732934524853d149d0dc62bb857506e10c264ee8a0506122692318c9a10c620c4c4be89b68c0b1704302482986f2266206bc0d70481207e1bc83771489205e4e7898906160c344bd48158b0a308a408c53509d1203e2738518900f31746b382a51a3d20061da8cf68f1b09843c6406980d230aa3fbcb2b03e22cb231bc535099a13a2164c7f71af5071616481c48a3f147c40b8b5703ea338a28fcd1512be332a13ec0510715096e1c281a080d7093406881f504fa18dc035425384a6096c12c8d44801b00345af40318a3e2e9a006c00d1a5500be018802f17410f9668283e51a211ff6450839d11511fe66b88b7516f11fde5bc83b71ae11fae74c8f3f03791a9e0e180668acb1b4435344a18b0e1bb4365837b09aa15945b442dd86ee0b720a9c377073a0b7200dc4a10b5a1214110849b0036067c1f983d702a6009c0a747e98802071c1b084808f5f043c3d7852b0b06353c37b8d1b0b691ebe3d7810e8cb316d437b86f90d8e19623b9c5c50ee51f9e10182488fbb111409c4627898e14f4313467d8a6e19f23ebca0d0672249406242558af21f8412a85ee8fab17542e988ee8f831f04228844b12811f06499844512611ef61018ebd04911c7e414871f02b51e6e3cd89410892250a3d7c52b0f5d071e2008b51038d1ebe2cb8bd48f470e5c328855480df07d403745f790ce070c45842e787560da4211407b889e01ea15fc5590bed0956173825481df0afc077471d849a203a384c5c31db119662c286588c9f168432740fd80be03f202cc0d100b117de2e385f683c310040f0414d93c60532304c70907ae030478a871c86c70d8c028838c870f16041b1841b070d01e603c8608864b0c9c192833c8f37113c41c406f849a01ba3a6c30d10c91cae2cb8593134d18d63a6844f0c69045617f85370e5605c2076c0ed02291e6625286a28f2f1f543fe87d718e51e562e285c310fd095e2f5825688e7234c2398a068f1f116c47247798e560902190c32105151dde3848f028eeb158c20747678b8a170c46547658b2a164c4a940e181c235023afca511d3617b23abc5ad059a0b0a3aac5951281012e025804f02f10ca619485490f251d4e0578ec68d43226c350474d9482112451c47478a56043a3a2c53311651cde6b7800a8e57388412242bd84c20af2250c5ad06561282392c4850bad0ffe2e283fe858b0b1415d471d838e0fc4384c401090e1c0637a80e709011bc60568ce48dc7163420085808d8304d415b813a8d5739dc16146a1911a1124447469986520312347c5230d21153e3a683f90969089629982248a0b0c746fd44d78b8236ba21ac5c10b8629c21ffc5c313bd0f8e29785c88687018449f40b98172261c05c83e3136502e642383091106265a030c0610a9e382405c41078b0a31d205cc061020e) (ReplayFast.packedGroup 6 0x21e41fe85170a2224fc4b5845f0aca233a25dc58f01f237041de85a7059e1974425813b026e063425d88788b1f163c345c4850d1512ee0ee868b0976075c22b87968b1f163c28b8511126625441bd89510b8214bc405464586aa0364390458f90de11041fe80f90da21254322810b026d0ef62df80f90b1e169c16785170a2223fc482886511f6240c1ce842511fa0ff4221837b077a103a212c5110b7e15dc28b84270e5210942ea82cf0e3a0d3a3e0c31506a114b6427852d066f0cdc00d452d909e1f042968e74909f1e6c42781050035213e21f8f028fef0d2406285ef04c61552356c6ad0fee07dc0fa8c18838b0714125435d86ba2de2426c84f109a054c42848e98a6e073a2b1c4470ac5235669e83d68cb305fc32c48d386ee367a45ec3f100151c162ca87048b3f145c3aa40e981d2090a2c9c5930b3d0c6604283188abb16ac2ae47bd87961ef2370c4850dc122a61e588f68faf0c0c3eb43df8a660f7a440ca4713450d361a684571a3d20ee20e83848ea7043c41d893510de258429588810ea6250a440c01912ba22044378961091e006a437c0190a16257241dc0190a1a2572368c53d021d0b0618382c08033006446988a91202043c26388bd12b61d2436286d1107621ba45ec511003122a600c8511021e131c00c895b1152250c3b686cd0d5e22f4469c517126922f64a18b29129d22a6046801891170cac19c401992c2160c00c8c4a9103141c4ad43a5874a3c6c313483b88be253a40ccc270b7a30ca391c7310ded09a62a1810e82f721f428889730a0e25bc28986e902f6206449e417b8a22141c4b9896f0b3e20ec2c5848504d205ec67089d70b3e043c2958a7712ee1f244968723123505ee4eb859f14ee1f94087897702f6255a134c5110a0e25cc4b7858b0a6a12140e887690b3e043c3e4833104d120ee288897314ee141c4b78513145a286c0f184c70a56161c45484f0906b14444774823945a0e745314819873a255a404c5f101de16023f4c20307b11f26087853d12ed09a6263852b04d213c22cfc5990b3e29923e3c4cb09d11cfe419873f11d51ede4b788a1073a222a3d5c7b510c91e56474896a8f0b0db456a44c982860c9645c819d0bed0bc60a4848919c213242b9898f05e226a419244d18a7613423bbc19d0f0a16e418388090dfd1d160ee8d1e8e7f21641ce88528e43145c03a801100861c76123813685b7131c29e82da82f722a459a41558a1619420a0c17b02aa0502372c86d038622da2adc3730ab514b6246801a85b714b40ff828d05b5126e2c9849a8d0f2264498899c875f0fe41d7467b85d6152a0d8c1b1053919ce24583848cb3034c73845a18f3619620dec5a5037a3a942f7456f8cf61cfa2b4c7c3080912c62e08ccc84b7096c030449b8b4216644d8446b8e8a39121f9cd311abe07d45c6439f89ce0e121b7c5ad0f5d097e24a8bf30add076e0ed825e86db21dc3e388c08557167415586730dc90cce2b48332846708cc1a6436186260e7a16dc31305b50b06149892a84af161449b423b96422c9c0f88b22846712bc16a422b8e42247a08fc5750afa095c34340e18a2614d407084e91d7a1552070cdbf0aa9009e33b85d9010e14d42c583f30052009c1b0836f06da144c27482330a220fc440c847908d6129424d8b1319c22cf411d8339045612c41948f4d0e3a03840958131058e1cbc0fd88d10b721bdc354883b107e35ac41e40e1853e0b04093811f0eee058c3978d6918520384648471d91aa1e4a258c29d0b0217942aa42338a6a13a438e81c90a260fcc1b68027190217cc00587e10aa22c4c25881d70c421f4c05682328963144425782d50f5e002c2898c490f2a1fe425847958a6a13a4283838f0a2631245df8869127234940ee88fa87e70fcc1eb471d9c2620641f9cd6f07e617ca0f1ca2b145e14f451641a7834e1c740f881e28bef17dc49347118f921c42247c10507de134c291810f0b86156c2478758841f052c107472d8e5a21a23b9c1490f9a15cc6e943678baa0d9c4ca899f135a0e7417f82d51ae11d7e05780ad06591d5e27e8f3e8eab1444030436b86d61d7a388cdef0e2206f23a1cbed19f208746ae465188ae19446f747399d323cfc2f645db875a3cfc2ed422584ee08920abc15718fa055c5da8c068e67110c6e140ab8a723d640f480ab015e1de202ac05509d1133629c84cd039213a22d7c3771425148624a85ae86d3004c05143679d320d9c1d5836908f509a613485208b6b131c38445af8b3620d42d78b3489b710042c68cd109b5015602a83c8835b06b42da47318b0a13ea396c1c311651c7e24a859b1e421c2a28ec51d19ad0b162d48589058a0b02209c5c118a5082e10584128547161415144f786f213dc3d5463f87fa110c61f45638b8205b226ac56309a903b61fe80ec8ac7158c31f86cc8cb32584398894a8ab316b42ac459786fa165a32ac7fb021d18fe35788ce8bf3082441145b594163d5c2aa4559864617e21c5c0850f6d0d0e023838a81a303445bc422180522dca0fcc5311101006e3a3834312e6006c4a8895b003a195200dc7af04421d1c0fc801a84430d0c4b985c5044210d200dc7470cf20d0c4b9801b14b908861a1897304422452209c37d0825146e048873886870d0c29787af0e5a0c8c08785c3178a19dc3b2434380c625cc32c852f0cf2))) (q (q (ReplayFast.packedGroup 6 0x68c060817b0652009c289872f0a0e03740c585350401062e0108f6b03d212740c5831881bb144c06e800f1275037629a81a303b202c42d6861b01b9030628985ad0b1615fc2be81db01c21e440b48547015203020edc5130b5a141c39c81db09ce051c2be81d501e5076e29a81a30afa16b40ed820183b202c406041db804e003c0118f6b0695076619480c50352153c34a41a3865606662528c8082d3188450a8810828f16b42c582ed13d60c8c3c9854701b904060bd80270a26119a06ec507004e14d40bd85130a221ce4233872f01ba1fdc25285f10656064c3d782d518be25bc3bf864481bb009c289817b0a22141c06084e701b903ce07981a1127903ce013851302f61444397858b0f5e1d94079829319060c8c2c08477191103ce39a862e81bb1cbc06e8765003a18ba06ec72f08ce24f46e1894a818302b405780270a2605ec288872f08ce141c39c83fb12e607a410687e512de028c060876b0402051c47088f111ba235c2e185ae81831cbc233851f0aa20b6a051c869112e22843db82dc805f0dfc3e340278a26028c26d85350a0e009c2ed864b005e100c31b80b399160402006c5031776003420a81f109e500be013864b0a6a141c2ed851101820e0c1bf8973016600bc06e89bf05b1037628385350bb6203c4b9817b127a25bc460875312ae0e742238742816725bc4078021010a007c04080a90fda1dc43c3880d0d1636f41ce81a3016500be20e8b3d0146162c26f84170b02107c288850712e61f941bf8383004e192c29a85db052e0d14218830505aa141c0bd84810d4605a40c684910c5200bc0ed80e08183028c01385350aa2192c0c5873b0bde098c24384010ffe120417183050f060cb430a8297055d028e29a85ab004e144c2ed85ad0f5e16942bb817b0fca192c24384810d46063424885e90f4600be16a896f0742347c440802f0f6e0e740ee8994805f2c0c57f8c5b04ce190438740278802030426a84df0702141c288880f12e6385429a86810706028c1bf817b0b16121c3ff81c70ed203cc01386a3005e179407040278a6a323c1a38026805f322c30d848712de1bd43518799004a03742f284a3091e17a424b821104e6031439f80c70ffa25bc35688eb0c1a208c0ac823b005e06645e381f707c906664b7888104a62fa40ec819901f903ce1bf81c7090e1b8c4c780f317ea1d8a060c5350d0213542c584210ed20dfc210841b0181135629a86810b16121c20082c70ed21c0430086088807100c7434449917622d422488b688a7114c4a144a1889a135425044d98b16136211ec1190ef901f603e823c80b301f402c465380fa194a36fc07d1e951b7603e881c8cdb01f433645f580fa17d2312c07d0c49029e03e80a68c3f01f430f46d987f217ac1f3469d9ada139c676469381522852345c69303d11a0e17d815f167919761d0896e8c8b13ac22b83a08c83268c4cf84471329184e266854a8bfb211c1f345f986f21b622e3c45d027516e62fe875a86a704ec2de83528b63063c0c887c48b2b16f43fc456184060a9a292c5bd1a3d13561bd85610b8e1352263c2f50d39125e2d685ab03d6131c0128496898f16b42d5839706a1123e25184a5050109ce3b1802503d6084413943a1933e1d14450439b8296083c10880af19cd08962e082248123212404888c080ff0e6c1d0893280fb043c03e848f1da61b7c37c858e80fb01fc03e85950dee1b742d887a5021e131c29585248b63141c3ce45a78a0e33122cac48f0b1f14b42dc415f82be11b464143e38b0a0f8a2adc4630275123e3d8851100fe01f4606810e889316543ee407b919211242c7884b091e112403d85310b6216846d64449889214c43ba44498ea6163c224883f0ea6134c22980610a621e6c2ad87408b1f054400d45658a6e06a2290c35f0c250bd634182488427174406b85d104260bd2282c02b068a23b2281ccf510022d52279c8851066067445244e59a96359419d8caa897707cc67a445f83d23d3431b4425856a0b221dfc5f9029507e626181f8877b10ac02382e4874b12ac67e434d869a3a4a1b5c3bf1d250d3e2c485a506d50d362878e9a85f3139447442cf8dca254209dc2d302750a9e12480450c8104ee09d851105f2254443682cf11fe37044ac82a7116e0e9408742a785fe0a0c29b810f0a7a0a9a17cc5170a2204ec17c886910e21a2c27b886e85f30be42e085170a2204ec2d382cf0d1621bc24a834d039e12ec1a784c3084a111c1de81dd115e1ed42988814884b07e445943bd9a6a332c74c875d0e590d3e481893703ba0e742238d2d1d3234d21a6c49505fe0a0c29b810f0a42226c49b42f98a2e144409d85a71b820b3c49f890b12d60e740ee8505069a230a16dcd9d175636920f7c3ab075a00a40f7413b8b4e0b6c09d86e9128d0b6e2d382db0a22259216dc5a705b60b3c4828dc112e214bc2c2886f0e3e13cc17c891685b7169c4a9413b8b4e254c09d85a71b820b3c48289710d1621bc78c83070626140c48b413b8276169c16d8947069e145c288893912ca18fc087434f8b4e04ec4a942db81f2109209dc0f9084a117c1de85a71b820b3c09d8565113104ee16d834f05b603e4167864502750b6e1de845f059e169c25d8d1f03ba0be417f887b10c20b6c44a456583ba347c25dc457072e0d4a22fc58f077a37044ac84bb10de) (ReplayFast.packedGroup 6 0x130c0d1810f0a521c240cd84d703fa0b020d1c6d102a5066e11584d682a7054c49f415581fe144400e893710d207e445941538eaa03fa0a7c4c306260a342cc81dd06c20aac33886750dde1b5c21984f481ff24f407f8583003a11ac2c740ff81fe001c49b40ff927a163c37b84d30b060074156869080c3250c03083b10fe228cc07f8999112202d4522800302aa142c521873903ba0e740a6c5251a59018605a8a450a2e018207fc0b5148a142c168851700061ce4521859f14660e746b840b5803a03fc05a80e18f5e001c06040b58b1e1bdc05a8583029a02d443e8003029e1d4c22780e0829f018c43e8003128624842968776829b311c42e40e180c61d4c4218777124d02d63d780e1000e02d208dc45108a504061ff869081c3163c37f86bf10fa14b4070832b19021244256875281c302d4194800301c2263c3eb40ff8e46163a070c0b5060619f406b8537065238a407080410f99038629b83030f7e06a206bc30305e102d62c1887d0b1e1bdc0a580c10d1e01ee3b3807b07fd02ce291819a814711841e7400390fa0dbc05185a5129616944ab85ab12de02cc00189688167144c0a9893c815725bc001c4c30005028e2d285a0812715fc4ea89d916a102061018dbf0fa50066435844110d9002e3f988fc800f144400580190d06001c283838f03b1006600c852d021e1cd44b340199626002c0bd81150a0e144400380190b5a144c39c88c512de1d4c424893d021e24b44ab819d073a111c2958acb012500664b7838f0031002e005817b022a144441a8507010225bc05189768103160c04040a38b321d4c424892d12361f2407f4081828a182c37b80558e8e1a42005c00709ce13840e481cb0a2605ec29c858b05f601544ed82930852002c04082b9029a24ac1b88227011f1d5c2aa408182f6001c17d80550526002c29c8507106a139c040400b917a25ec0054081862e38841ec40558a22001c08a87af0a0e25bc27381c9106a0bec055801985aa047c68f400d8f26222c2aa40079626141c288897312de05ec00c851112e6144c49e851112e6255c00381db00aa1e4c2a8838b0b5a144c2838739065214444b9896f022a05ec1ce84471b3a35c423382970262117c00640558a2225cc4bb817b0a2225cc283896f003214444b985130102015449e408192e614444ab40558a22141c4b9896f088e125446984ad0d761af434d89f106e613344088101099602ca003c1150a2225cc289817b060e001c02a808110be216c42c8447057902060bd81150a22144c4b98307000e023c283896f0102067400c408f9406284438182bd13fd02060bd81150a22144c4b98307000e0154283896f067e00644ab868d0d7e111c259405593ea28944298a2f126606741b240078a2225cc289893d00aa137c0ed83230b5a144c2838539000e00bc1d5858b011e020420f841b070e233415888a905910206283851112e625bc4688957073a175402a85130a72001c01783ab03b6028c05a8083010102d61c1829705c9020604080b48147141c288897312de23444ab839d00aa137c0ed832b0646144c29c8007005e0eac0108025052a0a5c0a780a3115210940df40a3845e02d2047c3830a72162c59e821301ae10647a840558a72001c01784cd0165001e0ed85070a2225cc4b78513022a05ec29c83fb0e5e119c04780550b5a0c8c39c80a31022184c2bd84cb01c2080c0d18669047e001c2f685d511a20a140958d6f00ea07ec008876281c306844fa8a2510a6067465d40a383b6015419185ad07f6144c0bd851108ce1e2c05d88a90d81015628981db060e05ec4b985110a0e028c397846707f6023c02a878b09be14e410081a301c21b0202ac5110a0e25cc4b785930a26076c08a817b0a72204402a84c10406147c59d827503a2046c0f14201998a3b1a0edc511022a0b5429c85070a261e8c0ed851112e625bc08a8201143a36f43de82fb06ce15543ab875f1a3e077444287b709c908064b985130a22141c100821106060b7c05142118a2605ec4b985110a0e076c100811509e638543db8caa84030d7468f41db8a0e13340f5851103b3045416a89731a3e25bc08fc87703ba242202ac5390a2613340d1855504ea204428387ad106a006c288811503b20154183811f03a101562ba857d00a9047e2898811099615d42be883500361444283817b023e1cdc1eb896d00ab0154161411f8982006c0f1857b07b2046c0958131084e1cbc6e188388237068409784670faa1ffa02ac5750afa15ec2c586ab023e08c4090811b098206843f6805483b320d400d85110a0e164c4b741d192ee1c4c49641a38aa2222204fc7790fc2004c04f82f4828f080c2ee41158a262c4c29c858b05fe175c0a3828303461f4c2d381148347204c16684af194e14e4589864d02f614440e885070bba068c101857b081213a4123823c83a3329c1ea81cb0392101428381a3828e12bc702853905060ebc2418b490515051e0a381a30a2208ca0d1c31b0b162c4c326831f07aa144c0e88507050605ec29c85550a22179c1d78467034605c43e981cb03921384101840509b2202409a41a38a9638a44af418b87de009a0a3c4650181040652689d7188d03ce37b858e81bb0b5432e40a782fe093c32c8649014d030628881010b5a030427085130a0e139c06e814703aa1ce407940c18b5a)) (q (ReplayFast.packedGroup 6 0x514348407b81e621f411384d300f61cc2113c123003508361d8820d03ba165c1bb8060829b0ec42d2839d088e1ce40a6416f848a19ec0b742258886007210fc8d1043b14dc0aa4213918621e4485892f039a25c2108c377003908361bb882884030de400e41fb99f633d41d98cf683c720bc399883083bf06841e7801c83b734c469483b31a55076606283410f95074633984be8317062c4774001800209e20e5c001087907260008844838700042a641bf80020aea0d4c0010ab9068e00088cc833700041b1419580020e1a0b1c00110fd0576000872482ab00043e6413980021e3208bc001022d046e00085de822700043c0410b800223d2072c001086102ce000869e8157000453340a38002378a047c0011d59022e0008768810f00042eb4073886e35c2037c7f9003901ae1bc89550039014e22082bc80830dec00e403f80023382019c5850a5e0f8c6dd81071b96180c2b388ca800b1a1435b86250ca60174154400182c6001400083cd1636001435c89d0800b000402085cf0b9600cc3f3800480671a5c00040058002080c0008b07025604c400e80050b9a173c2c4858d02f200cc01f8053158a2a4c56f8159111e2732029c0050b1616241b6403f80822a74551821d174100ce2c488c0800b00fc002803301f2014c0358b07000201cc09283f90ada15cc18a82cb04de03140c88805003501ae0008073160e049409880410b9e1624401815d0f81014e00e8053160e0004020858b0b1204c457c851904061a5c27584ff15322b7c0d38ae880a7112c4e64033960e00042e6858d00660074098812b155a12fc08d403380662c1c0358aad000a12442c680b50a76173440d84bf0c6900ce1e68000800b2c1c0008131160e00cc002805300de2c6c2c6840d136a250a037c06b155a26d43a940538b1a014c4da8155128501ae095800080a700041e58b14806700142c68b07003a046c58d81310001001658380010b9a04c425c4001800217342b884810082023c01985cb0aaa00142f5808707f212942a480c50272022c2b685730b9e162406d835102260f3c1188a3d05aa2bf45798afb1a3e2b1c01a833b00d500ce02085cb0aaa023c00280330d721b62019c033000a01042e58139092215b42b985cf0b12238c1a8819505960b540724033811e022c00085710dc2028a000c005032201042e580530aaa000406d8a8b011e014c0558139016600cc020806f042a172c2aa826b0d7208341cd83688167014c00281911cca001402085cb0aaa036c00040ab8b1616344e2813901660dcc02981fd011e143400280410b1a172c2aa853b07f202ac05a8e788157162c2c488ab0cbe229a029ca8b0216058c29d80530082173c2e58241027202cc04783c7000a12442e685890b1a12fc05588770d422b7a085c08f011604e4286800502c60ebc1e7810b15ce04e42b685730b1207d443b82310f5d058e02085cb0aa904e60478005092201042e785cb0aaa1434737853b1eb2090456e80ab8b1616242c6836d016a206c3ca406f811e0ec4085806f15cd022e04780410782172c2aa858b0b121634055808b044202cc58d899110c5023e54581630082172c047412989561d4a002c005156a04e40948b068273066c58d410b80822bda018c4fd0a3100160cd80410b96155429d80050382042c09c85890b16296c2e6857114c600c41e8847a8273162c4a8858d0346164418881391469068e297858d016a14fc51c410b8082172c2aa858b000a08840558b1d086e2c5a055c3f71d1500160cd80410b96155429d858b0b9e16242c681a3015602cc27f8f5901160904085836d016a1e54002843715ea07dc544410b95c210dc56d40ab821616242c681a9037e070c0558896838701042e585550a76042c0d481bf0b1a02d40ef85b30dfa1b5c0e188931132130c002843709e1070e2c680b5021606a40ef87dd037f162c43841a98082172c2aa853b0b16151428684ff003a21c42c4858d0352225c31f88aa835315b42b9858d0f5e0b2c18386e711321c1445641a38082172c2aa858b0b1216340d185450a1a13fc00e80b3113a2284446889f11460dec2c88c7e834716240cd858b0b1a068c44e88a1111a02d40ef8138834701042e585cf01663d641208add0b160b3a0cdc5cd087e12dc4e84155888a2732059c0b302aa29f40fa8ad082ab07dc21640b380822a0c56981f315c500fe2e685710f7100ce0198a87007e29f2029c0530b1616344e140418166162c2c4858d0082073c56e844906d902ce2c58215039e02ca019c03500662b62059c1550166066c1018a96833705545458a970166162c2c485190b1a2b740cd850113262b9c58881f30cfd066e0598163803a162c2c6835882ab055410a80b30b9a162c2c4858d097e1cbc53c8adf043e1d641b641558b160854044858d0336058c0aa8ad4833702cc2c4858d0b9a162c2e7812f02f20e1400d836d00ae2b620aac21f016a19e43ca40b38b9a39d42c4858b0082073c56e89d106da055405940e58ae6173c2c48afb1616099407241638b1616240e7878481cb1ebc07241558296006a0a9c12d0406058a07fc1c30449007607f850b127203fc288810f003a14ac0a9853d02aa166412b89bb09ad0076087801d10d21b4c0cd81530c4e23ea00ec0ff0a2224dc2c2801d09f5066e0a9859902aa03fc288893704ae) (ReplayFast.packedGroup 6 0x80c03a80430912021200fc0830b4a008409d87110b7e008c00087eb00aa144403b8def005601c400f825b00760d22038c8e70fe900ee0e7801d040601c409281cb110607ec0ed87ab054a1cf2015c083004201dc6f780550a22073c09d871100461fac01d8409080e10043e1801f04b600ac038834880ef020c2d280210276196c02a8511039e1c4401180010fd6007401d898f00ee1d7c3fb85d10ba6020420084770ad20e1412d81fb0406010c0bb808582ae050a040c4810236078412d820300ea010c46d4021810611740418511004600041c287eb003a16f43f485948003169400088d4803f020c28883850b4a008c010800f003e02a414e8163003a01d40834055810a020c2d2802301d6145c0408054810b020c2d2851100460fbc20084870712046c2db847d01261b8a040c1c90f3d01560418511070a007429b803b0b4a02147a98221072a027c46a81070c42015404080b3017602b4181847701e903ae29b8083194e155413f81bc8177020c288839504423d4c1c2801d0046194429b85a50c4201540a380b3015a0c0c3af80eb01e2055c39e83d90262220c0ed82a51099027e00e809f010502160418511070a007401d8085013f080c083408582e2020c11f827f0aa206f201dc0830b4a263c288802310fa02140d187cf03aa06ec05d8409080e100429b834f002606940d78205013e1f14252846908ea1d4423b81d906721f5c71a80c7021208bc1c68517003a041c0c281570e7a01a41ec80df0262220c0f181fb03b608340f8803b04b2355c07e8d54820f16540d0409f810616940d1887d03aa02ec10289ab037a1b64793875f0a6e101c46a847f0baa12242a8809e8107008c04185350f46041c04180070a260074013800303aa008c155887d02be0ddc08f82951a0e139c661415f80060aac0a2823d03ba1ce414684670e5e34b2083c0230556020c003802703820fec0f585130006075443e811f052a1cbc2338d0a81370b54083408380460aac00d8be50a5e020c14b8031043a091c12982570b8a1f7a041c01b0a5e008c15584c30e56094a011c50b010615142838297003619dc011831b021e2e9c36686a50b5607540e7826f0a1a00741bc83db0a3a33fa041c0230a1600c2011c5450046141c04185370aa9020e041850b04c902666698bcd0432337a041c0830a16073c14b8cec8107073c28582d50b5619dc191802303aa07942a285550ba6174443e82ad04f209bc14b850d003a0ad41588be5060e020c1018131025605e41de809b070a2152041c6770646142c13c850d003a2f94137875b092206a427c882b0e1d008e28685b90eb60074011850709460ce4285826f00360a5c0878379098a0262011c0b710fa02a401183a70a0e020c0e3800f0a161bcc233825a80cb019408ac2fb07d5019608780070b86038401882fb0a6e01940af824104ea04520afc06505860c1c01881c1021e001c07085c302be0bec29b877282bf006c4eb8661013504564eb81148137026c4a14065800e0384018800717ca019413a810f0b8604561838dbb04ad041e08f8d1e80cb043c2e18065003a001c00d80e1098a0de4083409b924211bc07940998b8618aa032c00704120bec29b815f00ca08b40e9804f02dd01960af820905d60bec29b82490132019429b82fb0492026c003801b022a043a032c32700c9057e2868f590556001c5f2801b010a07f416182fb006214dc157803f064e1554141834903820a9c0af42af821e14a415785b482bf043c00d852917ca170c183832305aa089c68f8761057211bc0af42c38a6e0bec0ae42558aaa0fdc0ef4115822a124412a4283821e14dc003801b09a2155208ac5370a1a0aac44d823080cb0c0c3118564806300c429b82ff02b900c603281470c9a04541418537070a119c018414785fe045429b8055028d00c62aa803103bd0196032810e854f03541534065994e0a0c03284af060e045400d853b0a1a0aac26282cd058629a43e88253048e193c10e42c38a1a12bc1418065059a045400d853b05fe14dc155890f0da60f5419085470936047c184415b8ac6007209ec753000e2f9408785c3003614a437686cb098a04f43a4801c827b043c0038be5003614a41f785c30b92190c22d8f0311ca03e4267813d02b6089a160c26304ae08c43a982530b36125431e426781c2001c133401b803625a210fc01b043d047e00d811e8577006c47940dd80360372048c01b01210ae600d8880855f006c3e442ad80362582155c01b12dd0a5e00d836c852b006c198428d8036207a145c01b13a5015e00d805684f3006c462427380361dba137c01b077509ae00d8a7684cf006c3f2426580361eca131c01b12ad095e00d892c84a7006c48d424780362422122c01b129508f600d899a8477006c46e42338036293a118c01b12ed08ae00d88c0844f006c424421d803621da0afc01b1109051600d889681e7006c42b40e180361d2a05ac2fb02be00fa053c01b02f60df44b4407b85d62f22031c0d3014d01561018dbf098d006e4b9801b0b1e1bdc03d84350b06015200dc01b0ea60cdc05a401b81c202d400d852d0f5e018c03d83ef01e6249a080c69903320312079c07b0b5a1ddc421401b81e6006c254814b0b1e1bdc03d85830a460402079c0c10f5d01ee03d801b0606087203dc4d30a4603cc03d8583044e)))) (q (q (ReplayFast.packedGroup 6 0x1e0878245000205ec04c80070096098c1fe820b0035001e0008257000e003c04f80010019003e3a989d704ce089c0ce80a8800f095c00789d70002099c118808504a60c2c0448001000e08c40bd8b8b0922026a042c001000e08ac044817b0036027c11386ed0cca0212007c2570002003c04f800d84e6275c133825304620034185822b19920872007c9d704ce00840538753000208c4113822b0b821a440ce800e814f029c01089d7047603cc0608943028a0004119817b0036275c05e40c184ce000411985c10d221a240ce8e55028902f611d892101fe03ca05dc513001102e632a801a811709cc243808a816b01dc6b8409b84ce08ac385855f0136043a059c24504ce1cbc02b40a984621d4c13185a10825027e0108122805b00b423e84070a09012e0258461012b121425f405784222da2026c5f50c21012e374804b0ab605ec018801b052e08ac298805709ba1b3435283df044d012e246817b022e0c0407c85e30e9e027c1aa83c507a61ba4054804d0096025418a8ded1cea015c14b8cf481530c0407c848d02e6052418080f90bc6045c3a7809f06aa0f1471d8001059a386204fc48d060205cc0c883d309320a0204dc01b098a14a45f2862b17620aea04cc007052d025e1138091033a2a3a049c05504bd02262e0887d0461021628d821c81070004118400f8d12003a00ec399003902061c9801c80fb0dd400e4077876a0072038c3b7003901961dc801c80c30ecc00e405b873a007202ac447003900ee288803a80870d7c1b54027800220d2011c05b00f900860008007800e00361188253001a2f9400d85c104ce043c26286ed0d96008408b84590eda0912010c00d17ca08c42e0803104ce1a4438c825706161d4c2f08262801b001c0bd800d13ae099c01882c0801b05ec018875304a608c412b818b044e0674006400f9caa0872006c33304c500260008008800f00c4003801b021e2f9429485c30dda1b2c12b853705f6057409e8aa90489000e00e86310172205c24980f68003009c00080430a22148a000c003001e000406b800c801f010c00180550046010c288887d001e0234030400f80ca008c021800f011a22d2007c021001e09dc353810e80cb008c021808d10d5003e0118043004e003c04689108047010c001802300ab14dc18182988047010c28b801d10fa0084288800f0ea6113425085870046245402a88bb12ca17143838cc90d620c1c3e280ed12a1010e021800100ca030413782790086000403280c100460aac033c01b09860a5c40a40658006054410f40438006054410f800e8043008412b800310fa00c40a580bd0001008601080278a6e000c18181548043145c2888003004621f40068329001e15ac01080270bee073c1078473124e3c7c36286cf0db6199c48688b1021e07fc2a18067199e088c13a82b5011219ac3f584ef0131009e006856b0a22249c006800f0ad6144423987930a7600842fb8f1f0d8a1b6c4868269116100860118928801f0f74001400d800621f40a580008007010c032801d001e0004010800d004621f4155851905aa009c001861d03da037439c84670e5e231a021c07100ca0074021800f004621f428886510ea6240c4b281dd029a2542038c065003a0de432a4065801e003401080230a26145c13781cf0556006c14b82d509862b5c40a404380aa010c00e85170439015610e851110e1010e43e8753008613dc4364043804621ca010c00f0002003418d865700421f442a88553011e11b42f94021801e2104000400f801a008c060804300aa1544007831d06a61462007c00f00aa070c021800d0182008c182851919060a4c1918043001a030419485ad004600842de8559035611dc0df4055821e21f4011800d0182010c3c98323096a007402a8523060e01c42e180770bee050c03283250aae0cfc45d89150ade1a2203bc1cf05a233b2038c5c310fa00340608793096a148c1838585185a019645c85f708de050a02ac2ab003609e424f4043801a0304021400f801a030400780438a2e00ae087802b0035003e00685ad0baa010c01180c10a3216f41598739003a02341c28595024e003c195805508e2046a02ac1cf02a6050c67640438046003406080218b5a380428c400f8652008c2de82c4801b008c00685790b5a16940008065055600c449589fd0135003600680010c3a008401f82fb000e14dc007898f057e010c2f785f10aa2129423680c50f760a9c06d829b012e047408483c30265010e0068001007e003c4c7861d00420bec003853700460c9c03280c50672145c153801d0fd60e14083400f801a0454000400d800e008c08785c3001a0aac00d85290a32003c3c7828b1015003e1b9880a801b145c0468007070a0b446e080230e720074006800f015201d42ca400d8a2e0234003838505a237040118739003a00340eb8594801b263c28b807100461ce402a80ad0086145c0468007070a0b446e0801d016a0ca429b80230b2a003409382c50bd6067c1eb802904422222038c2d11b82023401185170e72001c2ea867d0a2e007429b8385008615842ca40558b5a263c194810080870a142d6898f0d32066419c403b8a2e2092015c2971859008600382fb0cf9007e0e483a88003020c28b8083000201542888023003a1fac01081cf003e02b41c485b1094a0e1412d847f03f6) (q (ReplayFast.packedGroup 6 0x1c018802b002a0b44097812b0242002c00c804d008a2e34636805911f20a9469881b51a92017403382f71256039c44388b1031233ec10d8bf080cf15fc2bc80e9027233ec0fb8d5e80bb0bf40a482f280b300c465d84a9061a0cec0ce8d5f106e0bf40a4848905e605d410382291cc10136018874d10cd0116003801505a2006401c802b0a2e1f8a00cc00700160054090812b025e0b440158d8b1702318c6578019008a1f8c0388065006a36146c181031cb9011600380450a2a013c0e7822103a63d4c048401980620b5c015886710d60674220882d0df60524649400b800e005409782d1005600f46c58019000e00c400a802b025e0b4401e8d8b1a1212440958b81009a33cc02281f70fc6002c490404d800e16ec0d980ab0362001c02681df03920d32026c4e7033501266528b4b03ea32a2022cb81000e33cc0fb81f31aa23494287839680571d4c003801505a2001c28580070d6a00d40158045009221cc0188007125216742e0851112ca0df40194049800e118c35a80350b0e0122022c0070b82241428882a3120500ae00386b5006a161c231803d0056011428789050093043c2cc853d0a56121459b8604808b001c432810f008a2414284890300821fea022c045058622ba022c0070b8207e428889028057001c186850b000e00c400d86b5006a118c2ec892912460894015403d80621e2446c40398062248418688fc806b012441e402b8056016c6ce402b80623cfc74c83ad1b4a368c42388de802b001c28b8014804f11f424083f107cd005600a803d1ae100560188007004e37140158d1f002a117401c80c301620f841fa86211afa2de43d38d6d006a011402c8d4d1c9a0f62022c181195900f60038015007202c43108b790382009c22e839100ee01bc34e8f068073001c28880070056347c02e8015004e11747838221039e35b41d382151ae201bc1ab8127025a080c0228c5d184e2f8c65681d301be00f406581a5009900ae00380150a160be40d64015800e14440038ced004e118c00a88b900562de401c886d000e00c4013845d087e2c145848067092212b438786bb0a4e021435483a30a16176c05a40679afa1254025c00110f100e6003803119da00540158b79004e118c45c835d059e07dc68f8d4d04c20a2400086f101261e52015c0070062009c231845d024e080c62e8cad0992012c13882cf07b211e46e280731af900566768027042a00546a6802b17c6033411f803916f2049c0968c5d184e32b4761813f053e18640da85ff1a3e093472c403983ee019a015c2150406001c5bc824b0c1e17fc0fb80d10a16085c13d8d3f049a3d6468f4015800e009c00a8be3040608e411b806706ba347c13080870a1607a441d802900550056003821519da009c01c850b050a09fc04b8127025a287403a8c5d184e32b46b68013002a037c06581e90756184468f8d7106ae1b7a04bc007004e1174033835d1a3e07a401487d90055019e003802708ba019a013c0070a1635ec04c8027012e2de2013c099004e0eac05887da813335ec6b8807116f2080c00380311af601c45bc80611ada3af46a68dc1019a14442df87291b7a16a405780ad016232b40e8871503da129c08e8d671afa3174403824f07d210bc36e409780ca38546b64093892a35f2048c345041224aa017ce95005d023e22e8006811b121c70a82e680d7001c018808f00021444497895912d601ac3a9819d011a121c28588791216084c4b885a303ba00fc48e80a50fdd01ae00380010a2225ac245850b0a5e01ac0038031000225c4288896b125e0c3c485887904262f0401f86c5117e2472047c0070036170401086e90a22023c4a9800f12a1023e00385110ea6015424a85c1021e024c256853d0d761cc44b2408b8062248c66a88fe809325040458049011e00c44a1892108aa23f2047c0011299012643e894d011623f40188921128201242c2886b0042251c0e6814f116a0b0c48840498092001a045c00701160c3c4a1408b8062001c490819d05a232b2044c0011471021643085311121020e26f84d880cf0e1433f8d6c8097080c5364031800e145c0038511000e012c018838505a635b2025c0310bf22522024c511128900c62e3800680570eac0374027800e142c1d640218a16001a00dc517000d002628880078042002412b801b02f6000411880270056001c24384010092099c1318753012e056a015c5130035009e05d801b81c200840038401004e0a3c003802712aa020c00d85850b8217243218007004e00ac11387530122058407c845b1e05003e297800e805f3714351402b8012095a013c01b040202e2004c009000e193401540098a0e0022007c20110150026018800f000e009c0048e130a260eac017841f025e04b4037402f8002003c0048f6b004e144c29a804f0cc60f2470983ab005e05a46df8a3a805f139c0ef4009801e001c28980090a6a00bc1d580270002022c0bd82ab13de098c02d804b00aa1d4a025c22b0a661d4c0488a9502da08c2013c007001e14d415580270a26012c01783ab090e3c0c10e8067011e04c416687a311d6016c1314067800e121c200804901222f8a025c007001e139c163400f800e193400082ab04de09ac003864d00cd003605f8dfe800f000411885c1000e275c133870d048a1abc13187531a2e0ff400d85130165) (ReplayFast.packedGroup 6 0x1e00580030256121c003842a8007002401685770006121c41284228007002c01080b1004a02b400c811d026e000403a8029075200241a18003004a002c00980950212007c03a83be802f002c06a80c7034a005c00e8cbb188632945e18cb50086061c06f8259006e19b40408022803b002c06a80d9003a2f4c5f88bdd174a0a9419d80670fc600aa00ec0170026056401880431b3a21d400e805f00c5010e1128055128500c601b815902fe002c06c81a514aa00c430b80df004618cc03e86470cb23562018cc6d18ce018463240038006009e6c58d8500c2360a00fc12b00f1002e005801980d201cc016400b815a009408e813501f2002a008c3f311d601c4208400b802a009c00d812b025e002c04284bd0dd21ea43c58e9303bd002e3a980310032004400d800b00aa022200cc00b00360054013812f00ee00540378027003604ac20d804900322d5465083a500e23a5467b4019804e106c00d805500320054037801f00e604ac023804b00e207dc0218d5b0a0207ba025cb4b16e207c419d8b5f02162e02023c0270836006c02a8019020a0054037801f00e604ac09c80431696067441f404380e207cc6528d2b0956010c699400b802a006c013812b025e01bc00f8073171a002c6cb80470836012467d81f703e6357c09c8d308093139c089400b804e005409783730016007a018c01b002a009c095812f003e01cc20587e3171a011c005c001001600c2023c39f19f607dc0f98d5f1a6239241cb80470fb1007e0138015025e006c095801f00921ea4025806f009e077c3618064809f1ea4041827c8097009c00a812f1306002a024c0850ea602140138015025e002c090812b00922e3465d8c6d0912021c0b5816517e2325c06480e30c0e18e40a040498036007c3f180551119007e01d80268017008400a802700e6007c01d800b009500ee082806b1059007e00a80270036174c039806f003e013c01d401f825607ac0db801f037206540ef403b802a04ac17c806f00e600ec02884e303960e1429085530a6e17ec1f988eb009202440388b54809f006c00a802702560be403780730ba60dcc0ef808d003e013c1088b5f00220004343401f9eb207b422b81b705de030c00f4065802a009c00d812b03be019404286e9097a1ea4749406580360054013812b03be01cc0908009004202343d180650cfe2e0c6598c651a5201b406787a901f60ea40458d828063006c0138077001200c203bc0150256077c010808c8063006c00a80270256077c01083ad002a01cc01087a3025601940ef80b707ea095403b80310076013c5c68b4b02522e3a036c2fd02a9019602e80651b2e360c03d87e300d9019602e807f1b1601945c0407f80f6010403f404f80ca2eb201dcb83097634a2018c2fb009e08841ca8235048614140b38086800f00ec00340038062000a048c0310991022e018884680db00c403640858d6a001a03fc03101ed01ee018881680f33704003407780621a5203ac0310e2901ce168800680df16ec00340698b52001a033c03112410176018832e80b700c449440598062219a029c031124d0136018892e808f14240034045806223e201cc031051100d62de8006805b16fc003402b80622632013c0070a2e005e00380150b7a3c0c00380151032009c61780711662005c0928bfb182a05f41018ba105a23af4612805f00563084126839f183a07c40d3807f00f100ae0038dbd015e011c0f381ed0a121f62013c0170042385200bc007185620640328b3104060184617850b1e1a01a2008c007002a0b44005c031000e00ac00580390022161c2e08ceb002e23e4491849504be0ff425686bb0d7a1aa4359840f021a10ec15086d509da24a428489270a1e010200bc00719d600ac005803900220c3447f849507fa12b435d86bd0d521acc207810d0036016c02089050a12240a008c03108822082005c0070056002c008851714e9004600380150b7a362a005c00b005600541838017056e009c01a8053031a00c400a85d9056e1c54197884703260d0400a8193056e047441f80ef0022055c6e9809c804f00c400a80170bb20adc197800b05fa05242448172802f001c00b80270062176400a82d102920cba013c307001600ac01a8053000e00541688027006220fc491808b0c5a0d6a013c0070062176400a82d1095210fc3f181350bfa0f2c3934017860e00ac00b803500a600c400385d9002a0b4419782d7003220fc0ce8c7d008a310a00bc00b0056005401880070bb20b4419782fd095212241438d950afe009a005c007006200ac25485d9002a002c168832f00b20134081801709120174016814a80bb00c42fe404d800e00c402c804d0016176400a82d1065e0b5c095812f02420c1c07c802b006a3c64033819700ba12ac48c804518f9019e00380310bb20054168833505c209b441f892310da067402440458306011202ec03118de32f464c86fb033a248a02cc00700621764005801505a20cbc0a480070062002c00a82d10bb2039c19782e9009a211c095812f005600d408c87e303be16ec28780a2809b001c018800b0bb20054168832f05ae211c38a812b025e0484183802b057a31b45c68cbb02fa011464b82e305d2039c03d818f02920cf412181891a920b841368cfb17e2086c6af81c51a61011631d80e30141006601889228017))) (q (q (ReplayFast.packedGroup 3 0x42009c77b0d45002e00e8f02800f00040034003811e121c00a83bd0856000c50a40078032006c04788e5000e0174781802f002a002a002c0210da225943688873004614bc2c2859d0da21704012830d0f421c1c258870b0e2e36ac337825101a60fb40c0861f000a00743198541002630b40f88ddd05520a4408840258da2016a011c6d100422412009c6eb14a6004c3a940158256005200fc06f0029007601a8014803301cc00a4017802a023c24383cb12f1004e2488c7a80172e046c280711b15001e01e80a50099000e01480af0162002c000800900420ea400c807503da000c0958125000e0d0c0138095002d) (ReplayFast.packedGroup 2 0x1b2412e8947008200ca006c9050b82003a005c001009a0024005802100b5002e001805300b2019c3688019008a097436986c7104d001e1fe822500ad000e00e8487000e005c00a80030d2610aa003c01b003a121c0048019003e001c0008021007e02340e786e90016100421180130de2003401c803b01ca)) (q (ReplayFast.packedGroup 1 0xc0028009000225144b585c112a21d1c003400580060004002801b129a010432a40058032000c26980050016170400d8021001a0c345db859d0e36) (ReplayFast.packedGroup 0 0x30002002400d800510d621c443c85c110da089421c40058036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24003 : (runProg 6 (evenMask 217) (s24003,get4 s24003 0) p24003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h40 h46 h64 h76 h80 h84 h90 h102 h104 h107 h109 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s24003 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4584,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1044,(R Z5624 u107 107),Z1044,Z1044⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z7058 u28 28),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,Z3333⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5113 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u120 Z1217 120),Z5979,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R u109 Z2346 109) u125 125),Z7308,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3609⟩,⟨⟨(R u76 Z470 76),(R (R Z5320 u26 26) u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u126 Z1542 126),(R Z6542 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u116 Z2649 116),Z7561,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3864⟩,⟨⟨(R u7 Z714 7),Z5425,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1752,(R (R Z6851 u40 40) u104 104),Z1752,Z1752⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7765 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4220 u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4692,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1098 u30 30),(R Z5678 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2180,(R (R Z7102 u40 40) u104 104),Z2180,Z2180⟩,Z3386⟩,⟨⟨(R Z296 u102 102),(R (R Z5163 u84 84) u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1353,Z6122,Z1353,Z1353⟩,⟨Z2437,(R (R (R Z7406 u40 40) u80 80) u104 104),Z2437,Z2437⟩,Z3674⟩,⟨⟨(R u76 Z575 76),(R (R Z5342 u26 26) u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1589,Z6717,Z1589,Z1589⟩,⟨Z2741,(R Z7593 u28 28),Z2741,Z2741⟩,Z3886⟩,⟨⟨(R Z780 u12 12),(R Z5480 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1782,(R (R Z6896 u40 40) u104 104),Z1782,Z1782⟩,⟨(R u57 Z3033 57),Z7827,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4293 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4945 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1124,Z5773,Z1124,Z1124⟩,⟨Z2243,(R Z7193 u80 80),Z2243,Z2243⟩,Z3456⟩,⟨⟨(R u71 Z331 71),(R (R Z5206 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1388,(R (R Z6274 u40 40) u104 104),Z1388,Z1388⟩,⟨Z2507,(R Z7485 u80 80),Z2507,Z2507⟩,Z3763⟩,⟨⟨(R Z621 u45 45),(R (R (R Z5373 u26 26) u90 90) u107 107),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6779 u80 80),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2848 u56 56),(R Z7648 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4094⟩,⟨⟨Z864,Z5520,Z864,Z864⟩,⟨(R u116 Z1852 116),(R Z6939 u80 80),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u62 (R u57 Z3125 57) 62),Z4342⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5063 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5810 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u76 Z2286 76),(R Z7254 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3525⟩,⟨⟨(R u1 Z392 1),(R Z5283 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1472 u30 30),Z6390,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u116 Z2590 116),(R (R Z7517 u40 40) u104 104),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3806⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5401 u26 26) u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z6814,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2942 57),Z7727,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4150 u84 84)⟩,⟨⟨Z938,Z5576,Z938,Z938⟩,⟨Z1977,(R Z6993 u28 28),Z1977,Z1977⟩,(R Z3234 u64 64),(R Z4480 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4608 u107 107) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1054,Z5642,Z1054,Z1054⟩,⟨(R u121 (R u109 Z2128 109) 121),Z7064,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,Z3352⟩,⟨⟨Z247,(R Z5132 u84 84),Z247,Z247⟩,⟨(R Z1229 u84 84),Z6002,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z7320,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3615⟩,⟨⟨(R Z491 u90 90),(R (R Z5325 u26 26) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1554,(R (R (R Z6551 u28 28) u40 40) u104 104),Z1554,Z1554⟩,⟨(R u116 Z2694 116),(R (R Z7573 u40 40) u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3874⟩,⟨⟨(R u7 Z723 7),Z5433,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1761 u102 102),Z6866,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7783,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4254 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4720 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1105,Z5696,Z1105,Z1105⟩,⟨Z2187,(R Z7133 u28 28),Z2187,Z2187⟩,Z3413⟩,⟨⟨(R u71 Z318 71),(R Z5185 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1362 u28 28),Z6138,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2454,(R (R (R Z7439 u40 40) u80 80) u104 104),Z2454,Z2454⟩,Z3708⟩,⟨⟨(R u76 Z582 76),(R (R Z5347 u26 26) u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1597,(R (R Z6726 u40 40) u104 104),Z1597,Z1597⟩,⟨(R u62 Z2777 62),(R (R Z7607 u40 40) u104 104),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R Z3911 u26 26) u90 90)⟩,⟨⟨(R u1 Z817 1),Z5497,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1814,Z6919,Z1814,Z1814⟩,(R u121 Z3048 121),(R (R (R Z4298 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4950 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1128,Z5781,Z1128,Z1128⟩,⟨Z2248,(R Z7205 u28 28),Z2248,Z2248⟩,Z3472⟩,⟨⟨(R u7 Z335 7),Z5230,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1392,(R Z6314 u80 80),Z1392,Z1392⟩,⟨(R u57 Z2522 57),(R (R Z7496 u40 40) u104 104),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3778⟩,⟨⟨(R u109 Z635 109),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1637,(R Z6786 u80 80),Z1637,Z1637⟩,⟨(R u120 Z2860 120),(R (R Z7678 u40 40) u104 104),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R Z4108 u117 117)⟩,⟨⟨Z897,Z5531,Z897,Z897⟩,⟨Z1859,Z6947,Z1859,Z1859⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z4366⟩⟩,⟨⟨⟨Z141,(R (R (R Z5076 u26 26) u84 84) u90 90),Z141,Z141⟩,⟨(R u71 Z1169 71),Z5841,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u109 Z2322 109),Z7275,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3545⟩,⟨⟨(R u65 Z421 65),Z5301,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1485,Z6434,Z1485,Z1485⟩,⟨Z2611,(R Z7524 u28 28),Z2611,Z2611⟩,Z3825⟩,⟨⟨Z686,(R (R Z5406 u26 26) u90 90),Z686,Z686⟩,⟨(R u65 Z1700 65),Z6820,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2947 57),(R Z7737 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4168 u84 84)⟩,⟨⟨(R Z966 u84 84),(R Z5582 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1995 7),Z7016,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3256,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4654,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1074 u117 117),Z5652,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2159 u46 46),(R Z7073 u80 80),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3372⟩,⟨⟨(R u38 Z267 38),(R Z5151 u84 84),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u57 Z1251 57),(R Z6042 u80 80),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2401,(R Z7358 u28 28),Z2401,Z2401⟩,Z3620⟩,⟨⟨(R Z515 u12 12),(R (R Z5330 u26 26) u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1565,(R (R Z6610 u40 40) u104 104),Z1565,Z1565⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7582,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3878⟩,⟨⟨(R u71 Z746 71),Z5438,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,(R (R Z6877 u40 40) u104 104),Z1765,Z1765⟩,⟨(R u57 Z3019 57),Z7793,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4266 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4912 u84 84) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1113,(R Z5754 u107 107),Z1113,Z1113⟩,⟨Z2198,(R (R Z7158 u40 40) u104 104),Z2198,Z2198⟩,Z3424⟩,⟨⟨(R u71 Z322 71),(R (R Z5195 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1368,(R Z6194 u28 28),Z1368,Z1368⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z7457 u80 80),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3716⟩,⟨⟨(R u76 Z592 76),(R (R Z5353 u26 26) u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1602,(R (R Z6743 u40 40) u104 104),Z1602,Z1602⟩,⟨(R u62 Z2790 62),(R (R Z7623 u40 40) u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4050 u84 84)⟩,⟨⟨(R u65 Z845 65),Z5508,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,Z6923,Z1818,Z1818⟩,Z3071,(R (R Z4307 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4961,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),(R Z5796 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2256,Z7223,Z2256,Z2256⟩,Z3505⟩,⟨⟨(R u7 Z340 7),Z5242,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u76 Z1430 76),Z6350,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2556 u117 117),Z7503,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3784⟩,⟨⟨Z652,(R (R (R Z5384 u26 26) u90 90) u107 107),Z652,Z652⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z6796 u28 28),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R (R Z7700 u40 40) u104 104),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R Z4124 u84 84)⟩,⟨⟨(R Z913 u84 84),(R (R Z5555 u107 107) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1871,Z6955,Z1871,Z1871⟩,(R u126 Z3207 126),Z4404⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u71 Z1175 71),(R Z5859 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u109 Z2328 109),Z7287,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3574⟩,⟨⟨(R u65 Z428 65),(R Z5308 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1496 u125 125),Z6490,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2634 u52 52),(R Z7530 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3837⟩,⟨⟨(R Z700 u80 80),(R (R Z5411 u26 26) u90 90),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1706,(R (R Z6834 u40 40) u104 104),Z1706,Z1706⟩,⟨(R u121 Z2952 121),(R (R (R Z7749 u28 28) u40 40) u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4184 u84 84)⟩,⟨⟨Z971,Z5591,Z971,Z971⟩,⟨(R u71 Z2018 71),(R (R Z7027 u40 40) u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R Z3260 u125 125) u128 128),(R Z4554 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4676,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1079,Z5667,Z1079,Z1079⟩,⟨Z2167,Z7082,Z2167,Z2167⟩,Z3378⟩,⟨⟨Z287,(R Z5156 u84 84),Z287,Z287⟩,⟨(R u121 Z1279 121),Z6086,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u109 Z2429 109),(R (R Z7389 u40 40) u104 104),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3653⟩,⟨⟨(R u76 Z520 76),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1580,(R (R Z6654 u40 40) u104 104),Z1580,Z1580⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7588 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3882⟩,⟨⟨Z762,Z5467,Z762,Z762⟩,⟨Z1770,Z6889,Z1770,Z1770⟩,⟨(R u57 Z3029 57),(R (R Z7809 u40 40) u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4286 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4939 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1118,(R Z5760 u107 107),Z1118,Z1118⟩,⟨Z2210,Z7169,Z2210,Z2210⟩,Z3441⟩,⟨⟨(R u71 Z327 71),(R (R Z5201 u26 26) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1374,(R Z6234 u80 80),Z1374,Z1374⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z7471 u80 80),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3758⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z5358 u26 26) u90 90),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1606,(R (R Z6759 u40 40) u104 104),Z1606,Z1606⟩,⟨(R u126 Z2816 126),Z7636,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4060 u26 26) u90 90)⟩,⟨⟨(R u65 Z853 65),Z5514,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,(R Z6933 u80 80),Z1833,Z1833⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),Z4322⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5027 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5802 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u76 Z2281 76),(R Z7248 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3517⟩,⟨⟨(R u71 Z366 71),Z5271,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1461,Z6370,Z1461,Z1461⟩,⟨(R Z2584 u52 52),Z7508,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3792⟩,⟨⟨Z663,(R (R (R Z5389 u26 26) u90 90) u107 107),Z663,Z663⟩,⟨(R u1 Z1672 1),(R Z6808 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2938 57),(R (R Z7707 u40 40) u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4132 u84 84)⟩,⟨⟨Z921,(R Z5568 u117 117),Z921,Z921⟩,⟨(R u38 Z1931 38),Z6975,(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z3211,Z4462⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1194,Z5939,Z1194,Z1194⟩,⟨(R u109 Z2336 109),(R Z7298 u80 80),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3589⟩,⟨⟨Z440,(R (R Z5314 u26 26) u90 90),Z440,Z440⟩,⟨(R u126 Z1530 126),Z6518,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u116 Z2642 116),Z7548,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3860⟩,⟨⟨(R Z704 u80 80),Z5419,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u38 Z1724 38),(R (R (R Z6843 u28 28) u40 40) u104 104),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u121 Z2957 121),(R (R (R Z7754 u28 28) u40 40) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4196⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5613 u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2023 71),Z7033,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3321,Z4566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4594 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1046,Z5636,Z1046,Z1046⟩,⟨(R u121 Z2117 121),Z7059,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3339⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5118 u84 84) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u120 Z1223 120),Z5986,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R u109 Z2347 109) u125 125),Z7309,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3611⟩,⟨⟨(R u76 Z477 76),(R (R Z5321 u26 26) u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u126 Z1546 126),(R Z6543 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2658,Z7563,Z2658,Z2658⟩,Z3866⟩,⟨⟨(R u7 Z716 7),Z5426,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1758,(R (R Z6858 u40 40) u104 104),Z1758,Z1758⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7771 u40 40) u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4228⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4702,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1101 u30 30),Z5688,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2183,(R (R Z7113 u40 40) u104 104),Z2183,Z2183⟩,Z3388⟩,⟨⟨(R Z298 u102 102),(R (R Z5164 u84 84) u107 107),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1355,Z6126,Z1355,Z1355⟩,⟨(R u109 Z2441 109),(R Z7412 u80 80),(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3675⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1592,Z6718,Z1592,Z1592⟩,⟨Z2743,(R Z7596 u28 28),Z2743,Z2743⟩,Z3898⟩,⟨⟨(R Z783 u12 12),Z5492,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1788,Z6897,Z1788,Z1788⟩,⟨(R u57 Z3034 57),(R (R Z7843 u40 40) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4294 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4946 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1125,Z5774,Z1125,Z1125⟩,⟨Z2244,(R (R (R Z7197 u40 40) u80 80) u104 104),Z2244,Z2244⟩,Z3458⟩,⟨⟨(R u71 Z332 71),(R (R Z5207 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1389,Z6278,Z1389,Z1389⟩,⟨(R u57 Z2509 57),Z7489,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3764⟩,⟨⟨(R Z625 u45 45),(R (R Z5375 u26 26) u90 90),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6780 u80 80),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2850 u56 56),Z7656,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4096⟩,⟨⟨Z877,(R Z5523 u107 107),Z877,Z877⟩,⟨Z1853,(R (R (R Z6941 u40 40) u80 80) u104 104),Z1853,Z1853⟩,(R u62 (R u57 Z3129 57) 62),Z4348⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5071 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5812 u107 107) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u76 Z2287 76),(R (R Z7260 u40 40) u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3528⟩,⟨⟨(R u1 Z398 1),Z5292,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1476,Z6406,Z1476,Z1476⟩,⟨(R u116 Z2598 116),Z7518,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3821⟩,⟨⟨Z683,(R (R Z5402 u26 26) u90 90),Z683,Z683⟩,⟨(R u65 Z1694 65),Z6815,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2943 57),Z7729,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨Z940,(R Z5577 u117 117),Z940,Z940⟩,⟨(R u7 Z1990 7),(R (R (R Z6996 u28 28) u40 40) u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z3235 u64 64),Z4486⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4614 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1070,Z5645,Z1070,Z1070⟩,⟨Z2136,(R Z7069 u80 80),Z2136,Z2136⟩,Z3353⟩,⟨⟨Z261,(R Z5136 u84 84),Z261,Z261⟩,⟨Z1235,(R (R Z6010 u40 40) u104 104),Z1235,Z1235⟩,⟨(R u126 Z2386 126),Z7332,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3616⟩,⟨⟨Z493,(R (R Z5326 u26 26) u90 90),Z493,Z493⟩,⟨Z1557,(R Z6558 u28 28),Z1557,Z1557⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7574,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3875⟩,⟨⟨(R u7 Z725 7),(R Z5434 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1762,(R (R Z6869 u40 40) u104 104),Z1762,Z1762⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7787 u40 40) u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4258 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4730,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1107,Z5700,Z1107,Z1107⟩,⟨Z2188,(R (R Z7147 u40 40) u104 104),Z2188,Z2188⟩,Z3415⟩,⟨⟨(R u71 Z319 71),(R (R Z5188 u84 84) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1363 u28 28),(R (R Z6150 u40 40) u104 104),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2461,(R (R Z7446 u28 28) u80 80),Z2461,Z2461⟩,Z3710⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1598,Z6734,Z1598,Z1598⟩,⟨(R u62 (R u38 Z2780 38) 62),(R (R Z7613 u40 40) u104 104),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3918⟩,⟨⟨(R u1 Z823 1),Z5498,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1815 u107 107),Z6920,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u121 Z3055 121),(R (R (R Z4299 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4951 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),Z5782,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2250,(R (R Z7210 u40 40) u104 104),Z2250,Z2250⟩,Z3489⟩,⟨⟨(R u7 Z336 7),(R Z5231 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1393,(R Z6321 u80 80),Z1393,Z1393⟩,⟨(R u121 Z2541 121),Z7497,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3780⟩,⟨⟨(R u109 Z641 109),(R (R Z5380 u26 26) u90 90),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1643,(R (R (R Z6788 u40 40) u80 80) u104 104),Z1643,Z1643⟩,⟨(R Z2877 u117 117),(R Z7690 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z4114⟩,⟨⟨Z909,(R Z5547 u117 117),Z909,Z909⟩,⟨(R u116 Z1860 116),(R Z6949 u28 28),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u126 Z3204 126),Z4368⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z5078 u26 26) u84 84) u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1171 71),Z5845,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u109 Z2323 109),(R (R Z7278 u40 40) u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3547⟩,⟨⟨(R u65 Z422 65),Z5302,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1487,(R Z6454 u28 28),Z1487,Z1487⟩,⟨Z2613,(R Z7525 u28 28),Z2613,Z2613⟩,Z3830⟩,⟨⟨Z695,(R (R Z5407 u26 26) u90 90),Z695,Z695⟩,⟨(R u65 Z1701 65),(R (R Z6824 u40 40) u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2948 57),(R Z7741 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4170 u84 84)⟩,⟨⟨(R Z967 u84 84),(R Z5583 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1996 7),(R (R Z7017 u40 40) u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3257,(R Z4498 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4660 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1075 u117 117),(R Z5663 u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z2161 u46 46),(R Z7075 u80 80),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3373⟩,⟨⟨Z268,(R Z5152 u84 84),Z268,Z268⟩,⟨(R u121 Z1274 121),Z6046,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2406,(R (R Z7365 u40 40) u104 104),Z2406,Z2406⟩,Z3642⟩,⟨⟨(R Z517 u12 12),(R (R Z5333 u26 26) u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1566,(R (R Z6611 u40 40) u104 104),Z1566,Z1566⟩,⟨(R u120 (R u116 Z2704 116) 120),(R (R Z7583 u40 40) u104 104),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3879⟩,⟨⟨(R u71 Z748 71),Z5441,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1766,Z6878,Z1766,Z1766⟩,⟨(R u57 Z3020 57),(R (R Z7798 u40 40) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4268 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4919 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,(R Z5755 u107 107),Z1114,Z1114⟩,⟨Z2200,(R (R Z7163 u40 40) u104 104),Z2200,Z2200⟩,Z3425⟩,⟨⟨(R u71 Z324 71),(R (R Z5196 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1369,Z6202,Z1369,Z1369⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z7463 u40 40) u80 80) u104 104),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3719⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R (R Z5354 u26 26) u90 90) u107 107),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1603,(R Z6749 u80 80),Z1603,Z1603⟩,⟨(R u62 (R u38 Z2792 38) 62),(R (R Z7624 u40 40) u104 104),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,(R Z4052 u84 84)⟩,⟨⟨(R u65 Z847 65),Z5509,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1820,Z6925,Z1820,Z1820⟩,(R (R Z3092 u52 52) u64 64),(R (R Z4308 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5000,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),(R (R Z5798 u107 107) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2259,Z7224,Z2259,Z2259⟩,Z3506⟩,⟨⟨(R u7 Z342 7),(R Z5243 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u76 Z1439 76),Z6358,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2560,Z7505,Z2560,Z2560⟩,Z3786⟩,⟨⟨Z653,(R (R (R Z5385 u26 26) u90 90) u107 107),Z653,Z653⟩,⟨(R (R Z1657 u80 80) u128 128),Z6799,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7701,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5557 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u38 Z1874 38),(R (R Z6966 u40 40) u104 104),(R u38 Z1874 38),(R u38 Z1874 38)⟩,(R u126 Z3208 126),(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1177,Z5862,Z1177,Z1177⟩,⟨(R u109 Z2330 109),(R Z7294 u80 80),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3575⟩,⟨⟨(R u65 Z430 65),(R Z5309 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1497 u125 125),(R Z6494 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2635 u52 52),(R (R Z7534 u40 40) u104 104),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3854⟩,⟨⟨(R Z701 u80 80),(R (R (R Z5413 u26 26) u90 90) u117 117),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1712,Z6835,Z1712,Z1712⟩,⟨(R u121 Z2953 121),(R Z7750 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4186 u84 84)⟩,⟨⟨Z973,(R Z5594 u117 117),Z973,Z973⟩,⟨(R u71 Z2019 71),(R (R Z7028 u40 40) u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3261 u125 125) u128 128),(R Z4556 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4680 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1082,Z5670,Z1082,Z1082⟩,⟨Z2171,Z7084,Z2171,Z2171⟩,Z3382⟩,⟨⟨Z290,(R (R Z5158 u84 84) u107 107),Z290,Z290⟩,⟨(R u121 Z1280 121),(R Z6110 u80 80),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u109 Z2430 109),(R Z7398 u80 80),(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3654⟩,⟨⟨(R u76 Z522 76),(R (R Z5338 u26 26) u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1583,(R (R Z6674 u40 40) u104 104),Z1583,Z1583⟩,⟨Z2731,(R Z7589 u28 28),Z2731,Z2731⟩,Z3883⟩,⟨⟨Z772,Z5471,Z772,Z772⟩,⟨Z1771,(R Z6891 u28 28),Z1771,Z1771⟩,⟨(R u57 Z3030 57),(R (R Z7811 u40 40) u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4290 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4940 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1119,Z5768,Z1119,Z1119⟩,⟨Z2212,(R Z7173 u80 80),Z2212,Z2212⟩,Z3445⟩,⟨⟨(R u71 Z328 71),(R (R Z5202 u26 26) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1375,Z6245,Z1375,Z1375⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z7479 u40 40) u80 80) u104 104),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,Z3759⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R (R Z5359 u26 26) u90 90) u117 117),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1614,Z6761,Z1614,Z1614⟩,⟨Z2825,Z7639,Z2825,Z2825⟩,Z4064⟩,⟨⟨(R u65 Z854 65),Z5515,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z6934 u80 80),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,(R u116 Z3106 116),Z4332⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5040,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5805 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2283 76),(R Z7250 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3519⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z5273 u117 117),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1469 u30 30),Z6374,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2585,Z7511,Z2585,Z2585⟩,Z3801⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5397 u26 26) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1674 1),Z6809,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2939 57),(R (R Z7713 u40 40) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4136 u84 84)⟩,⟨⟨Z922,Z5570,Z922,Z922⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),Z6978,(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,Z3231,Z4466⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5105 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1205 u56 56),(R Z5970 u80 80),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z7300 u80 80),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3591⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z5315 u26 26) u90 90),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u126 Z1535 126),(R Z6534 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u116 Z2643 116),(R (R Z7557 u40 40) u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3861⟩,⟨⟨(R u7 Z707 7),Z5421,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1726,(R Z6844 u28 28),Z1726,Z1726⟩,⟨(R u121 Z2961 121),(R (R (R Z7759 u28 28) u40 40) u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4200⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z5616,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2083,(R (R Z7048 u40 40) u104 104),Z2083,Z2083⟩,Z3323,Z4570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4598 u107 107),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1050,Z5637,Z1050,Z1050⟩,⟨(R u121 Z2119 121),Z7061,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3341⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5125 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1224 120),(R Z5990 u28 28),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z7310 u28 28),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3613⟩,⟨⟨(R u76 Z479 76),(R (R Z5322 u26 26) u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1547 u90 90),(R (R (R Z6549 u28 28) u40 40) u104 104),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2665,Z7567,Z2665,Z2665⟩,Z3868⟩,⟨⟨(R u7 Z719 7),Z5429,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1759 u102 102),(R (R Z6864 u40 40) u104 104),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7777 u40 40) u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4706,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1102 u30 30),Z5691,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2185,(R (R Z7123 u40 40) u104 104),Z2185,Z2185⟩,Z3390⟩,⟨⟨(R u7 Z314 7),(R Z5176 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1358,(R Z6130 u28 28),Z1358,Z1358⟩,⟨(R u109 Z2443 109),(R (R (R Z7418 u40 40) u80 80) u104 104),(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3677⟩,⟨⟨(R u76 Z580 76),(R (R Z5345 u26 26) u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1594,Z6719,Z1594,Z1594⟩,⟨Z2744,(R (R Z7600 u40 40) u104 104),Z2744,Z2744⟩,Z3899⟩,⟨⟨Z811,Z5493,Z811,Z811⟩,⟨Z1791,(R (R Z6912 u40 40) u104 104),Z1791,Z1791⟩,⟨(R u121 Z3045 121),(R (R Z7845 u40 40) u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4295 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4947 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1126,Z5777,Z1126,Z1126⟩,⟨Z2245,(R Z7199 u80 80),Z2245,Z2245⟩,Z3469⟩,⟨⟨(R u71 Z333 71),(R Z5226 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1390,(R Z6294 u80 80),Z1390,Z1390⟩,⟨(R u57 Z2512 57),(R Z7491 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3775⟩,⟨⟨(R u109 Z629 109),(R (R Z5376 u26 26) u90 90),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1633,(R Z6781 u80 80),Z1633,Z1633⟩,⟨(R u120 Z2856 120),Z7659,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z4100⟩,⟨⟨(R Z885 u26 26),(R Z5528 u117 117),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u116 Z1854 116),(R Z6942 u80 80),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u62 (R u57 Z3131 57) 62),(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5816 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u76 Z2288 76),(R (R Z7267 u40 40) u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3531⟩,⟨⟨(R u65 Z415 65),Z5296,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1481,(R Z6410 u28 28),Z1481,Z1481⟩,⟨(R u116 Z2599 116),(R Z7522 u28 28),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3823⟩,⟨⟨Z684,(R (R Z5403 u26 26) u90 90),Z684,Z684⟩,⟨(R u65 Z1695 65),Z6817,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2945 57),(R Z7734 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4162 u84 84)⟩,⟨⟨Z958,Z5579,Z958,Z958⟩,⟨(R u7 Z1992 7),(R (R Z7004 u40 40) u104 104),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3254,Z4488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4616 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1072 u117 117),Z5646,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2151,(R Z7070 u80 80),Z2151,Z2151⟩,Z3355⟩,⟨⟨(R u38 Z263 38),(R (R Z5148 u84 84) u107 107),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u57 Z1248 57),Z6014,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2390 126),(R Z7333 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3618⟩,⟨⟨Z509,(R (R Z5327 u26 26) u90 90),Z509,Z509⟩,⟨Z1560,(R (R Z6582 u40 40) u104 104),Z1560,Z1560⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7578 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3876⟩,⟨⟨(R u71 Z742 71),Z5436,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1763 u102 102),(R (R Z6874 u40 40) u104 104),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7788 u40 40) u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4260 u26 26) u90 90)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4905 u26 26) u84 84) u90 90),Z35,Z35⟩,⟨Z1108,(R Z5703 u117 117),Z1108,Z1108⟩,⟨Z2194,Z7149,Z2194,Z2194⟩,Z3418⟩,⟨⟨(R u71 Z320 71),(R (R Z5189 u84 84) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1365 u28 28),Z6154,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R (R Z7448 u28 28) u40 40) u80 80) u104 104),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3712⟩,⟨⟨(R u76 Z587 76),(R (R Z5350 u26 26) u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1600,Z6735,Z1600,Z1600⟩,⟨(R u62 Z2781 62),Z7614,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3923⟩,⟨⟨(R u65 Z840 65),Z5501,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1816 u107 107),Z6921,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u121 Z3057 121),(R (R (R Z4300 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4956,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),(R Z5784 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2253,(R Z7217 u28 28),Z2253,Z2253⟩,Z3495⟩,⟨⟨(R u7 Z337 7),Z5234,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u76 Z1426 76),(R (R (R Z6330 u40 40) u80 80) u104 104),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u121 Z2542 121),Z7501,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3782⟩,⟨⟨(R u109 Z644 109),(R (R Z5381 u26 26) u90 90),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R Z1654 u128 128),Z6794,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R (R (R Z7692 u28 28) u40 40) u104 104),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,Z4116⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5549,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u116 Z1864 116),Z6952,(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u126 Z3205 126),Z4374⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u71 Z1172 71),Z5855,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u109 Z2325 109),(R (R Z7283 u40 40) u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3550⟩,⟨⟨(R u65 Z424 65),Z5305,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1490,(R (R Z6474 u40 40) u104 104),Z1490,Z1490⟩,⟨Z2625,(R (R (R Z7526 u28 28) u40 40) u104 104),Z2625,Z2625⟩,Z3833⟩,⟨⟨Z696,(R (R (R Z5408 u26 26) u90 90) u117 117),Z696,Z696⟩,⟨(R u65 Z1703 65),(R Z6829 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2949 121),(R (R (R Z7743 u28 28) u40 40) u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R Z968 u84 84),Z5586,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1997 7),Z7018,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3258 u125 125) u128 128),Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4666,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,Z5665,Z1076,Z1076⟩,⟨(R Z2162 u46 46),(R (R (R Z7077 u40 40) u80 80) u104 104),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3375⟩,⟨⟨Z284,(R (R Z5153 u84 84) u117 117),Z284,Z284⟩,⟨(R u121 Z1276 121),Z6073,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2407,(R (R Z7378 u40 40) u104 104),Z2407,Z2407⟩,Z3645⟩,⟨⟨(R Z518 u12 12),(R (R Z5334 u26 26) u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1578,Z6614,Z1578,Z1578⟩,⟨(R u116 Z2706 116),Z7584,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3880⟩,⟨⟨(R u71 Z749 71),Z5452,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1767,Z6880,Z1767,Z1767⟩,⟨(R u57 Z3021 57),Z7799,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4274 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4921 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1115,(R (R Z5757 u107 107) u117 117),Z1115,Z1115⟩,⟨Z2204,(R (R Z7164 u40 40) u104 104),Z2204,Z2204⟩,Z3427⟩,⟨⟨(R u71 Z325 71),(R (R Z5198 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1372,(R (R Z6214 u40 40) u104 104),Z1372,Z1372⟩,⟨Z2481,(R (R (R Z7469 u40 40) u80 80) u104 104),Z2481,Z2481⟩,Z3722⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5356 u26 26) u90 90),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1604,Z6752,Z1604,Z1604⟩,⟨(R u126 (R u120 Z2809 120) 126),Z7627,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z4054⟩,⟨⟨(R u65 Z849 65),Z5511,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,(R (R Z6927 u40 40) u104 104),Z1822,Z1822⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4310 u26 26) u90 90)⟩⟩,⟨⟨⟨Z87,(R Z5017 u117 117),Z87,Z87⟩,⟨(R u7 Z1143 7),(R Z5800 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2279,(R Z7228 u28 28),Z2279,Z2279⟩,Z3512⟩,⟨⟨(R u71 Z361 71),(R Z5254 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6362 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2581 u52 52),Z7506,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3787⟩,⟨⟨Z654,(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),Z654,Z654⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z6801 u40 40) u104 104),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z7705,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,(R (R (R Z4128 u26 26) u84 84) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5558 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u38 Z1877 38),(R Z6972 u28 28),(R u38 Z1877 38),(R u38 Z1877 38)⟩,(R u126 Z3209 126),Z4450⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1182,Z5868,Z1182,Z1182⟩,⟨(R u109 Z2332 109),(R Z7295 u80 80),(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3577⟩,⟨⟨(R u65 Z431 65),Z5312,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1498 u125 125),Z6506,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2637 u52 52),(R (R Z7541 u40 40) u104 104),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3858⟩,⟨⟨(R Z702 u80 80),(R (R (R Z5414 u26 26) u90 90) u117 117),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u38 Z1713 38),(R Z6840 u28 28),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R u121 Z2955 121),(R Z7751 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4190 u26 26) u90 90)⟩,⟨⟨Z976,Z5596,Z976,Z976⟩,⟨(R u71 Z2021 71),(R (R Z7030 u40 40) u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3317,Z4562⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4686,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1088,(R Z5673 u107 107),Z1088,Z1088⟩,⟨Z2173,(R (R Z7090 u40 40) u104 104),Z2173,Z2173⟩,Z3384⟩,⟨⟨Z294,(R (R Z5159 u84 84) u107 107),Z294,Z294⟩,⟨(R Z1282 u90 90),Z6114,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u109 Z2431 109),(R Z7399 u80 80),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3656⟩,⟨⟨(R Z545 u107 107),(R (R Z5339 u26 26) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1586,(R (R Z6678 u40 40) u104 104),Z1586,Z1586⟩,⟨Z2735,(R Z7590 u28 28),Z2735,Z2735⟩,Z3884⟩,⟨⟨Z774,Z5472,Z774,Z774⟩,⟨Z1773,Z6892,Z1773,Z1773⟩,⟨(R u57 Z3031 57),(R (R Z7823 u40 40) u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4291 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4942 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1121,(R Z5770 u117 117),Z1121,Z1121⟩,⟨Z2214,Z7179,Z2214,Z2214⟩,Z3447⟩,⟨⟨(R u71 Z329 71),(R (R Z5203 u26 26) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1376,(R Z6254 u28 28),Z1376,Z1376⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z7480 u40 40) u80 80) u104 104),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3760⟩,⟨⟨Z599,(R (R Z5361 u26 26) u90 90),Z599,Z599⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6767,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2836,(R Z7646 u28 28),Z2836,Z2836⟩,Z4084⟩,⟨⟨(R u65 Z856 65),Z5516,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1842 u52 52),(R (R Z6936 u28 28) u80 80),(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u116 Z3117 116),(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5043 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5806 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u76 Z2284 76),(R (R (R Z7252 u28 28) u40 40) u104 104),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3521⟩,⟨⟨Z387,Z5275,Z387,Z387⟩,⟨(R Z1470 u30 30),(R (R Z6382 u40 40) u104 104),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2586 u52 52),(R Z7512 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3803⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5398 u26 26) u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1675 1),Z6811,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2940 57),Z7714,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4138 u84 84)⟩,⟨⟨Z926,Z5571,Z926,Z926⟩,⟨(R (R u38 Z1949 38) u46 46),(R (R Z6987 u40 40) u104 104),(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,(R Z3232 u64 64),Z4474⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5106 u84 84) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1207 u56 56),Z5974,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R u109 Z2344 109) u125 125),(R (R (R Z7302 u40 40) u80 80) u104 104),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3593⟩,⟨⟨(R Z462 u12 12),(R (R Z5317 u26 26) u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 Z1536 126),(R Z6538 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u116 Z2645 116),(R (R Z7558 u40 40) u104 104),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3862⟩,⟨⟨(R u7 Z710 7),(R Z5422 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u38 Z1729 38),(R Z6845 u28 28),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u121 Z2962 121),(R (R (R Z7760 u28 28) u40 40) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4208⟩,⟨⟨Z1023,(R Z5618 u107 107),Z1023,Z1023⟩,⟨(R u57 Z2086 57),Z7055,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3324,(R Z4576 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4602 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1051,(R Z5639 u117 117),Z1051,Z1051⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z7063 u40 40) u104 104),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,Z3351⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5128 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1228 120),Z5998,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R (R Z7315 u40 40) u104 104),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3614⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1553,(R (R (R Z6550 u28 28) u40 40) u104 104),Z1553,Z1553⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7570,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3873⟩,⟨⟨(R u7 Z722 7),Z5431,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1760 u102 102),Z6865,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7778,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4716 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1103,(R Z5694 u117 117),Z1103,Z1103⟩,⟨Z2186,(R (R (R Z7132 u28 28) u40 40) u104 104),Z2186,Z2186⟩,Z3412⟩,⟨⟨(R u7 Z317 7),(R Z5181 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1361,Z6134,Z1361,Z1361⟩,⟨(R Z2452 u107 107),(R (R Z7424 u28 28) u80 80),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3707⟩,⟨⟨(R u76 Z581 76),(R (R Z5346 u26 26) u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1595,Z6720,Z1595,Z1595⟩,⟨Z2772,Z7601,Z2772,Z2772⟩,(R Z3903 u84 84)⟩,⟨⟨(R u1 Z814 1),Z5494,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u107 107),Z6918,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u121 Z3046 121),(R (R (R Z4297 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4948 u26 26) u90 90) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1127,Z5778,Z1127,Z1127⟩,⟨Z2247,Z7203,Z2247,Z2247⟩,Z3471⟩,⟨⟨Z334,Z5228,Z334,Z334⟩,⟨Z1391,(R (R Z6310 u28 28) u80 80),Z1391,Z1391⟩,⟨(R u57 Z2518 57),Z7494,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3776⟩,⟨⟨(R u109 Z632 109),(R (R Z5377 u26 26) u90 90),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1634,(R Z6782 u80 80),Z1634,Z1634⟩,⟨(R u120 Z2859 120),(R (R Z7668 u40 40) u104 104),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z4104⟩,⟨⟨Z887,Z5530,Z887,Z887⟩,⟨(R u116 Z1858 116),Z6946,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u62 Z3181 62),Z4362⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5839 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2289 u107 107),(R (R Z7273 u40 40) u104 104),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3534⟩,⟨⟨(R u65 Z418 65),(R Z5299 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1484,(R (R Z6430 u40 40) u104 104),Z1484,Z1484⟩,⟨(R u116 Z2602 116),(R Z7523 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3824⟩,⟨⟨Z685,(R (R (R Z5404 u26 26) u90 90) u117 117),Z685,Z685⟩,⟨(R u65 Z1698 65),Z6818,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2946 57),(R (R (R Z7736 u28 28) u40 40) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4166 u84 84)⟩,⟨⟨(R Z964 u84 84),Z5580,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1993 7),(R (R Z7011 u40 40) u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3255,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4618 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1073 u117 117),(R Z5649 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z2157 u46 46),(R (R Z7072 u28 28) u80 80),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3357⟩,⟨⟨(R u38 Z266 38),(R Z5150 u84 84),(R u38 Z266 38),(R u38 Z266 38)⟩,⟨(R u57 Z1250 57),(R Z6041 u80 80),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 Z2393 126),(R (R Z7338 u40 40) u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3619⟩,⟨⟨(R Z514 u12 12),(R (R Z5328 u26 26) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1564,(R (R Z6609 u40 40) u104 104),Z1564,Z1564⟩,⟨(R u116 Z2700 116),Z7581,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3877⟩,⟨⟨(R u71 Z745 71),Z5437,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1764 u102 102),(R (R Z6875 u40 40) u104 104),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z3018,Z7791,Z3018,Z3018⟩,(R (R Z4262 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4911 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1110,Z5707,Z1110,Z1110⟩,⟨Z2196,(R (R Z7153 u40 40) u104 104),Z2196,Z2196⟩,Z3422⟩,⟨⟨(R u71 Z321 71),(R (R Z5193 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1366 u28 28),(R Z6174 u80 80),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R (R Z7456 u40 40) u80 80) u104 104),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3713⟩,⟨⟨(R u76 Z588 76),(R (R Z5351 u26 26) u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1601,Z6737,Z1601,Z1601⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7615,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3955⟩,⟨⟨(R u65 Z843 65),Z5502,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1817 u107 107),(R Z6922 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u121 Z3059 121),(R (R Z4306 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4957 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),Z5788,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2254,(R (R Z7222 u40 40) u104 104),Z2254,Z2254⟩,Z3498⟩,⟨⟨(R u7 Z339 7),Z5241,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1427,(R Z6334 u80 80),Z1427,Z1427⟩,⟨(R u121 Z2548 121),(R Z7502 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3783⟩,⟨⟨Z646,(R (R (R Z5383 u26 26) u90 90) u107 107),Z646,Z646⟩,⟨(R (R Z1655 u80 80) u128 128),Z6795,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u120 Z2908 120),Z7698,(R u120 Z2908 120),(R u120 Z2908 120)⟩,Z4120⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5550,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1866 u104 104),(R (R Z6954 u40 40) u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u126 Z3206 126),Z4400⟩⟩,⟨⟨⟨Z164,(R (R (R Z5081 u26 26) u84 84) u90 90),Z164,Z164⟩,⟨(R u71 Z1174 71),(R Z5858 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u109 Z2326 109),(R (R Z7284 u40 40) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3572⟩,⟨⟨(R u65 Z427 65),Z5306,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1495 u125 125),Z6478,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2632,(R Z7527 u28 28),Z2632,Z2632⟩,Z3835⟩,⟨⟨(R Z699 u80 80),(R (R Z5410 u26 26) u90 90),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u65 Z1704 65),Z6832,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2951 121),(R Z7747 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4182 u84 84)⟩,⟨⟨Z969,(R Z5589 u107 107),Z969,Z969⟩,⟨(R u71 Z2016 71),Z7026,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3259 u125 125) u128 128),Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4674,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1077,Z5666,Z1077,Z1077⟩,⟨Z2164,(R Z7078 u80 80),Z2164,Z2164⟩,Z3376⟩,⟨⟨Z285,(R Z5155 u84 84),Z285,Z285⟩,⟨(R u121 Z1277 121),(R (R Z6082 u40 40) u104 104),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2411,(R (R Z7388 u40 40) u104 104),Z2411,Z2411⟩,Z3647⟩,⟨⟨Z519,(R (R Z5335 u26 26) u90 90),Z519,Z519⟩,⟨Z1579,(R (R Z6634 u40 40) u104 104),Z1579,Z1579⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7587,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3881⟩,⟨⟨(R u71 Z751 71),Z5453,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1768,Z6888,Z1768,Z1768⟩,⟨(R u57 Z3022 57),(R (R Z7808 u40 40) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R (R Z4278 u26 26) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4937 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1116,(R Z5759 u107 107),Z1116,Z1116⟩,⟨Z2207,Z7167,Z2207,Z2207⟩,Z3428⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1373,Z6218,Z1373,Z1373⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z7470 u80 80),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3756⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z5357 u26 26) u90 90),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1605,Z6757,Z1605,Z1605⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7629,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R (R Z4058 u26 26) u90 90)⟩,⟨⟨(R u65 Z851 65),(R Z5512 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1827,Z6928,Z1827,Z1827⟩,(R (R Z3094 u28 28) u64 64),Z4316⟩⟩,⟨⟨⟨Z88,Z5019,Z88,Z88⟩,⟨(R u7 Z1145 7),(R Z5801 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2280,(R (R Z7243 u40 40) u104 104),Z2280,Z2280⟩,Z3515⟩,⟨⟨(R u71 Z363 71),Z5256,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1447,(R Z6363 u28 28),Z1447,Z1447⟩,⟨(R Z2582 u52 52),(R (R Z7507 u40 40) u104 104),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3789⟩,⟨⟨Z657,(R (R (R Z5388 u26 26) u90 90) u107 107),Z657,Z657⟩,⟨(R u1 Z1663 1),Z6802,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2937 57),Z7706,(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R Z4130 u84 84)⟩,⟨⟨Z919,Z5567,Z919,Z919⟩,⟨(R (R Z1920 u102 102) u117 117),Z6974,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z4454 u117 117)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5086 u26 26) u84 84) u90 90),Z194,Z194⟩,⟨Z1193,(R Z5871 u117 117),Z1193,Z1193⟩,⟨(R u109 Z2334 109),(R (R Z7297 u28 28) u80 80),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3579⟩,⟨⟨Z436,(R (R Z5313 u26 26) u90 90),Z436,Z436⟩,⟨(R Z1499 u125 125),(R (R Z6514 u40 40) u104 104),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2638 u52 52),(R (R Z7547 u40 40) u104 104),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3859⟩,⟨⟨Z703,(R (R Z5417 u26 26) u90 90),Z703,Z703⟩,⟨(R u38 Z1723 38),(R Z6841 u28 28),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u121 Z2956 121),(R Z7753 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4192 u26 26) u90 90)⟩,⟨⟨Z982,Z5597,Z982,Z982⟩,⟨(R u71 Z2022 71),Z7031,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3319,Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4688,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,(R Z5675 u107 107),Z1095,Z1095⟩,⟨Z2177,Z7096,Z2177,Z2177⟩,Z3385⟩,⟨⟨(R Z295 u102 102),(R (R (R Z5161 u84 84) u107 107) u117 117),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1341,Z6118,Z1341,Z1341⟩,⟨Z2435,(R Z7400 u80 80),Z2435,Z2435⟩,Z3658⟩,⟨⟨(R u76 Z574 76),(R (R Z5340 u26 26) u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1588,(R (R Z6686 u40 40) u104 104),Z1588,Z1588⟩,⟨Z2740,(R (R (R Z7592 u28 28) u40 40) u104 104),Z2740,Z2740⟩,Z3885⟩,⟨⟨(R Z779 u12 12),(R Z5479 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1779,Z6894,Z1779,Z1779⟩,⟨(R u57 Z3032 57),(R (R Z7824 u40 40) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4292 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4943 u26 26) u90 90) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1123,Z5772,Z1123,Z1123⟩,⟨Z2242,(R (R Z7183 u40 40) u104 104),Z2242,Z2242⟩,Z3452⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1379,Z6262,Z1379,Z1379⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z7483 u80 80),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,Z3762⟩,⟨⟨Z620,(R (R Z5362 u26 26) u90 90),Z620,Z620⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z6774 u40 40) u104 104),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2842,(R (R (R Z7647 u28 28) u40 40) u104 104),Z2842,Z2842⟩,(R Z4088 u107 107)⟩,⟨⟨Z859,Z5519,Z859,Z859⟩,⟨(R u116 Z1847 116),(R Z6937 u80 80),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R Z3120 u128 128),(R Z4336 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5056,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5809 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2285,(R Z7253 u28 28),Z2285,Z2285⟩,Z3524⟩,⟨⟨(R u1 Z389 1),(R Z5279 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1471 u30 30),Z6386,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u116 Z2589 116),Z7515,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3805⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5399 u26 26) u90 90) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),(R (R Z6813 u40 40) u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2941 57),(R (R Z7723 u40 40) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4142 u84 84)⟩,⟨⟨Z928,(R Z5573 u117 117),Z928,Z928⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),Z6988,(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,(R Z3233 u64 64),(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5111 u84 84) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1212 120),Z5978,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z7303 u80 80),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3594⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5318 u26 26) u90 90) u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u126 Z1541 126),(R Z6541 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u116 Z2646 116),(R (R Z7560 u40 40) u104 104),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3863⟩,⟨⟨(R u7 Z713 7),Z5424,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1746,(R Z6847 u28 28),Z1746,Z1746⟩,⟨(R u121 Z2963 121),(R Z7763 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4216⟩,⟨⟨Z1032,(R Z5623 u107 107),Z1032,Z1032⟩,⟨(R u57 Z2099 57),Z7056,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3326,Z4582⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24003 ok24003)
