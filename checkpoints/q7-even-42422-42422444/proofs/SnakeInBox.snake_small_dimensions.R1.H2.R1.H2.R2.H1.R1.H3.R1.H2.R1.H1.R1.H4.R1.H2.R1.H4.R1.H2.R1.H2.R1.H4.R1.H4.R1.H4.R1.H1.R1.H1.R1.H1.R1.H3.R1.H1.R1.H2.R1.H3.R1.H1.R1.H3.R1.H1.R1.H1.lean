import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s32869 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126452897726522) (lf 155653) (lf 155653)) (node (lf 127005875364007) (lf 8486367059599694495788) (lf 127005875364007) (lf 127005875364007)) (node (lf 14832738501) (lf 123153758814280) (lf 14832738501) (lf 14832738501)) (node (lf 8523800663) (lf 882787994900283400) (lf 8523800663) (lf 8523800663))) (node (node (lf 1269899) (lf 85770363109404) (lf 1269899) (lf 1269899)) (node (lf 16040452263) (lf 112156226453556) (lf 16040452263) (lf 16040452263)) (node (lf 8191327264458147414166) (lf 134700106678280) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195163) (lf 5682263784414951669772) (lf 3195163) (lf 3195163))) (node (node (lf 46732801187861) (lf 864785690750451752) (lf 46732801187861) (lf 46732801187861)) (node (lf 16644513974) (lf 8265006136212335362102) (lf 16644513974) (lf 16644513974)) (node (lf 15034212510) (lf 1103489670912180246) (lf 15034212510) (lf 15034212510)) (node (lf 3490125) (lf 7305793440084505690132) (lf 3490125) (lf 3490125))) (node (node (lf 2214846491) (lf 116554273030184) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 117654858416186) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630363545428901930) (lf 1130507971886301232) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3473791) (lf 828759099465662500) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1204359) (lf 1026932871938015243) (lf 1204359) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 100059450884148) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15034056848) (lf 963886875604074580) (lf 15034056848) (lf 15034056848)) (node (lf 16712130777) (lf 792723697592205320) (lf 16712130777) (lf 16712130777))) (node (node (lf 7527046286980976582794) (lf 85767947239452) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 91882494649641645491191824) (lf 116556688949300) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332287332425) (lf 138001863180296) (lf 53332287332425) (lf 53332287332425)) (node (lf 3457321) (lf 6493929530858903093260) (lf 3457321) (lf 3457321))) (node (node (lf 118209782210711) (lf 112155286732840) (lf 118209782210711) (lf 118209782210711)) (node (lf 368669) (lf 963870381855916086) (lf 368669) (lf 368669)) (node (lf 15504023779) (lf 1130514567479771162) (lf 15504023779) (lf 15504023779)) (node (lf 3375457) (lf 6494019608349008805910) (lf 3375457) (lf 3375457))) (node (node (lf 999903581552459926) (lf 1035953265466703912) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1026937276964839556) (lf 123153758814266) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61030076833871) (lf 1130522266477199422) (lf 61030076833871) (lf 61030076833871)) (node (lf 3892641803) (lf 882806693175001126) (lf 3892641803) (lf 3892641803)))) (node (node (node (lf 2483134469) (lf 85765799608348) (lf 2483134469) (lf 2483134469)) (node (lf 11068262641749675245580) (lf 6040272948) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12544182333624451366932) (lf 117656200626262) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3252619) (lf 999892582073188360) (lf 3252619) (lf 3252619))) (node (node (lf 1433735) (lf 85767947354140) (lf 1433735) (lf 1433735)) (node (lf 3557187605) (lf 1026943867054456884) (lf 3557187605) (lf 3557187605)) (node (lf 136354006221012) (lf 1130496974353940492) (lf 136354006221012) (lf 136354006221012)) (node (lf 3522869) (lf 7969669061156398088212) (lf 3522869) (lf 3522869))) (node (node (lf 1261056276323024916) (lf 1035927976698888232) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 105565935550638) (lf 1035933474257109050) (lf 105565935550638) (lf 105565935550638)) (node (lf 15906676933) (lf 1130494776941264932) (lf 15906676933) (lf 15906676933)) (node (lf 3391851) (lf 738675003700281370) (lf 3391851) (lf 3391851))) (node (node (lf 11476967587) (lf 963864884029063212) (lf 11476967587) (lf 11476967587)) (node (lf 48933166948361) (lf 8412724209487914467392) (lf 48933166948361) (lf 48933166948361)) (node (lf 974947) (lf 1130525566756962392) (lf 974947) (lf 974947)) (node (lf 9060286516) (lf 972878686393663536) (lf 9060286516) (lf 9060286516)))) (node (node (node (lf 1368199) (lf 8412490002516081475612) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 105560632983604) (lf 4228259887) (lf 4228259887)) (node (lf 1761367) (lf 126451354222682) (lf 1761367) (lf 1761367)) (node (lf 3260685) (lf 972881979022753800) (lf 3260685) (lf 3260685))) (node (node (lf 1812127763) (lf 1026906483659063324) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091735) (lf 8456634420) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825498701915) (lf 1130507970007253012) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211591) (lf 828752501322055700) (lf 3211591) (lf 3211591))) (node (node (lf 86871888846986) (lf 1008911876090232872) (lf 86871888846986) (lf 86871888846986)) (node (lf 5033730115) (lf 954875276826345530) (lf 5033730115) (lf 5033730115)) (node (lf 16040911015) (lf 1103490771497566246) (lf 16040911015) (lf 16040911015)) (node (lf 3391859) (lf 107764488110112) (lf 3391859) (lf 3391859))) (node (node (lf 125905692565667) (lf 864785690750566444) (lf 125905692565667) (lf 125905692565667)) (node (lf 112163810721930) (lf 116555346772040) (lf 112163810721930) (lf 112163810721930)) (node (lf 2056419) (lf 81366008102920) (lf 2056419) (lf 2056419)) (node (lf 8456142855) (lf 999907981276201030) (lf 8456142855) (lf 8456142855))))) (node (node (node (node (lf 155659) (lf 7114014731) (lf 155659) (lf 155659)) (node (lf 1035927981531652230) (lf 7896161321232462676012) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15906480269) (lf 7517061192) (lf 15906480269) (lf 15906480269)) (node (lf 7986667575) (lf 84664543035400) (lf 7986667575) (lf 7986667575))) (node (node (lf 42334217805837) (lf 7896026204447548293148) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416622121) (lf 112157300195380) (lf 35737416622121) (lf 35737416622121)) (node (lf 9076798001593970114710) (lf 137999044263944) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277089) (lf 6272559594774731063308) (lf 3277089) (lf 3277089))) (node (node (lf 954848892909928580) (lf 94564040146984) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4228341787) (lf 864791192469504054) (lf 4228341787) (lf 4228341787)) (node (lf 53332690018337) (lf 1130522263792844822) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473749) (lf 8191327227616722354196) (lf 3473749) (lf 3473749))) (node (node (lf 2080595991) (lf 116555346772008) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 123151745499194) (lf 117111747289283) (lf 117111747289283)) (node (lf 15906676909) (lf 1130522265537675312) (lf 15906676909) (lf 15906676909)) (node (lf 85765799510027) (lf 891813892295540772) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 1335435) (lf 1035945568885194763) (lf 1335435) (lf 1335435)) (node (lf 96218878664867) (lf 963870381587218484) (lf 96218878664867) (lf 96218878664867)) (node (lf 5839167571) (lf 1008922871877861460) (lf 5839167571) (lf 5839167571)) (node (lf 2056429) (lf 972867685371379720) (lf 2056429) (lf 2056429))) (node (node (lf 253963) (lf 85769423634460) (lf 253963) (lf 253963)) (node (lf 864788446912544912) (lf 1035945568885194804) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5973385289) (lf 134704670638088) (lf 5973385289) (lf 5973385289)) (node (lf 3244331) (lf 7969687071156861091852) (lf 3244331) (lf 3244331))) (node (node (lf 963870386419851398) (lf 123151745187880) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 69823350956091) (lf 100064014581814) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007331) (lf 137999715434528) (lf 15504007331) (lf 15504007331)) (node (lf 3514795) (lf 882806692101259286) (lf 3514795) (lf 3514795))) (node (node (lf 4362346513) (lf 125352782102568) (lf 4362346513) (lf 4362346513)) (node (lf 98530627489893313900199942) (lf 126452293746746) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110620845065368920025317422) (lf 1103500669115629636) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 94561490010123) (lf 999900283486847014) (lf 94561490010123) (lf 94561490010123)))) (node (node (node (lf 10000375941) (lf 1008892084880736284) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125901) (lf 7114014772) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311307530389) (lf 1008923971792142422) (lf 119311307530389) (lf 119311307530389)) (node (lf 3350935) (lf 882802288551657480) (lf 3350935) (lf 3350935))) (node (node (lf 1140957193) (lf 954848888949997596) (lf 1140957193) (lf 1140957193)) (node (lf 34638307680295) (lf 123153758814260) (lf 34638307680295) (lf 34638307680295)) (node (lf 1558297154224275530) (lf 1130512367516958732) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522871) (lf 828747003763834900) (lf 3522871) (lf 3522871))) (node (node (lf 50029859676187) (lf 4832313384) (lf 50029859676187) (lf 50029859676187)) (node (lf 1581121) (lf 105561572507706) (lf 1581121) (lf 1581121)) (node (lf 9003074083391570215076) (lf 1130507971080994852) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3539307) (lf 828753601236353050) (lf 3539307) (lf 3539307))) (node (node (lf 12013854883) (lf 1035922479140732972) (lf 12013854883) (lf 12013854883)) (node (lf 1477229061188648968) (lf 1026926275673751616) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 811059) (lf 693631310173929480) (lf 811059) (lf 811059)) (node (lf 116557561364532) (lf 8781623053369664536624) (lf 116557561364532) (lf 116557561364532)))) (node (node (node (lf 4899020805) (lf 85765799706652) (lf 4899020805) (lf 4899020805)) (node (lf 7449468971) (lf 116553870278708) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 8486529217773582450784) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211535) (lf 972885277557686280) (lf 3211535) (lf 3211535))) (node (node (lf 12013707411) (lf 8412724189696705167388) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841239) (lf 954863182198292534) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909938767) (lf 1103503964429336596) (lf 52232909938767) (lf 52232909938767)) (node (lf 3408201) (lf 828753600833699860) (lf 3408201) (lf 3408201))) (node (node (lf 18143888236565) (lf 105560632983592) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 112157300195386) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941351) (lf 1130525563401519142) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408249) (lf 122058139484192) (lf 3408249) (lf 3408249))) (node (node (lf 1026915284114751620) (lf 94564040261676) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679437) (lf 117653784674376) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 101165002031112) (lf 1859763) (lf 1859763)) (node (lf 864791188308672523) (lf 1071978769453793374) (lf 864791188308672523) (lf 864791188308672523))))) (node (node (node (node (lf 548883) (lf 136347495383051) (lf 548883) (lf 548883)) (node (lf 26940786663433) (lf 1035922479141044268) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 954875278705459276) (lf 5302214727) (lf 5302214727)) (node (lf 16577781975) (lf 96760244731912) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321394720901) (lf 8486322014807327686684) (lf 86321394720901) (lf 86321394720901)) (node (lf 62125695672361) (lf 963886874261880884) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526426882133) (lf 134701314785288) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162407) (lf 7231790286609372577804) (lf 3162407) (lf 3162407))) (node (node (lf 116558702747780) (lf 94565113888808) (lf 116558702747780) (lf 116558702747780)) (node (lf 483381) (lf 7896125297933001785398) (lf 483381) (lf 483381)) (node (lf 193520556769312) (lf 1130493676758532122) (lf 193520556769312) (lf 193520556769312)) (node (lf 3424599) (lf 891795194289324054) (lf 3424599) (lf 3424599))) (node (node (lf 6375596055) (lf 1026938369496236072) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289221) (lf 7516930106) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856929895) (lf 138001998348358) (lf 62129856929895) (lf 62129856929895)) (node (lf 954848892238331932) (lf 7969903257133114802212) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 1597603) (lf 9329164378) (lf 1597603) (lf 1597603)) (node (lf 95668988559498) (lf 1035927976698888244) (lf 95668988559498) (lf 95668988559498)) (node (lf 14430150867) (lf 1035944470044786772) (lf 14430150867) (lf 14430150867)) (node (lf 69826438225983) (lf 891803990382395400) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 81605370723245044590002182) (lf 7822284264148849655836) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105564995944592) (lf 117656200593460) (lf 105564995944592) (lf 105564995944592)) (node (lf 8120967257) (lf 138004682096648) (lf 8120967257) (lf 8120967257)) (node (lf 3522861) (lf 828753600296828940) (lf 3522861) (lf 3522861))) (node (node (lf 5972877333) (lf 7516618792) (lf 5972877333) (lf 5972877333)) (node (lf 69823216672799) (lf 100064014762038) (lf 69823216672799) (lf 69823216672799)) (node (lf 195719848542276) (lf 16845832224) (lf 195719848542276) (lf 195719848542276)) (node (lf 3457381) (lf 1071957876451164182) (lf 3457381) (lf 3457381))) (node (node (lf 1335331) (lf 7517061160) (lf 1335331) (lf 1335331)) (node (lf 127008023044291) (lf 136347495825466) (lf 127008023044291) (lf 127008023044291)) (node (lf 16040902830) (lf 1130514570432561222) (lf 16040902830) (lf 16040902830)) (node (lf 918828887084204043) (lf 7969885243834116915238) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 13221666949) (lf 774704901304713244) (lf 13221666949) (lf 13221666949)) (node (lf 792728653582860428) (lf 105557948629044) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121510599237781) (lf 1035945569153761366) (lf 121510599237781) (lf 121510599237781)) (node (lf 3547567) (lf 1071953475719790600) (lf 3547567) (lf 3547567))) (node (node (lf 3288473609) (lf 954848890426392604) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578662) (lf 125352782102580) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305037) (lf 1130485979774369812) (lf 15101305037) (lf 15101305037)) (node (lf 3277119) (lf 101165002129428) (lf 3277119) (lf 3277119))) (node (node (lf 50031738740763) (lf 123151745237032) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691389105) (lf 6040387642) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400242012121219142) (lf 1130525563267301412) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3375473) (lf 792723697592205344) (lf 3375473) (lf 3375473))) (node (node (lf 8338730055520019054755) (lf 94566456131628) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829040083011) (lf 105560633327680) (lf 58829040083011) (lf 58829040083011)) (node (lf 2056437) (lf 792710503452475400) (lf 2056437) (lf 2056437)) (node (lf 126450682724363) (lf 1071961177267748926) (lf 126450682724363) (lf 126450682724363)))) (node (node (node (lf 4899282953) (lf 963856087936040988) (lf 4899282953) (lf 4899282953)) (node (lf 11879702699) (lf 125351037042740) (lf 11879702699) (lf 11879702699)) (node (lf 122610110881943) (lf 1035951068054077536) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326223) (lf 972886377069330440) (lf 3326223) (lf 3326223))) (node (node (lf 14161207443) (lf 1026906485403975708) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 1035927976698921014) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825364418639) (lf 1130488178931875862) (lf 69825364418639) (lf 69825364418639)) (node (lf 3162443) (lf 6494019607249497178132) (lf 3162443) (lf 3162443))) (node (node (lf 18143888187405) (lf 125351037042728) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 1008922871206674490) (lf 14161600707) (lf 14161600707)) (node (lf 16644882660) (lf 1130507971483648042) (lf 16644882660) (lf 16644882660)) (node (lf 3506553) (lf 999906875724562464) (lf 3506553) (lf 3506553))) (node (node (lf 1368103) (lf 94565114003500) (lf 1368103) (lf 1368103)) (node (lf 1495237412451287052) (lf 117656200593480) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007269) (lf 972858889278226440) (lf 2007269) (lf 2007269)) (node (lf 112159514787898) (lf 7969903274725300846660) (lf 112159514787898) (lf 112159514787898))))) (node (node (node (node (lf 1138821) (lf 105561572507659) (lf 1138821) (lf 1138821)) (node (lf 1333091880732491784) (lf 9150611975841031946284) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7449731143) (lf 112157702963276) (lf 7449731143) (lf 7449731143)) (node (lf 206716307161176) (lf 118753161641992) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 112711552966797) (lf 864776894657544220) (lf 112711552966797) (lf 112711552966797)) (node (lf 62126769446953) (lf 1035944469373550644) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510288983) (lf 16443179016) (lf 6510288983) (lf 6510288983)) (node (lf 3309863) (lf 8191020978444014092300) (lf 3309863) (lf 3309863))) (node (node (lf 5838921751) (lf 100059182432296) (lf 5838921751) (lf 5838921751)) (node (lf 532525) (lf 954863182601158710) (lf 532525) (lf 532525)) (node (lf 123709958095064) (lf 138001058578458) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473755) (lf 828752501456273430) (lf 3473755) (lf 3473755))) (node (node (lf 14966579355) (lf 7114276904) (lf 14966579355) (lf 14966579355)) (node (lf 954875284410613892) (lf 1035951066443415610) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69826572574823) (lf 138004682702958) (lf 69826572574823) (lf 69826572574823)) (node (lf 94567060045864) (lf 8781415882289246978086) (lf 94567060045864) (lf 94567060045864)))) (node (node (node (lf 1409359877) (lf 8456585227) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 105557411708980) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134419) (lf 116556689178708) (lf 14430134419) (lf 14430134419)) (node (lf 3187075) (lf 792726996127137800) (lf 3187075) (lf 3187075))) (node (node (lf 1433745) (lf 8486367050803601473564) (lf 1433745) (lf 1433745)) (node (lf 3959873587) (lf 7114276916) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930391) (lf 1130488178260787212) (lf 136904298930391) (lf 136904298930391)) (node (lf 3309873) (lf 675621310113693716) (lf 3309873) (lf 3309873))) (node (node (lf 2214764553) (lf 864791188308672552) (lf 2214764553) (lf 2214764553)) (node (lf 96114251522628260181950494) (lf 963875879145439290) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15906676963) (lf 138002265882656) (lf 15906676963) (lf 15906676963)) (node (lf 3424615) (lf 7969885235038023893014) (lf 3424615) (lf 3424615))) (node (node (lf 2886000675) (lf 94561892728876) (lf 2886000675) (lf 2886000675)) (node (lf 1035945575395639430) (lf 954868681635692608) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 24696987758) (lf 1130534361642156102) (lf 24696987758) (lf 24696987758)) (node (lf 3892740107) (lf 7969876238833885413418) (lf 3892740107) (lf 3892740107)))) (node (node (node (lf 188423) (lf 774704902646890524) (lf 188423) (lf 188423)) (node (lf 1062946280693858444) (lf 1008911876090232884) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9003002018649834406036) (lf 1035951066443415642) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227913) (lf 111063023042568) (lf 3227913) (lf 3227913))) (node (node (lf 1450129) (lf 8265105201110486532124) (lf 1450129) (lf 1450129)) (node (lf 105015777091763) (lf 7517061172) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832738461) (lf 1130496974890811412) (lf 14832738461) (lf 14832738461)) (node (lf 3178821) (lf 999880487445200916) (lf 3178821) (lf 3178821))) (node (node (lf 85232590957989897477251082) (lf 136347495383080) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953567408) (lf 7114129466) (lf 12953567408) (lf 12953567408)) (node (lf 15504007367) (lf 134702523793446) (lf 15504007367) (lf 15504007367)) (node (lf 3482023) (lf 101166210138144) (lf 3482023) (lf 3482023))) (node (node (lf 55528894308389) (lf 8264961094718503436332) (lf 55528894308389) (lf 55528894308389)) (node (lf 99739700883462732043010058) (lf 112157702848584) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056439) (lf 972854491231649800) (lf 2056439) (lf 2056439)) (node (lf 7516618759) (lf 999906881764573252) (lf 7516618759) (lf 7516618759)))) (node (node (node (lf 221195) (lf 1035913683047710748) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 136347495497780) (lf 11745452199) (lf 11745452199)) (node (lf 118211661586583) (lf 1117015861346893920) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293463) (lf 999910174259494920) (lf 3293463) (lf 3293463))) (node (node (lf 1220629) (lf 1116978477951549468) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 864791188845625398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 105785658223678075989245982) (lf 1130496975025029142) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293515) (lf 891813891221798932) (lf 3293515) (lf 3293515))) (node (node (lf 120956816408716) (lf 112156226453544) (lf 120956816408716) (lf 120956816408716)) (node (lf 46734412161093) (lf 116556688949306) (lf 46734412161093) (lf 46734412161093)) (node (lf 2031844) (lf 1130522265135022122) (lf 2031844) (lf 2031844)) (node (lf 3359103) (lf 828753601907441700) (lf 3359103) (lf 3359103))) (node (node (lf 88859811120685952419553286) (lf 7822284272944942678060) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15906480331) (lf 1035951066443415624) (lf 15906480331) (lf 15906480331)) (node (lf 8121147495) (lf 738672804676943880) (lf 8121147495) (lf 8121147495)) (lf 9060433978))))) (node (node (node (node (node (lf 286725) (lf 126450682773515) (lf 286725) (lf 286725)) (node (lf 819750800901554310) (lf 864785693971841068) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15906480325) (lf 126450951569480) (lf 15906480325) (lf 15906480325)) (node (lf 8523800631) (lf 891795194289242120) (lf 8523800631) (lf 8523800631))) (node (node (lf 1400971) (lf 819740897981153308) (lf 1400971) (lf 1400971)) (node (lf 16040583343) (lf 1008918473160097844) (lf 16040583343) (lf 16040583343)) (node (lf 9076798002144061571222) (lf 137998641561608) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277083) (lf 666609712812425228) (lf 3277083) (lf 3277083))) (node (node (lf 117108525670547) (lf 94562832187432) (lf 117108525670547) (lf 117108525670547)) (node (lf 136352328261814) (lf 8486367065097252634678) (lf 136352328261814) (lf 136352328261814)) (node (lf 123160269340830) (lf 1130511268676403222) (lf 123160269340830) (lf 123160269340830)) (node (lf 3375445) (lf 7969876226739257507860) (lf 3375445) (lf 3375445))) (node (node (lf 2214846487) (lf 1008922871206674472) (lf 2214846487) (lf 2214846487)) (node (lf 97926090784102505085681668) (lf 117655261069370) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1630361895557480490) (lf 1130511270421233712) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3506559) (lf 7969786163542802956324) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1335431) (lf 112157300195339) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 864791188308672564) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1671312) (lf 963886876006727764) (lf 1671312) (lf 1671312)) (node (lf 16712130745) (lf 101166075904008) (lf 16712130745) (lf 16712130745))) (node (node (lf 7527046286980775231620) (lf 1008892084880883740) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91882494649641645491159056) (lf 117653784674356) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 66526963769429) (lf 134703462531080) (lf 66526963769429) (lf 66526963769429)) (node (lf 3522857) (lf 7969669056758351577100) (lf 3522857) (lf 3522857))) (node (node (lf 819742003734659206) (lf 116553870114856) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11658630516849915559964) (lf 8265105215404137693238) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 15369789635) (lf 1130522264061280282) (lf 15369789635) (lf 15369789635)) (node (lf 3408225) (lf 7969759134248457289750) (lf 3408225) (lf 3408225))) (node (node (lf 6509830175) (lf 125351439925288) (lf 6509830175) (lf 6509830175)) (node (lf 1630279) (lf 1117018059967332410) (lf 1630279) (lf 1630279)) (node (lf 69826438324303) (lf 1130525565012131902) (lf 69826438324303) (lf 69826438324303)) (node (lf 112155286634507) (lf 891813892429758502) (lf 112155286634507) (lf 112155286634507)))) (node (node (node (lf 4630618117) (lf 864776894657396764) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292645) (lf 123151745237044) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531270608053633044) (lf 8412724221582542372950) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3285391) (lf 1071950177184858120) (lf 3285391) (lf 3285391))) (node (node (lf 1433759) (lf 85769021095964) (lf 1433759) (lf 1433759)) (node (lf 3557072917) (lf 123152416636980) (lf 3557072917) (lf 3557072917)) (node (lf 136354476007638) (lf 1130500272888872972) (lf 136354476007638) (lf 136354476007638)) (node (lf 3359031) (lf 8191029990041315360788) (lf 3359031) (lf 3359031))) (node (node (lf 1261056275651919880) (lf 100062672109608) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 105565935550622) (lf 105560230330426) (lf 105565935550622) (lf 105565935550622)) (node (lf 15906676901) (lf 1130496975964553252) (lf 15906676901) (lf 15906676901)) (node (lf 3441003) (lf 747682203089240090) (lf 3441003) (lf 3441003))) (node (node (lf 12013838499) (lf 94564040212524) (lf 12013838499) (lf 12013838499)) (node (lf 1477229061188665412) (lf 8486511185782886891584) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 974931) (lf 1130534362850115672) (lf 974931) (lf 974931)) (node (lf 4832264203) (lf 7305793455477668479024) (lf 4832264203) (lf 4832264203)))) (node (node (node (lf 1630343) (lf 774704905331245084) (lf 1630343) (lf 1630343)) (node (lf 7449485359) (lf 1116998268757737524) (lf 7449485359) (lf 7449485359)) (node (lf 52232775720983) (lf 126452293746778) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293453) (lf 1071961172301299720) (lf 3293453) (lf 3293453))) (node (node (lf 3422773267) (lf 1035913683048022044) (lf 3422773267) (lf 3422773267)) (node (lf 101717107859607) (lf 136347898544180) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825498701911) (lf 1103490770289606676) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227975) (lf 7969732111551181389844) (lf 3227975) (lf 3227975))) (node (node (lf 85772310036618) (lf 1026926274868150312) (lf 85772310036618) (lf 85772310036618)) (node (lf 5033746499) (lf 963882476215304250) (lf 5033746499) (lf 5033746499)) (node (lf 16577781959) (lf 1130512369261789222) (lf 16577781959) (lf 16577781959)) (node (lf 3506547) (lf 108863999754272) (lf 3506547) (lf 3506547))) (node (node (lf 125905692565637) (lf 94562832302124) (lf 125905692565637) (lf 125905692565637)) (node (lf 13691871370) (lf 116555749425224) (lf 13691871370) (lf 13691871370)) (node (lf 2056403) (lf 738671705165299720) (lf 2056403) (lf 2056403)) (node (lf 8456142859) (lf 1071965575314260038) (lf 8456142859) (lf 8456142859))))) (node (node (node (node (lf 286731) (lf 9329000506) (lf 286731) (lf 286731)) (node (lf 8486322024707295297670) (lf 954857686519414828) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793800333) (lf 8456585288) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712130791) (lf 101165404733448) (lf 16712130791) (lf 16712130791))) (node (node (lf 80999653353768227677749252) (lf 819740900128636956) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62125695688745) (lf 112157702848564) (lf 62125695688745) (lf 62125695688745)) (node (lf 1777753) (lf 16441933832) (lf 1777753) (lf 1777753)) (node (lf 3293473) (lf 6493920523659648335884) (lf 3293473) (lf 3293473))) (node (node (lf 116558702747794) (lf 1008900880973791272) (lf 116558702747794) (lf 116558702747794)) (node (lf 3959775259) (lf 1008906378532159542) (lf 3959775259) (lf 3959775259)) (node (lf 193520556818520) (lf 1130525562327777302) (lf 193520556818520) (lf 193520556818520)) (node (lf 3490133) (lf 738672804677025814) (lf 3490133) (lf 3490133))) (node (node (lf 4228112411) (lf 116556688949288) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 125351037190202) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906480301) (lf 1130525564072607792) (lf 15906480301) (lf 15906480301)) (node (lf 85771235573788) (lf 972878685588357156) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 1597579) (lf 126453166162010) (lf 1597579) (lf 1597579)) (node (lf 783720904639398026) (lf 100061598367796) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107603027) (lf 1008922872280514644) (lf 6107603027) (lf 6107603027)) (node (lf 2056413) (lf 765703198936973320) (lf 2056413) (lf 2056413))) (node (node (lf 385055) (lf 1116978477548388380) (lf 385055) (lf 385055)) (node (lf 105564995961004) (lf 117654858416180) (lf 105564995961004) (lf 105564995961004)) (node (lf 8120901717) (lf 138003205521416) (lf 8120901717) (lf 8120901717)) (node (lf 3309867) (lf 738667307118886924) (lf 3309867) (lf 3309867))) (node (node (lf 7896026205551422750854) (lf 125351036878888) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 69823350956087) (lf 1008906380545622070) (lf 69823350956087) (lf 69823350956087)) (node (lf 1035953273856082082) (lf 137999849668640) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375461) (lf 891813891356016662) (lf 3375461) (lf 3375461))) (node (node (lf 6509830161) (lf 126450951569448) (lf 6509830161) (lf 6509830161)) (node (lf 98531217785703672605851654) (lf 7517061178) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110621361578709332299202606) (lf 1130522266879852612) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 94567328546860) (lf 1071957877524906022) (lf 94567328546860) (lf 94567328546860)))) (node (node (node (lf 11074117765) (lf 1026906483658653724) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 7516667956) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510330785989) (lf 9150593984532266614870) (lf 121510330785989) (lf 121510330785989)) (node (lf 3449251) (lf 891809487940616200) (lf 3449251) (lf 3449251))) (node (node (lf 2214731789) (lf 8412670146501176623132) (lf 2214731789) (lf 2214731789)) (node (lf 34638307581975) (lf 125351439925300) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275482) (lf 1130514566540247052) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309885) (lf 7969687075554907602964) (lf 3309885) (lf 3309885))) (node (node (lf 32437539397651) (lf 116553870164008) (lf 32437539397651) (lf 32437539397651)) (node (lf 4362592305) (lf 112155286896698) (lf 4362592305) (lf 4362592305)) (node (lf 1892455) (lf 1130511269615927332) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 882806692369694746) (lf 3285391) (lf 3285391))) (node (node (lf 15235080355) (lf 94565113954348) (lf 15235080355) (lf 15235080355)) (node (lf 1663051) (lf 1035933474525855808) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 76967961526280) (lf 679987) (lf 679987)) (node (lf 117653515960331) (lf 882809992917844030) (lf 117653515960331) (lf 117653515960331)))) (node (node (node (lf 40134925950981) (lf 864776894657495068) (lf 40134925950981) (lf 40134925950981)) (node (lf 4228243495) (lf 117653516124212) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151126) (lf 1026943868799320160) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244303) (lf 999906875724562440) (lf 3244303) (lf 3244303))) (node (node (lf 14161191059) (lf 8486511165991677591580) (lf 14161191059) (lf 14161191059)) (node (lf 100617327796375) (lf 963870381587251254) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825364451415) (lf 1130525562193559572) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424585) (lf 7305658332095684329492) (lf 3424585) (lf 3424585))) (node (node (lf 18143888236557) (lf 105561572507688) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 112158642372666) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 1130534359494672422) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424633) (lf 130854232637472) (lf 3424633) (lf 3424633))) (node (node (lf 125355399856260) (lf 1008900880973905964) (lf 125355399856260) (lf 125355399856260)) (node (lf 42336231399437) (lf 1008923970718318664) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 855765297221763080) (lf 1728691) (lf 1728691)) (node (lf 105557411708939) (lf 7969885260326791331908) (lf 105557411708939) (lf 105557411708939))))) (node (node (node (node (lf 548899) (lf 9060728890) (lf 548899) (lf 548899)) (node (lf 26940786647049) (lf 94565114265644) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989323) (lf 954875279644983372) (lf 6375989323) (lf 6375989323)) (node (lf 16577781943) (lf 12348293128) (lf 16577781943) (lf 16577781943))) (node (node (lf 95118293082253) (lf 819740901202378780) (lf 95118293082253) (lf 95118293082253)) (node (lf 62126769446957) (lf 116554273030196) (lf 62126769446957) (lf 62126769446957)) (node (lf 5973401685) (lf 137999849668616) (lf 5973401685) (lf 5973401685)) (node (lf 3211559) (lf 7305577262904345001996) (lf 3211559) (lf 3211559))) (node (node (lf 1237015) (lf 94565516541992) (lf 1237015) (lf 1237015)) (node (lf 483373) (lf 918834385582129206) (lf 483373) (lf 483373)) (node (lf 15101321437) (lf 1130494776270176282) (lf 15101321437) (lf 15101321437)) (node (lf 3490135) (lf 972859988789952534) (lf 3490135) (lf 3490135))) (node (node (lf 6375858207) (lf 1035945568885194792) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311429) (lf 136347495645242) (lf 125907840311429) (lf 125907840311429)) (node (lf 69826572574827) (lf 138002266783818) (lf 69826572574827) (lf 69826572574827)) (node (lf 85767946993675) (lf 8191327236412815376420) (lf 85767946993675) (lf 85767946993675)))) (node (node (node (lf 7158066364012550996100) (lf 126452897923174) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 100062672109620) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 1035944470984310868) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563640414) (lf 972868784883023880) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1187979) (lf 7896071240443822080028) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 123151745499188) (lf 1466419) (lf 1466419)) (node (lf 8120901705) (lf 1103463281961631756) (lf 8120901705) (lf 8120901705)) (node (lf 3178801) (lf 882806691430170636) (lf 3178801) (lf 3178801))) (node (node (lf 2214780937) (lf 136347495333928) (lf 2214780937) (lf 2214780937)) (node (lf 96111964126363120197550110) (lf 105557948629050) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 195719848542244) (lf 138001460477984) (lf 195719848542244) (lf 195719848542244)) (node (lf 3506533) (lf 7305793441184017317910) (lf 3506533) (lf 3506533))) (node (node (lf 2617548835) (lf 8456585256) (lf 2617548835) (lf 2617548835)) (node (lf 117661100425350) (lf 8456634426) (lf 117661100425350) (lf 117661100425350)) (node (lf 1958062) (lf 1130522267014070342) (lf 1958062) (lf 1958062)) (node (lf 94564040146951) (lf 8191327237512327004198) (lf 94564040146951) (lf 94564040146951)))) (node (node (node (lf 13221798021) (lf 6715389547731715719196) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693907620) (lf 954868679756480564) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311307415701) (lf 1035945570495938646) (lf 119311307415701) (lf 119311307415701)) (node (lf 3383707) (lf 104465953177608) (lf 3383707) (lf 3383707))) (node (node (lf 3288604689) (lf 9150539909450900865052) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578646) (lf 126450951569460) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101304989) (lf 1130488178797658132) (lf 15101304989) (lf 15101304989)) (node (lf 3309887) (lf 882786895388737556) (lf 3309887) (lf 3309887))) (node (node (lf 50031738707987) (lf 126450682773544) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115624272048) (lf 123151745351738) (lf 106115624272048) (lf 106115624272048)) (node (lf 13208400242012121219110) (lf 1130534359360454692) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408241) (lf 101166075904032) (lf 3408241) (lf 3408241))) (node (node (lf 1351717) (lf 819749694074175532) (lf 1351717) (lf 1351717)) (node (lf 58829979623499) (lf 105561572851776) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007267) (lf 101164465094664) (lf 2007267) (lf 2007267)) (node (lf 9060565044) (lf 891820490707484740) (lf 9060565044) (lf 9060565044)))) (node (node (node (lf 79791760605864921497911300) (lf 85767947190300) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11879702695) (lf 126450682888244) (lf 11879702695) (lf 11879702695)) (node (lf 119311441649815) (lf 123152819372128) (lf 119311441649815) (lf 119311441649815)) (node (lf 3211543) (lf 999907975236206600) (lf 3211543) (lf 3211543))) (node (node (lf 12013756563) (lf 1035913683316555804) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 100062672142390) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105784551419033653416149022) (lf 137998775877654) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195211) (lf 828759098391920660) (lf 3195211) (lf 3195211))) (node (node (lf 86322065875085) (lf 126450682888232) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 116555346772026) (lf 15235342531) (lf 15235342531)) (node (lf 1884388) (lf 1130511270018580522) (lf 1884388) (lf 1884388)) (node (lf 3187075) (lf 972886377069330464) (lf 3187075) (lf 3187075))) (node (node (lf 56628540153895) (lf 94565516656684) (lf 56628540153895) (lf 56628540153895)) (node (lf 182524098150412) (lf 123151745499208) (lf 182524098150412) (lf 182524098150412)) (node (lf 2007253) (lf 999880487445102600) (lf 2007253) (lf 2007253)) (node (lf 116553870163979) (lf 8191327254005001420868) (lf 116553870163979) (lf 116553870163979))))) (node (node (node (node (lf 1204357) (lf 117656804573256) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 1026915281496997932) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 963886874530332756) (lf 7449862223) (lf 7449862223)) (node (lf 25233924214) (lf 122052099178504) (lf 25233924214) (lf 25233924214))) (node (node (lf 6346382602072256233604) (lf 85766739279900) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62125695639569) (lf 116555346772020) (lf 62125695639569) (lf 62125695639569)) (node (lf 66526426882121) (lf 16845832200) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326247) (lf 8781316788803793485836) (lf 3326247) (lf 3326247))) (node (node (lf 84023517546408279781031942) (lf 3892740136) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 532509) (lf 8486457137089800208438) (lf 532509) (lf 532509)) (node (lf 6913040483) (lf 1130507970409906202) (lf 6913040483) (lf 6913040483)) (node (lf 3490139) (lf 7969732112650693017622) (lf 3490139) (lf 3490139))) (node (node (lf 12819095703) (lf 8456454184) (lf 12819095703) (lf 12819095703)) (node (lf 1026932878448541828) (lf 123152416636986) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 69826572574799) (lf 1130511271360757822) (lf 69826572574799) (lf 69826572574799)) (node (lf 94560953106443) (lf 828759099599880230) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 2483101701) (lf 774704900767809564) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 4832313396) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 1026938369496268886) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 101166478606344) (lf 3195139) (lf 3195139))) (node (node (lf 1302667) (lf 864776897476165660) (lf 1302667) (lf 1302667)) (node (lf 12282388643) (lf 7516930100) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930389) (lf 137998104789004) (lf 136904298930389) (lf 136904298930389)) (node (lf 3391797) (lf 828744804740546580) (lf 3391797) (lf 3391797))) (node (node (lf 5972959253) (lf 918834384642424872) (lf 5972959253) (lf 5972959253)) (node (lf 106115691372719) (lf 105559156588602) (lf 106115691372719) (lf 106115691372719)) (node (lf 15369789637) (lf 138003205521440) (lf 15369789637) (lf 15369789637)) (node (lf 3457383) (lf 8191246163922941165590) (lf 3457383) (lf 3457383))) (node (node (lf 3422871587) (lf 864785690750517292) (lf 3422871587) (lf 3422871587)) (node (lf 48933166964805) (lf 963875880890449984) (lf 48933166964805) (lf 48933166964805)) (node (lf 202317723713584) (lf 1130522267282505802) (lf 202317723713584) (lf 202317723713584)) (node (lf 9328607284) (lf 855785096081817648) (lf 9328607284) (lf 9328607284)))) (node (node (node (lf 319495) (lf 7822194192156302082076) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 1026926274868150324) (lf 1433647) (lf 1433647)) (node (lf 9002984002601856041108) (lf 125351439925338) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3178765) (lf 118759604551688) (lf 3178765) (lf 3178765))) (node (node (lf 1204243) (lf 8412679153700431380508) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 136347495776308) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 1130500273425743892) (lf 1826911) (lf 1826911)) (node (lf 3195205) (lf 6125057704176870785044) (lf 3195205) (lf 3195205))) (node (node (lf 85232590957989897410068490) (lf 8456192040) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953518256) (lf 7516782650) (lf 12953518256) (lf 12953518256)) (node (lf 15504007335) (lf 138001058676774) (lf 15504007335) (lf 15504007335)) (node (lf 3506545) (lf 1071947978161569824) (lf 3506545) (lf 3506545))) (node (node (lf 55528894341157) (lf 8412535047308448284716) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291179273090748661770) (lf 963886874261880904) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023651) (lf 999876089398525960) (lf 2023651) (lf 2023651)) (node (lf 7516618763) (lf 1071964475802632260) (lf 7516618763) (lf 7516618763)))) (node (node (node (lf 352267) (lf 85769020932124) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 8456306740) (lf 12819226795) (lf 12819226795)) (node (lf 122609976533143) (lf 1035953267077333092) (lf 122609976533143) (lf 122609976533143)) (node (lf 3408153) (lf 999917870841004040) (lf 3408153) (lf 3408153))) (node (node (lf 3557007381) (lf 94561490010152) (lf 3557007381) (lf 3557007381)) (node (lf 9076653868811560468630) (lf 7822284278442500816950) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025162911) (lf 1130500273559961622) (lf 123710025162911) (lf 123710025162911)) (node (lf 3375437) (lf 909828289731313684) (lf 3375437) (lf 3375437))) (node (node (lf 990878240020267148) (lf 1026932871938015272) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55530505183301) (lf 117653784674362) (lf 55530505183301) (lf 55530505183301)) (node (lf 61030076604459) (lf 1130525563669954602) (lf 61030076604459) (lf 61030076604459)) (node (lf 3383707) (lf 7969741127546529169444) (lf 3383707) (lf 3383707))) (node (node (lf 88859811120685952352403462) (lf 7896071249239915102252) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758980237) (lf 123152416637000) (lf 13758980237) (lf 13758980237)) (node (lf 8121147479) (lf 747680004065902600) (lf 8121147479) (lf 8121147479)) (lf 6040272907))))) (node (node (node (node (node (lf 548869) (lf 7114014727) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 864785694911365164) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758931085) (lf 126451354222664) (lf 13758931085) (lf 13758931085)) (node (lf 7986798679) (lf 972859988789870600) (lf 7986798679) (lf 7986798679))) (node (node (lf 1663115) (lf 819740898920677404) (lf 1663115) (lf 1663115)) (node (lf 8781505959783715651750) (lf 1026932871938015284) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9076770979996205891734) (lf 134700240912392) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293467) (lf 6051198665889813790732) (lf 3293467) (lf 3293467))) (node (node (lf 117108525670533) (lf 954857684640038952) (lf 117108525670533) (lf 117108525670533)) (node (lf 16644571321) (lf 864791191127326774) (lf 16644571321) (lf 16644571321)) (node (lf 14967029918) (lf 1130512368188047382) (lf 14967029918) (lf 14967029918)) (node (lf 3391829) (lf 7969885233938512265236) (lf 3391829) (lf 3391829))) (node (node (lf 4228128799) (lf 1026937269984591912) (lf 4228128799) (lf 4228128799)) (node (lf 97926681079912863791333380) (lf 1117010363385823290) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13355938164155175485482) (lf 1130512369932877872) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 85765396856843) (lf 855785095276511268) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 1597575) (lf 117656804606038) (lf 1597575) (lf 1597575)) (node (lf 90068884532267570048622602) (lf 100060390408244) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15034056848) (lf 9150548947436481200212) (lf 15034056848) (lf 15034056848)) (node (lf 16711884985) (lf 882795691481792520) (lf 16711884985) (lf 16711884985))) (node (node (lf 253969) (lf 1035913683047759900) (lf 253969) (lf 253969)) (node (lf 106114751783085) (lf 1008923970718318644) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510288981) (lf 138001997414408) (lf 6510288981) (lf 6510288981)) (node (lf 3162411) (lf 6051225687487578062860) (lf 3162411) (lf 3162411))) (node (node (lf 963857191810515078) (lf 117653515960360) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564735) (lf 963870384271835190) (lf 1564735) (lf 1564735)) (node (lf 15369789603) (lf 1130525562596212762) (lf 15369789603) (lf 15369789603)) (node (lf 3440993) (lf 7969786155846221561878) (lf 3440993) (lf 3440993))) (node (node (lf 4362346525) (lf 125351842578472) (lf 4362346525) (lf 4362346525)) (node (lf 56630151028807) (lf 126450951569466) (lf 56630151028807) (lf 56630151028807)) (node (lf 69826438324271) (lf 1130534361105285182) (lf 69826438324271) (lf 69826438324271)) (node (lf 126450682626059) (lf 909828290939273254) (lf 126450682626059) (lf 126450682626059)))) (node (node (node (lf 4630683653) (lf 954848888546983964) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292621) (lf 125351036928052) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522401300) (lf 8486511197877514797142) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293443) (lf 101166881308680) (lf 3293443) (lf 3293443))) (node (node (lf 783713206245867654) (lf 9150503880653881835548) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 1387137825643986964) (lf 123152819290164) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136354476007636) (lf 1130507969470382092) (lf 136354476007636) (lf 136354476007636)) (node (lf 3408183) (lf 6051225691885624573972) (lf 3408183) (lf 3408183))) (node (node (lf 1261056276323024904) (lf 100064014286888) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 105565935485086) (lf 105560632983610) (lf 105565935485086) (lf 105565935485086)) (node (lf 15369543845) (lf 1130500274499485732) (lf 15369543845) (lf 15369543845)) (node (lf 3457387) (lf 101165404782618) (lf 3457387) (lf 3457387))) (node (node (lf 15235063971) (lf 1008900880973856812) (lf 15235063971) (lf 15235063971)) (node (lf 12101460469257547055112) (lf 1008911878103760960) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 974899) (lf 1130534363252768862) (lf 974899) (lf 974899)) (node (lf 112155286732811) (lf 7969876242132420296752) (lf 112155286732811) (lf 112155286732811)))) (node (node (node (lf 1140924421) (lf 9150359765465805717532) (lf 1140924421) (lf 1140924421)) (node (lf 3154468903) (lf 105561572507700) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 8456585306) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326221) (lf 891820483057057800) (lf 3326221) (lf 3326221))) (node (node (lf 10134659219) (lf 85769021243420) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 864791188308705334) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825498701903) (lf 1130512368053829652) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293511) (lf 8191093040436098662420) (lf 3293511) (lf 3293511))) (node (node (lf 86871821664394) (lf 1035933474257109032) (lf 86871821664394) (lf 86871821664394)) (node (lf 5570617411) (lf 112156226453562) (lf 5570617411) (lf 5570617411)) (node (lf 16577781927) (lf 1130514568285077542) (lf 16577781927) (lf 16577781927)) (node (lf 3252619) (lf 111063023042592) (lf 3252619) (lf 3252619))) (node (node (lf 94569074278532) (lf 954857684640153644) (lf 94569074278532) (lf 94569074278532)) (node (lf 112163810721930) (lf 1117009263874179144) (lf 112163810721930) (lf 112163810721930)) (node (lf 2056371) (lf 747678904554258440) (lf 2056371) (lf 2056371)) (node (lf 100059450884107) (lf 999917876880851032) (lf 100059450884107) (lf 100059450884107))))) (node (node (node (node (lf 548875) (lf 7516667915) (lf 548875) (lf 548875)) (node (lf 26940786663461) (lf 8412679162496524402732) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886822541) (lf 8456634440) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712130775) (lf 90162369658888) (lf 16712130775) (lf 16712130775))) (node (node (lf 81000833945388945089052676) (lf 8264961085922410414108) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737416605737) (lf 1117004865827602484) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287348821) (lf 16844587016) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195173) (lf 828743704692031500) (lf 3195173) (lf 3195173))) (node (node (lf 116558232961156) (lf 1026915279751708712) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638576050203) (lf 1035927976699035702) (lf 34638576050203) (lf 34638576050203)) (node (lf 193520556818464) (lf 1130534358420930582) (lf 193520556818464) (lf 193520556818464)) (node (lf 3539285) (lf 101165136347158) (lf 3539285) (lf 3539285))) (node (node (lf 6375596059) (lf 117653784674344) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182403) (lf 126450683035706) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307430383788) (lf 1130534360165761072) (lf 130307430383788) (lf 130307430383788)) (node (lf 864776894657298443) (lf 999900283352629284) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 1335443) (lf 9329000538) (lf 1335443) (lf 1335443)) (node (lf 95669055742090) (lf 1008906378532012084) (lf 95669055742090) (lf 95669055742090)) (node (lf 5704933395) (lf 9150593983432754987092) (lf 5704933395) (lf 5704933395)) (node (lf 1941725) (lf 101166210138120) (lf 1941725) (lf 1941725))) (node (node (lf 647199) (lf 85770363158556) (lf 647199) (lf 647199)) (node (lf 97318457409680) (lf 117655261069364) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526963769417) (lf 134705073340424) (lf 66526963769417) (lf 66526963769417)) (node (lf 3326251) (lf 747674506507845644) (lf 3326251) (lf 3326251))) (node (node (lf 2214780949) (lf 126450682724392) (lf 2214780949) (lf 2214780949)) (node (lf 69823216705591) (lf 1035927978309894198) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876069) (lf 138000118136864) (lf 1876069) (lf 1876069)) (node (lf 3391845) (lf 972878684648833046) (lf 3391845) (lf 3391845))) (node (node (lf 6510092321) (lf 126451354222632) (lf 6510092321) (lf 6510092321)) (node (lf 98531217821735768226848774) (lf 136347495776314) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 110621361574202983892762670) (lf 1130525565414785092) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 94561892663307) (lf 7305793449980110340134) (lf 94561892663307) (lf 94561892663307)))) (node (node (node (lf 13221601413) (lf 85769020833820) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577741) (lf 136347495383092) (lf 130304007577741) (lf 130304007577741)) (node (lf 117112149942421) (lf 8486529212276024311894) (lf 117112149942421) (lf 117112149942421)) (node (lf 3482023) (lf 972874282441244680) (lf 3482023) (lf 3482023))) (node (node (lf 3288473613) (lf 8486457122796149047324) (lf 3288473613) (lf 3288473613)) (node (lf 65425170161703) (lf 125351842578484) (lf 65425170161703) (lf 65425170161703)) (node (lf 1558295504352788506) (lf 1130525561656688652) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211583) (lf 738671705165398036) (lf 3211583) (lf 3211583))) (node (node (lf 50029725442067) (lf 117653516009512) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362592289) (lf 116553870278714) (lf 4362592289) (lf 4362592289)) (node (lf 61029808136231) (lf 1130512369127571492) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309935) (lf 891813891624452122) (lf 3309935) (lf 3309935))) (node (node (lf 12013887651) (lf 94565516607532) (lf 12013887651) (lf 12013887651)) (node (lf 50033081294923) (lf 1035933474928508992) (lf 50033081294923) (lf 50033081294923)) (node (lf 1666396739890462770) (lf 738667307118723080) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 6040223755) (lf 891817192172601406) (lf 6040223755) (lf 6040223755)))) (node (node (node (lf 2751602697) (lf 85766739230748) (lf 2751602697) (lf 2751602697)) (node (lf 7449468967) (lf 6040387636) (lf 7449468967) (lf 7449468967)) (node (lf 119311441748119) (lf 1035951066711900256) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260687) (lf 1071964470836232200) (lf 3260687) (lf 3260687))) (node (node (lf 10403111059) (lf 1008892086894460956) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 100061598400566) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364451407) (lf 1103512760522489876) (lf 69825364451407) (lf 69825364451407)) (node (lf 3457353) (lf 7969741118750436147220) (lf 3457353) (lf 3457353))) (node (node (lf 2214830107) (lf 112155286896680) (lf 2214830107) (lf 2214830107)) (node (lf 15235326147) (lf 963886874261880890) (lf 15235326147) (lf 15235326147)) (node (lf 9076870067985174806694) (lf 1130500274902138922) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3449251) (lf 891820483057057824) (lf 3449251) (lf 3449251))) (node (node (lf 1026915284114751620) (lf 1026915279751823404) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 182524098199620) (lf 117654858416200) (lf 182524098199620) (lf 182524098199620)) (node (lf 9224480056518695862450) (lf 882786895388639240) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 9060286522) (lf 8191246189211708604484) (lf 9060286522) (lf 9060286522))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8456192011) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333088032240467976) (lf 8412724198492798189612) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7449731147) (lf 963882476483821644) (lf 7449731147) (lf 7449731147)) (node (lf 16577650871) (lf 107756703186952) (lf 16577650871) (lf 16577650871))) (node (node (lf 112710479093893) (lf 819740901605031964) (lf 112710479093893) (lf 112710479093893)) (node (lf 62125695672337) (lf 1008922871206674484) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332287348809) (lf 138000118136840) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227943) (lf 7453151215494289850380) (lf 3227943) (lf 3227943))) (node (node (lf 3691241495) (lf 1116987273641295912) (lf 3691241495) (lf 3691241495)) (node (lf 483357) (lf 918834387998048310) (lf 483357) (lf 483357)) (node (lf 15101321433) (lf 1130496975293464602) (lf 15101321433) (lf 15101321433)) (node (lf 3391835) (lf 6272631657866327261206) (lf 3391835) (lf 3391835))) (node (node (lf 10671579287) (lf 117655261069352) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182341) (lf 8456454202) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129856929871) (lf 138003206307928) (lf 62129856929871) (lf 62129856929871)) (node (lf 85771235835932) (lf 8781623046772594769956) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 1089541) (lf 126452293746699) (lf 1089541) (lf 1089541)) (node (lf 26941055131685) (lf 100063074762804) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 116555749605460) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563640382) (lf 999890383049900040) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1187975) (lf 864776896402423836) (lf 1187975) (lf 1187975)) (node (lf 3691421747) (lf 125351037190196) (lf 3691421747) (lf 3691421747)) (node (lf 123709622509781) (lf 1130484879725854732) (lf 123709622509781) (lf 123709622509781)) (node (lf 3211569) (lf 891813890684928012) (lf 3211569) (lf 3211569))) (node (node (lf 5972959255) (lf 8456142888) (lf 5972959255) (lf 5972959255)) (node (lf 96114251527134608856825886) (lf 918839882200645690) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1603336999258325028) (lf 138001863180320) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359079) (lf 7969876227838769135638) (lf 3359079) (lf 3359079))) (node (node (lf 2885984291) (lf 8456634408) (lf 2885984291) (lf 2885984291)) (node (lf 126457193447558) (lf 136347898544186) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040902830) (lf 1103503967784779846) (lf 16040902830) (lf 16040902830)) (node (lf 1026915279751708683) (lf 8781623047872106397734) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 1105927) (lf 774704901707366428) (lf 1105927) (lf 1105927)) (node (lf 1062946280693907596) (lf 963875879145439284) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510330671253) (lf 1117010363788755030) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178761) (lf 107764488110088) (lf 3178761) (lf 3178761))) (node (node (lf 11879456909) (lf 954848891365916700) (lf 11879456909) (lf 11879456909)) (node (lf 11437512780695877238806) (lf 126451354222644) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832804045) (lf 137998641659924) (lf 14832804045) (lf 14832804045)) (node (lf 3350935) (lf 891794094777696276) (lf 3350935) (lf 3350935))) (node (node (lf 85231410240267290920763402) (lf 7114014760) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115624272048) (lf 125351037042746) (lf 106115624272048) (lf 106115624272048)) (node (lf 13208400242012120989734) (lf 1130496976098770982) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3441009) (lf 972867685371379744) (lf 3441009) (lf 3441009))) (node (node (lf 29140078370853) (lf 7084369473998944649260) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979639883) (lf 105561572900928) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007251) (lf 882782497342062600) (lf 2007251) (lf 2007251)) (node (lf 7113965579) (lf 909834889216999492) (lf 7113965579) (lf 7113965579)))) (node (node (node (lf 1138699) (lf 1008892084880834588) (lf 1138699) (lf 1138699)) (node (lf 12819243183) (lf 7114129460) (lf 12819243183) (lf 12819243183)) (node (lf 135804250415255) (lf 123153758896224) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227927) (lf 1071965570347876360) (lf 3227927) (lf 3227927))) (node (node (lf 14161240211) (lf 85770363551772) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 100063074795574) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 105785658228184424664121374) (lf 1130493676490096662) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244363) (lf 7969786154746709934100) (lf 3244363) (lf 3244363))) (node (node (lf 86321998758028) (lf 7114129448) (lf 86321998758028) (lf 86321998758028)) (node (lf 1613893) (lf 116555749425210) (lf 1613893) (lf 1613893)) (node (lf 16644882660) (lf 1130512369530224682) (lf 16644882660) (lf 16644882660)) (node (lf 3219847) (lf 999907975236206624) (lf 3219847) (lf 3219847))) (node (node (lf 88858040197222780681601030) (lf 1116987273641410604) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758980293) (lf 7114276936) (lf 13758980293) (lf 13758980293)) (node (lf 2023543) (lf 693636807732150280) (lf 2023543) (lf 2023543)) (node (lf 117653516009483) (lf 8191327255104513048646) (lf 117653516009483) (lf 117653516009483))))) (node (node (node (node (lf 1335429) (lf 123154362794056) (lf 1335429) (lf 1335429)) (node (lf 58827831877675) (lf 1035922479812231212) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101173905) (lf 8265105231896812109908) (lf 15101173905) (lf 15101173905)) (node (lf 206716307161176) (lf 747687700647411720) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7526974222789667537028) (lf 954848888547131420) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 91880723694654925561987088) (lf 116555749425204) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5973401673) (lf 138001460477960) (lf 5973401673) (lf 5973401673)) (node (lf 3375401) (lf 6051207673089068548108) (lf 3375401) (lf 3375401))) (node (node (lf 118208171532435) (lf 105557411659816) (lf 118208171532435) (lf 118208171532435)) (node (lf 434221) (lf 954863184077553718) (lf 434221) (lf 434221)) (node (lf 7181475939) (lf 1130511268944838682) (lf 7181475939) (lf 7181475939)) (node (lf 3277151) (lf 828753600967917590) (lf 3277151) (lf 3277151))) (node (node (lf 14966579351) (lf 1026943867054456872) (lf 14966579351) (lf 14966579351)) (node (lf 1026937276495052932) (lf 123152819290170) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 69826572574767) (lf 1130512370872401982) (lf 69826572574767) (lf 69826572574767)) (node (lf 3489988619) (lf 7969786164642314584102) (lf 3489988619) (lf 3489988619)))) (node (node (node (lf 4630585349) (lf 85765396955164) (lf 4630585349) (lf 4630585349)) (node (lf 3288703013) (lf 116553870164020) (lf 3288703013) (lf 3288703013)) (node (lf 1531272257522516036) (lf 1035945568885227606) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3219847) (lf 891806189405683720) (lf 3219847) (lf 3219847))) (node (node (lf 1433739) (lf 864776898818342940) (lf 1433739) (lf 1433739)) (node (lf 12282388627) (lf 136347495645236) (lf 12282388627) (lf 12282388627)) (node (lf 1117015867454570708) (lf 1130493675819008012) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3473717) (lf 7231799298206673846292) (lf 3473717) (lf 3473717))) (node (node (lf 5972860937) (lf 954863182198259752) (lf 5972860937) (lf 5972860937)) (node (lf 106115691372703) (lf 1008911876090232890) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369789605) (lf 138003608223776) (lf 15369789605) (lf 15369789605)) (node (lf 3539303) (lf 7969903249436533407766) (lf 3539303) (lf 3539303))) (node (node (lf 6644097059) (lf 94562832252972) (lf 6644097059) (lf 6644097059)) (node (lf 40136939708425) (lf 963875881829974080) (lf 40136939708425) (lf 40136939708425)) (node (lf 202317723713584) (lf 1130525565817438282) (lf 202317723713584) (lf 202317723713584)) (node (lf 105557411659783) (lf 882806693846089776) (lf 105557411659783) (lf 105557411659783)))) (node (node (node (lf 581639) (lf 7895981168451274506268) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 1035933474257109044) (lf 3288719403) (lf 3288719403)) (node (lf 9003002017000365523092) (lf 125352782102618) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195149) (lf 122058139484168) (lf 3195149) (lf 3195149))) (node (node (lf 1543675923) (lf 8486466129995403804700) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957911) (lf 8456585268) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332690034775) (lf 134702523645972) (lf 53332690034775) (lf 53332690034775)) (node (lf 3342661) (lf 6272631656766815633428) (lf 3342661) (lf 3342661))) (node (node (lf 711654513434574986) (lf 963875879145439272) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1597507) (lf 136347495497786) (lf 1597507) (lf 1597507)) (node (lf 16577847527) (lf 1130507971215212582) (lf 16577847527) (lf 16577847527)) (node (lf 3539313) (lf 972874282441244704) (lf 3539313) (lf 3539313))) (node (node (lf 88253503491431971867082756) (lf 819749697698054188) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99740291233317385855918090) (lf 1008922871206674504) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023635) (lf 675621309442588680) (lf 2023635) (lf 2023635)) (node (lf 9329049652) (lf 909835988728627270) (lf 9329049652) (lf 9329049652)))) (node (node (node (lf 614411) (lf 85769423585308) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 954875276826345524) (lf 16040452267) (lf 16040452267)) (node (lf 135804653068439) (lf 126452293828710) (lf 135804653068439) (lf 135804653068439)) (node (lf 3490073) (lf 1071975465952673800) (lf 3490073) (lf 3490073))) (node (node (lf 5704491029) (lf 819749693805658152) (lf 5704491029) (lf 5704491029)) (node (lf 136902151184567) (lf 7896071254737473241142) (lf 136902151184567) (lf 136902151184567)) (node (lf 15034212566) (lf 138001058545686) (lf 15034212566) (lf 15034212566)) (node (lf 3391821) (lf 972878684514615316) (lf 3391821) (lf 3391821))) (node (node (lf 120956816359564) (lf 1035940071326973992) (lf 120956816359564) (lf 120956816359564)) (node (lf 42336097181701) (lf 1008923970718318650) (lf 42336097181701) (lf 42336097181701)) (node (lf 1630363545429098570) (lf 1130534359763107882) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3408255) (lf 7969759141945038684196) (lf 3408255) (lf 3408255))) (node (node (lf 127005338427555) (lf 864785692495446060) (lf 127005338427555) (lf 127005338427555)) (node (lf 130305886871749) (lf 123152819290184) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121147447) (lf 792716001010696200) (lf 8121147447) (lf 8121147447)) (lf 9328869434))))) (node (node (node (node (node (lf 548871) (lf 9060565050) (lf 548871) (lf 548871)) (node (lf 1035927981061849222) (lf 94565114118188) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14832738445) (lf 126452293746760) (lf 14832738445) (lf 14832738445)) (node (lf 7986798647) (lf 999881586956746760) (lf 7986798647) (lf 7986798647))) (node (node (lf 1155085) (lf 7822239228152575868956) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 1035940071326974004) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061472918) (lf 137998775795720) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178785) (lf 6124985642184786214924) (lf 3178785) (lf 3178785))) (node (node (lf 85771907383428) (lf 963864884028997672) (lf 85771907383428) (lf 85771907383428)) (node (lf 4228341803) (lf 864791191529979958) (lf 4228341803) (lf 4228341803)) (node (lf 1843297) (lf 1130514567211335702) (lf 1843297) (lf 1843297)) (node (lf 3424597) (lf 8191246162823429537812) (lf 3424597) (lf 3424597))) (node (node (lf 6375612447) (lf 1035944469373550632) (lf 6375612447) (lf 6375612447)) (node (lf 97926681115941660810297348) (lf 117656200593466) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676941) (lf 1130514568956166192) (lf 15906676941) (lf 15906676941)) (node (lf 85771235524636) (lf 882806693040783396) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 1204363) (lf 1008923973335646294) (lf 1204363) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 954863182198259764) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1835152) (lf 963886876946251860) (lf 1835152) (lf 1835152)) (node (lf 1121531563521802424) (lf 891802890870751240) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 385041) (lf 85769020981276) (lf 385041) (lf 385041)) (node (lf 106114751766673) (lf 1026938369496236084) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426865737) (lf 138002265882632) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195179) (lf 6125012663782550487052) (lf 3195179) (lf 3195179))) (node (node (lf 963870385950048390) (lf 6040223784) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738356244535) (lf 100062672404534) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007363) (lf 1130534358689366042) (lf 15504007363) (lf 15504007363)) (node (lf 3490145) (lf 855785094336987158) (lf 3490145) (lf 3490145))) (node (node (lf 6509830173) (lf 1117018059967332392) (lf 6509830173) (lf 6509830173)) (node (lf 56630687899719) (lf 126451354222650) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826438291535) (lf 1130512371275055172) (lf 69826438291535) (lf 69826438291535)) (node (lf 9329000488) (lf 972878685722574886) (lf 9329000488) (lf 9329000488)))) (node (node (node (lf 4630814725) (lf 963856087935942684) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 126450682773556) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530437) (lf 1008923971389489238) (lf 119311307530437) (lf 119311307530437)) (node (lf 3318163) (lf 855780690384781320) (lf 3318163) (lf 3318163))) (node (node (lf 1187857) (lf 7896161312436369653788) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 1117015860944044084) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 1130511268005314572) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424567) (lf 6125012668180596998164) (lf 3424567) (lf 3424567))) (node (node (lf 1269787) (lf 105557411708968) (lf 1269787) (lf 1269787)) (node (lf 105015575691422) (lf 1116998268757737530) (lf 105015575691422) (lf 105015575691422)) (node (lf 130307497435301) (lf 138001058660388) (lf 130307497435301) (lf 130307497435301)) (node (lf 3506539) (lf 972862187813208090) (lf 3506539) (lf 3506539))) (node (node (lf 11476983971) (lf 1026915279751774252) (lf 11476983971) (lf 11476983971)) (node (lf 1477229061188665352) (lf 8486529200181396406336) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 811091) (lf 666609712007053320) (lf 811091) (lf 811091)) (node (lf 116553870114827) (lf 7969885249331675054128) (lf 116553870114827) (lf 116553870114827)))) (node (node (node (lf 2751537157) (lf 819740897712701468) (lf 2751537157) (lf 2751537157)) (node (lf 4228243499) (lf 112155286896692) (lf 4228243499) (lf 4228243499)) (node (lf 52232641470535) (lf 8456634458) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162383) (lf 909834881834975240) (lf 3162383) (lf 3162383))) (node (node (lf 10403094675) (lf 85770363420700) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669463) (lf 100060390441014) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825498701855) (lf 1130514567077117972) (lf 69825498701855) (lf 69825498701855)) (node (lf 3342663) (lf 6494001592850987663380) (lf 3342663) (lf 3342663))) (node (node (lf 1286173) (lf 105560230330408) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 1008918473160097850) (lf 13356277955) (lf 13356277955)) (node (lf 15503777959) (lf 1130522264866586662) (lf 15503777959) (lf 15503777959)) (node (lf 3375481) (lf 118759604551712) (lf 3375481) (lf 3375481))) (node (node (lf 125355869642914) (lf 963864884029112364) (lf 125355869642914) (lf 125355869642914)) (node (lf 13624688778) (lf 116556688949320) (lf 13624688778) (lf 13624688778)) (node (lf 1859795) (lf 792714901499052040) (lf 1859795) (lf 1859795)) (node (lf 100064886734902) (lf 1071975470918910040) (lf 100064886734902) (lf 100064886734902))))) (node (node (node (node (lf 286739) (lf 9329049658) (lf 286739) (lf 286739)) (node (lf 22542605918217) (lf 963864885774172204) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854107422429315212) (lf 954875277229064268) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712130743) (lf 91262015504392) (lf 16712130743) (lf 16712130743))) (node (node (lf 81000834017446539126980612) (lf 8412535038512355262492) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055115281) (lf 112158642372660) (lf 26941055115281) (lf 26941055115281)) (node (lf 48934106603593) (lf 137999715434504) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227941) (lf 7010429357724455305228) (lf 3227941) (lf 3227941))) (node (node (lf 954848892909928580) (lf 1035922479140667432) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 532539) (lf 100064014434358) (lf 532539) (lf 532539)) (node (lf 1585320401457315872) (lf 137999044313114) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3359063) (lf 882787994900365334) (lf 3359063) (lf 3359063))) (node (node (lf 4228112407) (lf 1008923970718318632) (lf 4228112407) (lf 4228112407)) (node (lf 125908377247941) (lf 7114276922) (lf 125908377247941) (lf 125908377247941)) (node (lf 1957999) (lf 138001461477438) (lf 1957999) (lf 1957999)) (node (lf 954848888546885643) (lf 7969885242734605287460) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 1597587) (lf 9060728922) (lf 1597587) (lf 1597587)) (node (lf 94569476931722) (lf 1026920777309929524) (lf 94569476931722) (lf 94569476931722)) (node (lf 6107619411) (lf 1035944469642133588) (lf 6107619411) (lf 6107619411)) (node (lf 137455329968348) (lf 882796790993436680) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 647215) (lf 864776895194464284) (lf 647215) (lf 647215)) (node (lf 105564995960976) (lf 1117010363385823284) (lf 105564995960976) (lf 105564995960976)) (node (lf 6510288969) (lf 138003608223752) (lf 6510288969) (lf 6510288969)) (node (lf 3391789) (lf 972854491231813644) (lf 3391789) (lf 3391789))) (node (node (lf 1543675913) (lf 7113965608) (lf 1543675913) (lf 1543675913)) (node (lf 69823216672815) (lf 100064014712886) (lf 69823216672815) (lf 69823216672815)) (node (lf 55531981545509) (lf 138000520839200) (lf 55531981545509) (lf 55531981545509)) (node (lf 3424613) (lf 999900282413105174) (lf 3424613) (lf 3424613))) (node (node (lf 87046201075363972919820304) (lf 126452293746728) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98531217821735768159698950) (lf 8456585274) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958118) (lf 1130534361507938372) (lf 1958118) (lf 1958118)) (node (lf 94567328596012) (lf 7969876236634862157862) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 11074183301) (lf 85770363011100) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 8456192052) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510599237829) (lf 1026938371241181270) (lf 121510599237829) (lf 121510599237829)) (node (lf 3514795) (lf 999895880608120840) (lf 3514795) (lf 3514795))) (node (node (lf 2214731785) (lf 954848890023739420) (lf 2214731785) (lf 2214731785)) (node (lf 11437260579116744491030) (lf 1117018059967332404) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101305045) (lf 1130534357749841932) (lf 15101305045) (lf 15101305045)) (node (lf 3244351) (lf 747678904554356756) (lf 3244351) (lf 3244351))) (node (node (lf 50031738724379) (lf 6040272936) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356162593) (lf 117653516124218) (lf 35738356162593) (lf 35738356162593)) (node (lf 65427854647335) (lf 1130514568150859812) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342703) (lf 747687700647411744) (lf 3342703) (lf 3342703))) (node (node (lf 15235113123) (lf 1116987273641361452) (lf 15235113123) (lf 15235113123)) (node (lf 50032947060803) (lf 1035933475868033088) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023669) (lf 765688905285599240) (lf 2023669) (lf 2023669)) (node (lf 125351036878859) (lf 972881985465417790) (lf 125351036878859) (lf 125351036878859)))) (node (node (node (lf 40134926016521) (lf 954848888547082268) (lf 40134926016521) (lf 40134926016521)) (node (lf 7449600047) (lf 123151745351732) (lf 7449600047) (lf 7449600047)) (node (lf 122610110881991) (lf 1035951067114553440) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293455) (lf 909835981346619400) (lf 3293455) (lf 3293455))) (node (node (lf 12013723795) (lf 1026906484464451612) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322647) (lf 1008906378532044854) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825364451359) (lf 1130534358286712852) (lf 69825364451359) (lf 69825364451359)) (node (lf 3490121) (lf 8191102047635353419796) (lf 3490121) (lf 3490121))) (node (node (lf 15944730714125) (lf 116553870278696) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 116554273030202) (lf 13624729795) (lf 13624729795)) (node (lf 16711999717) (lf 138001058709546) (lf 16711999717) (lf 16711999717)) (node (lf 3473785) (lf 972885277557686304) (lf 3473785) (lf 3473785))) (node (node (lf 125355869642884) (lf 1035922479140782124) (lf 125355869642884) (lf 125355869642884)) (node (lf 182524098199564) (lf 1117010363385823304) (lf 182524098199564) (lf 182524098199564)) (node (lf 2040053) (lf 891794094777597960) (lf 2040053) (lf 2040053)) (node (lf 112155286781963) (lf 8781541999571487998020) (lf 112155286781963) (lf 112155286781963))))) (node (node (node (node (lf 1106053) (lf 9329164346) (lf 1106053) (lf 1106053)) (node (lf 1333091880732508168) (lf 1026915280557473836) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 6375989319) (lf 1008918473160212556) (lf 6375989319) (lf 6375989319)) (node (lf 2039929) (lf 108856349032456) (lf 2039929) (lf 2039929))) (node (node (lf 112711552835717) (lf 819740902544556060) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416572945) (lf 1026937269984591924) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526963769431) (lf 138000520839176) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260711) (lf 7969660049559096819724) (lf 3260711) (lf 3260711))) (node (node (lf 5838725143) (lf 94566456066088) (lf 5838725143) (lf 5838725143)) (node (lf 532533) (lf 7896161326730020814902) (lf 532533) (lf 532533)) (node (lf 15101305049) (lf 1130500273828397082) (lf 15101305049) (lf 15101305049)) (node (lf 3440987) (lf 6493992586751244533782) (lf 3440987) (lf 3440987))) (node (node (lf 12819095707) (lf 126450683035688) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276964839618) (lf 1026943867054456890) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 62129856929839) (lf 138003608961118) (lf 62129856929839) (lf 62129856929839)) (node (lf 85769020735495) (lf 828755801064947750) (lf 85769020735495) (lf 85769020735495)))) (node (node (node (lf 872488965) (lf 8456585223) (lf 872488965) (lf 872488965)) (node (lf 3288703019) (lf 100064014286900) (lf 3288703019) (lf 3288703019)) (node (lf 14430134467) (lf 116556689129556) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884563509310) (lf 1071947978161569800) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1302673) (lf 8265006121918684200988) (lf 1302673) (lf 1302673)) (node (lf 3959857203) (lf 126450683035700) (lf 3959857203) (lf 3959857203)) (node (lf 136903762043093) (lf 1130485979237498892) (lf 136903762043093) (lf 136903762043093)) (node (lf 3260721) (lf 7969876222341210996748) (lf 3260721) (lf 3260721))) (node (node (lf 5972877321) (lf 100059450884136) (lf 5972877321) (lf 5972877321)) (node (lf 96114251527134608588390430) (lf 954868679756480570) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 195719848296484) (lf 138001997414432) (lf 195719848296484) (lf 195719848296484)) (node (lf 3408231) (lf 8191237156723686408214) (lf 3408231) (lf 3408231))) (node (node (lf 6644080675) (lf 819749693805723692) (lf 6644080675) (lf 6644080675)) (node (lf 126458200121478) (lf 105561572573248) (lf 126458200121478) (lf 126458200121478)) (node (lf 16040902830) (lf 1130525565549002822) (lf 16040902830) (lf 16040902830)) (node (lf 94565113888779) (lf 891813892698193962) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 73735) (lf 7084324429206577840156) (lf 73735) (lf 73735)) (node (lf 1062944631225090188) (lf 105559156588596) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834406084) (lf 1026943867054456922) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211529) (lf 108863999754248) (lf 3211529) (lf 3211529))) (node (node (lf 1187981) (lf 963856088204754972) (lf 1187981) (lf 1187981)) (node (lf 11437512784544503480342) (lf 126452293746740) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14832803997) (lf 1130494775867523092) (lf 14832803997) (lf 14832803997)) (node (lf 3547567) (lf 972858889278324756) (lf 3547567) (lf 3547567))) (node (node (lf 85232590831888008332066826) (lf 7516667944) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953567416) (lf 126450682888250) (lf 12953567416) (lf 12953567416)) (node (lf 16040911075) (lf 1130500274633703462) (lf 16040911075) (lf 16040911075)) (node (lf 3457393) (lf 792724797103849504) (lf 3457393) (lf 3457393))) (node (node (lf 55528357437477) (lf 7896026213243641315372) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979607107) (lf 112157300195400) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007219) (lf 891789696731021320) (lf 2007219) (lf 2007219)) (node (lf 9329000500) (lf 972885284000301124) (lf 9329000500) (lf 9329000500)))) (node (node (node (lf 106507) (lf 1026906483658752028) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 7516782644) (lf 16040468655) (lf 16040468655)) (node (lf 122609976631495) (lf 123153758945376) (lf 122609976631495) (lf 122609976631495)) (node (lf 3277079) (lf 972888576092618760) (lf 3277079) (lf 3277079))) (node (node (lf 7748434236364146507923) (lf 1116978477548830748) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 100064014319670) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 105785658228184424395685918) (lf 1130494776001740822) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3260747) (lf 882806691967041556) (lf 3260747) (lf 3260747))) (node (node (lf 120956816408724) (lf 954875276826345512) (lf 120956816408724) (lf 120956816408724)) (node (lf 42336097181763) (lf 1117009263874179130) (lf 42336097181763) (lf 42336097181763)) (node (lf 2031846) (lf 1130514568553513002) (lf 2031846) (lf 2031846)) (node (lf 3416479) (lf 999917870841004064) (lf 3416479) (lf 3416479))) (node (node (lf 88859811084653856798556166) (lf 94566456180780) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832738507) (lf 8456454216) (lf 14832738507) (lf 14832738507)) (node (lf 8523817079) (lf 82465519747080) (lf 8523817079) (lf 8523817079)) (lf 117657073008698)))) (node (node (node (node (lf 1597573) (lf 123154631229512) (lf 1597573) (lf 1597573)) (node (lf 32438747488291) (lf 1035922480751755308) (lf 32438747488291) (lf 32438747488291)) (node (lf 1835212) (lf 8486466160781729382484) (lf 1835212) (lf 1835212)) (node (lf 25233924184) (lf 765702099425329160) (lf 25233924184) (lf 25233924184))) (node (node (lf 7527046280383705464964) (lf 963856087936090140) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91882494582086001678942224) (lf 1117009263874179124) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8120901719) (lf 134703328296968) (lf 8120901719) (lf 8120901719)) (node (lf 3408169) (lf 6272568601973985820684) (lf 3408169) (lf 3408169))) (node (node (lf 118209782145171) (lf 4832264232) (lf 118209782145171) (lf 118209782145171)) (node (lf 434205) (lf 954863185017077814) (lf 434205) (lf 434205)) (node (lf 7181492323) (lf 1130512368456482842) (lf 7181492323) (lf 7181492323)) (node (lf 3318163) (lf 7969741119849947774998) (lf 3318163) (lf 3318163))) (node (node (lf 14966841503) (lf 1035951066443415592) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172895966150788) (lf 1117015860944044090) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826438324327) (lf 1130514569895690302) (lf 69826438324327) (lf 69826438324327)) (node (lf 3892641799) (lf 855785095410728998) (lf 3892641799) (lf 3892641799)))) (node (node (node (lf 1409392645) (lf 819740897712603164) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 117653516009524) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531272257522515988) (lf 117654858448982) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3227907) (lf 972870983906312200) (lf 3227907) (lf 3227907))) (node (node (lf 1302663) (lf 954848888547246108) (lf 1302663) (lf 1302663)) (node (lf 100067571941522) (lf 8456454196) (lf 100067571941522) (lf 100067571941522)) (node (lf 123159866687700) (lf 1130494775330652172) (lf 123159866687700) (lf 123159866687700)) (node (lf 3506485) (lf 7305586274501646270484) (lf 3506485) (lf 3506485))) (node (node (lf 5972959241) (lf 1026920777309929512) (lf 5972959241) (lf 5972959241)) (node (lf 864796144030826654) (lf 1026926274868150330) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 125909316706469) (lf 138004682096672) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359083) (lf 8191327228716233981974) (lf 3359083) (lf 3359083))) (node (node (lf 11208532131) (lf 954857684640104492) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964745) (lf 105561572720704) (lf 48933166964745) (lf 48933166964745)) (node (lf 24696987696) (lf 1130534361910591562) (lf 24696987696) (lf 24696987696)) (node (lf 105557411659787) (lf 891813893100847152) (lf 105557411659787) (lf 105557411659787)))) (node (node (node (lf 1237127) (lf 774704903854850076) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 105560230330420) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834291348) (lf 126450951569498) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3244301) (lf 130854232637448) (lf 3244301) (lf 3244301))) (node (node (lf 1812111379) (lf 9150548916650155622428) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091751) (lf 136347495825460) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690034767) (lf 1103486372243030036) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162439) (lf 6493992585651732906004) (lf 3162439) (lf 3162439))) (node (node (lf 711654513434574986) (lf 105559156588584) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4765294659) (lf 8456306746) (lf 4765294659) (lf 4765294659)) (node (lf 16040911047) (lf 1130511269750145062) (lf 16040911047) (lf 16040911047)) (node (lf 3359091) (lf 104465953177632) (lf 3359091) (lf 3359091))) (node (node (lf 88255274378863047984037892) (lf 819749698637578284) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291233317385788735498) (lf 1035944469373550664) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023603) (lf 693635708220506120) (lf 2023603) (lf 2023603)) (node (lf 136347495333899) (lf 972886383511928902) (lf 136347495333899) (lf 136347495333899)))) (node (node (node (lf 1155211) (lf 1116978477548339228) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 963882476215304244) (lf 12819226791) (lf 12819226791)) (node (lf 9076798002144061571270) (lf 137998104625160) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3522841) (lf 5534689831825006821388) (lf 3522841) (lf 3522841))) (node (node (lf 5704687637) (lf 94561892663336) (lf 5704687637) (lf 5704687637)) (node (lf 12886417590) (lf 864791190053584950) (lf 12886417590) (lf 12886417590)) (node (lf 123160269340830) (lf 1130507970141470742) (lf 123160269340830) (lf 123160269340830)) (node (lf 3457357) (lf 999900282278887444) (lf 3457357) (lf 3457357))) (node (node (lf 1302559) (lf 963886874261880872) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 1035945568885194810) (lf 55531042054213) (lf 55531042054213)) (node (lf 1630363545429098538) (lf 138001058758704) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3441023) (lf 8781415881189735350308) (lf 3441023) (lf 3441023))) (node (node (lf 127005875298467) (lf 8412580083304722071596) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713566560397) (lf 1117015860944044104) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800679) (lf 101165136265224) (lf 8523800679) (lf 8523800679)) (lf 125351036928011))))))
set_option maxRecDepth 524288 in
private def p32869 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa74872c65d13471dd435a485f810a031235cd0cd03de09fc030862b05be0d041a38203069202ec0bf819f032e00c40d881bf02f20f9c35c89a31a5e345c6618d451ada362c6c3816b098e08ec42f49a380b2268c87290ef046a08e465e50e580b2353c87890e8934718ac0bc8cc11a8634546968d771af608fc0b584c710bd1ae60cd80bb03de439467c400784fe018400381bf13461ae40cd90f8a1ff1d9433a496997aa2f442cf8bcc92cf259c4b5859312d143f633a90fb8eca19aa87cccfd193604cc69846b984fe352c03f806101890a8633782a10c8e1ae287bc005075543d62bd8d06a1e701e403d8d14a183012c0f2400784fe01fc0308007068e0b7c6a580c48f6734540c48cf8800f066c0038cf51a5204cc64740078336001c6978cfb0266325a003d08b04fe01fc87180070f6606d40cb819b033e05fc314825300c208d44d190c0a1db11a408d50c180fe33f402c90ef2156364a6a3c27f00c2268e16f82028f6709fc030820305be35ba003c62904fe01fc8718253211600740168031216e1ecc6a380b702fe067c04f809b07ce0fa40b380070336268a003c02d216e06c4314827f21c6094c03d826921da016400390f11a2e362c6c380e10836131c2bd83dd2182055a341c74b0d0543c61098235194e43be134807b082a15ec50982230d4e18f433480b101a6343c2638d3c800f35146888d291aa2353c07080d3000d351e13f834705be351c6bf8213193543b6314827f21c6094c872834705be0bb467e50e5805a42dc018819f03360f9c67d8cf519e2341c68582350af6131c50949a3a1ca33e23d9c62904fe01fc871825300c2422c3d982df03fe439c4d190eb1add352e05b907c9347439c018801d00fe18a42f085d1125e035c04f8405076a25d42a48d4b03b6268a6a5cd4b191e0ef46a650eb843a256c2cf8952a1cf244448b859f121d1ece01690b700620074314827f00fe438c129834121120d1c1a4809f013605fc0cf819b07d2059c1f390e719f633e46798d0b19ea33c4683826300f6034c20d84c7046a1ecc84c50e78c52094c02c90e521ce43a6134807b1b0e353c69c8dbd046a034c20d9098a1cf15ec488831312a943966968d6d1a2a35ec6bb80d304c601e407080078836131c00350e3838e08c2870c1b500f610141fd8daf1b7e011c1b08014a1bf076462150dd86a20b7c1a05039858e0d2481c50db86a2436685d80c4a1af097c02d80b1213219ac1a4864106821a5416381f4a1ab09fc1a3834505be0d6a869c27f05ed40e614e903903e943463b98690a19f1dd434050cd8c52432e12a8259010609ec86350c984b2431e0e08230a18b1dcc36f50c381621bde34086438eea19a2003c1570d021a0c31e86430cd21bdc058800707b1422e8458d98a1831a0c3a586f682c302040b05095a12a05ac03f8ccea17f0d041a3827506b542ee2f285d900be018417b908ca117422c06090baa17b02dc154508ba11642ee69f8cb12176066c85c50bb868e0b8485cc1331a1942de0cb9004a117030c8458d3f196204e40998cef1a1a42d60728122a1170b8484550b38cee42c63a58696a15f0fa41ec50ad8ef61d7a0f7c08303dd42ae1fd83e2a153191c34c50a78efa42963bb8740a1470b8409150a184ea0354062509f8d3202c4323866e83df09ec11641e783ce00740f7509b8102426a84ec1b903e9426e0768164a1330a7484bc0b10d661dcc333509582ce05a40b58cef199e424e024809aa123105c209908f9b72410c6df508d817e03041a3508b9a1a34fc0998cb0a11302dc843c0b9068d4216030908384fe42060df8202a0ff114c086475780c209fc0df82048c9b19343ab507d86b60d12329c5f70ca618d283dc4e10a1541e600f803103c940160408164868717dc80243418686030c1a05077850616da364c4ad2099194632886c8a0eb17cc25b8626839707240e585ec8c9f1c2c30e864f0ee1194e32987788bf317e430c50738bee18da838c7690d771ddc35d46538ca61d9c30e506f833e140a836c60f0bde0bf4313506b8bee1872834d0330065419e383843e942f0a6450b50658c0618da361c77b0d85418e28590618e0a1ddc391505f885e132a82ec42b087d0b4e08c82d28e0f1db4383467d8c9e19f282dc071093a3812325c64b0d8e0b4a82cc7030e1f1dec38750578c12126482ac11908d5414e2f085d32029414613c822aa09f18cc2dc87790ef61d42826c6190a161dac3b68724a097123c824c4290879411e00d802f073111de23d847701ed41160748106a08702141b783e6a0830394083503f8ab217b281ec107005a07aa81dc29f20731a4481bc7730d6540d603183b50ac715642b185eca067070c0e285eca063018c1da502f80c60eca816c08507cd40ae30684fc8a1b138428650298b1618ba813c5790ae6182c313502584ee16d21f0c08507c1121e2ec84831701120624385dd0901408e289862ea043109c05b8500a03f329c2638caea03702141b4901aa03b018c1b383b4a0370fd41f050198b16405e2f185d5202b1364317501384fa08b2808c7690e5b1ddc396500f8bc61754806c58b20171344317500987a61332803c0eb01ea05da802c61b0c6a400e3b390018ef61de20afc0f502bd3ffe2fe861c9ffb10cc21a80328b2f16542cb80b09ff7071c13c820a9ff313747fbc42f0991) (ReplayFast.packedGroup 6 0x46161958af2a307089c35487650d2a460688a917f8a9616ba8bec60109c618da8bdd1491b3d45e66cf84151b4945be040916ea2ef065c1a3516f845e08b401680c32009426e0ca909aa2230204073817302c541f6099812f19a91de63bd877920e50a26144916ea03f34542bd8d2085130a1c1448007008a356c1088c9a93fb407c644428985120a0c022828720f913be0a884ef1a490a5e2b085b685130a0c02281ef050e17642f1817f032e066c0cf85b721e60d6c888856b0682122416389fd1b22365c1448917121213ac4834289882e0a2414b8cfd1a3211a407090fc93fb28144fe89fb09d6365a876c25d04be355235cc0591af635d435c819121d90116022828721ce01d28a6c417082645328bac4eb1a1545ce0cd82e1068d45c607390b6a2df23fc18888faa2db0c4442a5093816e02ec8495161825a320a851c05f0336428a8acd15d1a59011602290e7850616ca509cd390306341a054c9f10622272a022d145015205fc12f805b03de439c509891113e208444728151192a32240dc9005044600b400d802f01b6039c35481e9205a320c3b28545194e18fc6508361008a0052873d14502fe422c12f81f100b607bc2f085d922be15ec8739147200a00b400d81e511ca45628a3d14719e2060467950e7a11607bc8a2915f0af605fc0f885e10bb2426c8b0818d030234f4646850508f60844873516183e217842ec8c891a42084482190e78ada439a8afc17f1a5a06040c18d15213633e28acd0e7122e152c2b68593208640ea8a2c2870c79169e02d866d0d2e02c42d381faa1af088c05886430d4d287e18889d0909b21348a28cc08c8f141428086418a2a121231ed159211601d43cb915f0c7a105420c86868c7b422c03a879722b2457c069805b04c6001c86b8c9500f602c431c86690cde18f432386a70de61d348b68641047231fc03f91608c83016c845826300f602c433586410d2a19a431e86a7037217842ec82230af6329c34390430a9a15b450f81fb0b260b1c150834906814586472807b04c6012c8b082912156329c2bd85a90a961534652806301ae027c1da83e906ba0f6a8b0c1b900f645828b6c1b900f6098c11990cd22c3088c2bd90ab194d435e041827b045a08c411990cd048e00b40d888e5216e435c03c8c88a2bf034c108915f010609ec1168231219a008c0168031216e45848ad807922d704cc6785161882a106c1f38dbd01ae067c062515fa2c2457c20a841922ce45a60998d06a2cf410c8b2c1331a09458e6bb90431ae9458603d915ca2bf0844069863922bb04cc67c463980b6098c058866b0c821a5433386390d6606e488a909d21ae152c16390eb068226cc1a485990545456603a805b2116098c00385e10bb22f2c646821122b234e4821856d1a6e10642a687a5135626bc8ad85931a5a43ac84b515980b6098c03e84150162199c33586390c821acc34a91591a5a456e041827b045a08c411981b121ad456602d82630af6427488a89b3058e16641a083490545455e1f1914907d200dc0465155837215340fd515180b642740fc854d1ae944363b2869491cb08341088c8e909b08fc11c8d428f2f066c1708347017a09ec02f87971a5a048c0728cd90272325232cc7650cb11e5e84d87971a1e426c02f812301ca334c09c8c888f2f426c02f862b024604a401780e507ce05dc47287971906213467348e5991a34e4426c2110af625544cc814f10991e5e0b481390276329c655857b08e2407c4724687994e410c6524075a116098c003915500ea454402f819b05c20d041a38349017a09ec6aa81232136344c6958181229e18ac01780e507ce335c0bb8d6502d215ec3cb88e50162131c3338d690c7214043438507035d01d603a807900f6344c6aa8197221945560688c92a2a3001c67b91511a55454e2bd8d64a2a304cc649514f882a10648a6cd652086358a87ec059016243f408d514b81a203348558c7ea293021482183e307f633225e5c0d301a232324b4cbcb12d216645e95147830606246875145846a32f28a1cd650a9a36c2872d0e5011d45063ba865ca12f425c14f513fa15632fa89ec2c7213944ee6898d210a9a410c68f50ad8a661734856872aa273035c89bc04b013544d603e913500b6066c8838d7b031a44dc05890990cd60d2432083410d2a0b1c0fc51378336441c6bd84c7031a01f402d9133016244d60688c94a26708cc03e805b0cd219ac31e86410d021bcc34a81f903ee0b1c007801321120d1c0ab83d9017a059c1f4808901423302898c07b00b606e488a82230d2644be3ba86a6a1f743ec34a512d80b6445281dcd65194e4454068903aa25706040b580b1011a44a633387730cb5449e5d485931749449620a84191b61192637380b10c9219c287bc6910d3218e432386550dca43da891c641224319ac058511f8162199c33586390c82195437190f7a1ee01ca88ec7650dc5446e34c871f0dc9446602d805d1ac5445e0d88230a22b06e40fb51138a9a0d8c1d750ab80fe42aa888c5e50bb20bdc1ad8340a21f0d8c23483aea21b401413d910b805a08c2884c27b0461441e23d8504a20b105420c91039b0e410c6c251018af60d8c26383dea1f3410c6db46b981b6038485b8d14800f422c00386b906b60d0417690f8a1e3347c8218d20a1df26c410e895685430a8405850e98116)) (q (ReplayFast.packedGroup 6 0x51c26f817f018602ec02b91ed0162199c3b9865b23de32dc01b919f19a2039c0b18167011a022c1f4823307c645bc6838cf90af6420a1e8d09b19e602ec01780db01ce0f9c00a8cd11a0e0f440b8808ca3df426c6799111027233428f6c07b00ee33e48f5d1d1196d47a620984171a0e410c68251e7832e0b2c8f151e5832e478e0998d32a3c336041658cfaa3bf09940dc807b0cda1a5c05881fb0a9616842db90911b89477613a9176a18f40dc5a14643802a02c4321863a8d571c7c3554d459a8a35b404190c68da71b3c36987650e3e1a5433781fb0162152c20d9025212147668ec8d26a38f07048e351db87ce353a8ecc30d1af9475e1388d54a3ab039485146e78daa1b9a8e9c351055d474603f82450459473e188889aa25344a405851cd8cd202c237bc30d01621bdc0aa51cb9ada0c346c051c98106465a8e3c083048608ba8cfc12f233d351e0df8d46890f142424351c581ca017c0cd8122a3870c340aa51c1819e03246978d29226e32ea8dfc6590cbd46f61868220a37729ec1888b5ea373137463551b7832e09d41a251b5885610f28d9c07b044146c618b8a3aa35f2b641888baaa35b201c05851aba00a039c0be4837810218ac00d804f009620da8d2c311175d20e641c8a48a3170c4c5245175862227c2871c271046120e61878a5e8d170c4418b8b4289bf015c0d5909b0102011416391930bca17648c58349234a030c0bf819703320bec871806d22ea319441c91ab027204cc668919b1a1633e4073826702c60cdc0b386d30e3e19bc34580b109be06ba8d5c057213602046798d331a7a34b4097826719aa0cdc07386d302c61c7c0b391a98cde198c0588413082e455c69c5175832e06648d48d331a7a18c48ba8d3ea353426c0cb81990266466c685863122ea34328d2c1ab20fb4014073909b20fa33448cfc13919e5462e0d5909b008a17942ec918b05ea0bdc0cb827f0689462e0d5909b22d714248d48486835701148c981ab1a2e343c64482111a32344c171916a88c7158414085b68357322423191892316346c8cf8cd32326017c07291a5018609cc13b81251a26349c1078d0f1a2204fc0c2804f1a46043423884b5035634928d2d19f19a603948c9862b234a344c1078d11009e041c0bc80d50ba3092c1564463808a118c2e8918b234a17942ec82f32353189418251a5808a0b8c68c518b99e204cc68745d184ea343c1a2819b22d5118e2e88d230c5617642f182751a1e0d140cd819f19e23494241851908c517468cf8cd3232618ac2e885e31a3603648d28d132316083c13580e51a22013c086810708ae059c2a281e703d608cc1258243036232e468a90f3019200dc111808b234f1aac38f8662a34b09cc15751a18622229a89bc07f01aa092c89b519fa31e32228cbc1c704f208c28c7c1391a1d42368468a9b01fa21ea846c0fb01fe233a69dc6ab002a1c7c3224c75a136423247ac27304051a863ac86a0906f05f40b148078e9619b2284c50919e604fc6434509826e04d464644879a1234ec0998caa88c7118c2848c46808b121c8d28487008a0cb48d0463d8c4a0c020d5cd0f08c2464c315826f0c62106c41c883718ea14240d381ab1a4623d4058847302f219ac68f90ab0eca34843718c8906c601c41d44487808a40dc8c68325175e201c243863d19e2463c0728123033a467c692518f890e18f4678862b0ba2178c66991a71a4a06748c78b9b09fa11c422c8d23094a2dca8c7c807232e2dcc8c78128a32f18ac0bb9196a34f18f45d78045206e4634192919f8c6245d4693519781fa229a8c7c62b0ba2178c8c7517586b242fe13b85b28c7b426c2438baf008a18f40739005018642360cc8d0b0c62420e2d98d0c8c7b121c84d862b0ba2178c31e845921060c048cb5083971e2ebc25b84bb170213f48ba463d96e6426c2438cd101fe2922243c045206e46341929193090e469c687448795e604645c08113171e2ebc2f1863d01ce40140cc8357090e0c0425c8b59173601c42708cae8c7b18f466a8133190518f65248af302322e0431585d10bc603e407f8b7308b212dc1808356808b4234022919b1a36363c089863d233e338231ecb8f175e178c07390050332368c27584e11702121c5cd84b90601011685f908d15e629241a091931016201c022863d0c56334c0bb80fb114d011631491711a3246a468b90831a22075410680451a26094c13f90e2a10745c48d48d17210646ac68951a986a20d02846d08d234b0c4451951998bee186a846c30f233242346c790bfa17e065c68c508da3264694846835123520d1c13f828300ea46b48b8863ca35b345c8d5c211191146a68d281970336343c67891a7826632228d2d19b1a6604cc64e51a3850e0d6203ac0751aad46661888a5e8e2b1ddc38a463da1360d440cb83470506466408a907d0c7a325a8ccccf3233204e464351a186222b728cfc12d1a651dae3b6876aa33b19bc058519b9a36426c67f5199a332066c84d82e102460394669519999e245c4668519799fa465684d8d188e271c4c39487828e0b1ddc382519392aa0c444975191862225528c3c3e71b3d46161188d70a06f0d248c39185175d1a9635290370539463e25a8458a31b461c5a1518b9a26346c2f285d919e20bec165918715e546261a88d18a30f461c193832d17a5461e59783291609) (ReplayFast.packedGroup 6 0x176417d80c30b2e40dc8ef90830b4e082c678807904d6033c0bf80570b421a6438f866f01620f5420c91671a0d168613581f5064e0cac4ad459780ca067467b85a7041633c403c819f19fe09ac67980cf0bca176417d817f0186015c2cb81f70a9616842db8cfb1a1a153468290431a0e105405886670cd21dcc3ba865b0d4e174467c830d0af6089a2d0c5a7041633c403c8cff02fe0a1c1ac918d0d2e34342d087608b4f030c05d81b1037208c467c459780ae01940ce819f19fe082c6788cf719e6033c2d3807904d617942ec82fb02fe030c34c86910e3e1dcc33786b30c8a47841ac82a3231a165c8414645833a019467980cf041633c403c8cf7033e33fc135817f00ae1a6438f866f01621a543b286cf0d52198c06185d119f206e41868335044e168c84145d184160674678807919e6033c06180bb045a47441198837196d169e03c826b02fe030c05d8c750d321a5438f87650cde1b3c0588333061a33e4118803107ce341c20a908280cb17942ec8113026647fc3228065064a0bec1928113041606840bf82cb04d6169c2e880e10226015c8fe84870d321c7c33c811b08c2467a65ec415083232f2858d1f9016117461058d0e8b4f082c687820f04220b2c135817f0186015c03c8d2f0ba247dc0dc830d15ee0ccc36786d10eca1d2c34a85a703f6445c69f40658266019469949698af635c23b0c26d00ae034405886670cd61dcc3b286b30d2a0a8c0fb85910a9625a234bc0c30b65019609986771a7a47fc1058d0f0d2e01941058d0f00f205fc0618d3106a234bc06891f11a5e106c8ad86391a591a5e05b80c3042234c48e98d2e8c8b04cc10586970cee19146874677833e34ca322c34923fe04cc05b80c3241604cc34b8d3d0692019469943b38eee1d842e64065a3fe04cc0618341058e019413691f080cb015c07086771a72131c209807902fe02fc8fe86990e3e19bc32286790d0a02c408d815717960194230846902ce34dc8e081b307660d7400a467782fe030c05d904307ce34dc01884690462046c696867704ca42c484e4697869247fc0998113041617942ec832505960bec9038d0f0d2e483c909c94524230ca449b520f816e030c10882af1b151a5e165826b02261a5c243520d8466088234bc0e102fe02dc06180570a2a13f4230811b0cee1d2c34b91fd241708441578d2ea40f0c94089820b09b606828efd1df240b0c9c1958b9495ff2bfc5df832d167547be1868332a30b030c05d81b1037246128cfc51509f920de01b8836a22f152c2db483782d6022a1e8cd7d238e354a105c3d1041647fc8e49205222e47bc41b511780f601dc03e8cc119ab42ac6bb4837a392082c41b81331a5920de1058197213605fc05d8057222e467c0998d33240e3354133803701ce02c40b1866702ce1dcc32d808b046608ec41b8d28a22f032488b520984ce09746c052079976444466a5117828e137c06180cf197642ac88b8d38906f06fc41b81e4a40b082c0cc91faa407030c20884151b6e37142b5c56b0b6d48062bd8dbca3ff04cc69551ef88360a5c84851ed84de35f288bc57b23e1350e8e487e91a8542060998d388fd3030c05f908084170f440a384df0332065c84d817f00ae33dc6798cff1a16472406791e919f201ec13380b10cd61d9437187e9058e082c683857b222d082e06180bf0176015c82183e71a0a00c41ae83690416340c2a591e7877a0eaa8d4c54b04091fa684d81991a1647a40cb8cff07a233dc8e48cf904ce33cc067817f00ae01ec058866d0e961b443f48cfb069e0cdc3189117852e34323f4d09b0332342c8f4819719fe0f4467b91c919f2099c67980cf02fe015c03d80b10cda1d2c36880c3210605fc05b80c30c620cdc369c349055d0a5e061829687a3051c26f8199032e426c0bf80c30176015c2f285d903e20bec8f386d319e633fc68580cf04d647a43f491ed23de02c465b86670cd219ac01b87730eea1d9432d863b0d2a31d41078cf5238e33e40dc83d103f6058c2a581670b6e022c686821d0c622bda63ac0c3017642740fa911719f11fa684d81970da633fc1358cf3019e479c2f285d903e20bec0a384df00ae0d6467d8211069e1fa463a46d38da646a48f2c0cf179634ba8d4c6d3235208440998d2ea353479c0cc909b02fe02ec02b91e504d6467c0998cd51a7a44440738cbb02c601dc0b391fd0d321c7c8d451fd818602ec84e81f5222e34b2369c1990da647ee0998d3ca3eb106c84846d38da647948f3909b032e17942ec81f105f604cc8fa8944a1f743ec0fc51f5818647d28efcb2906522bb2369c0c3016e1b4c1574cbd9a72410c69b46d3841e17448f3819902fe030c05d80570692479413591df23f6350c6a891d1046232f40d885b300ee1b4c6a98631066d47ee0cc91c71af6471c0bf80b701860ab42d9824b1afa330420d863100ee02c419b91f98cda1d2c36851f79a5a471c69445d1816e030c06780c91a52174465d51df84d6479c0a384df033205fc061805723be1d2c3688337026634f48fac63123e316cc69f51e7a3ce47c28f9c0b701860aba8f8c14709be065c84d805719e633fc067826b23e20d648f08211069e31d43f5832d103131d684d8cf3032e33fc1a781991a1647a40bf80c3213208cc8b78cf9043a31d45a451f1a136066468591e9032e33fc1358cf3019e))) (q (q (ReplayFast.packedGroup 6 0x2ec02b803b036a0054111835d0fd315ec8c3459b80ca472406180bb0c5216cc003835910c6259c2cd834f053236946b88d8f0fd200c40df83e704a6367c2bd89108fd3019406180bf04060b8c8f4459b80ca030c2d9800706b2218c4b391c9106e082c31487e90b36349c6be90f104a606fc03280c3017e080c6cc82e32171166e1058065239243cc0bf80c3017e02ec02b859b2132084c5e882031a86463401881bf0af6476a5e8c20b00ca4724879817f00ae166c058866d0e961b4416383370666164c0d5830d1ade0b8c8b547e9841601948e490f302fe015c6d2859b0fd242622cdc5950b362f4a4b3c0c30b660a4c1488bd112ce36925e8c2910526251c1488293018616cc10580652392259c8ec486380ca030c2d9800706b2472443190ef17aa2d145e8821d1afa35c43188d7b22bb06748ae50efa3920d3c14690ef1ae1218e03291c9018616cc003883706b2082c0bf80570c5618a48f5834f22f6346c043816b02f2095443151eba1e60a845ea8b4517a2168c8ec8da4a2f70d3c6d291eb082a10648bd51eb869e082c03291c921e605fc02b90970fd3084c3f491e9826633fa8f3c13323a544968928db9082236fa8e9cda3033a33fa8e0c667016143e68558d9ea1e30d3c18689e08fd31fa46a45091852e01923f4cd8f05c61fa241bd20904c235c23b0d0f31a2a06e4331463d8826105c87845a78abe3612032c0c30b660192035c413082e367c8218d9c80cb01940cd806b0b2f165c136826f1ab9165e6b5826b1b4901ae2d380650336165c105817f018602ec02b806b1ad6349c69f8da51b8a424403c80b10cd61d9434a87611afa08c40d881c11aa6083c0fa813f058e366431e8dc28ec3082c693807902fe015c84880b10cd21dd43538681016e02ec18681b9044208cc84a815502b200042638dbf07c60fa48958645a156333a035c5a700ca066c2cb820b00d635a46d18d250c8a35ec1868761082a106440cd0f91b791d863228d7b0372082c692807902fe02ec02b80b10cd219ac3ba87650d4e1b8c113857b1b7a410c1f38db706ba0da42a691e71b5919161058d2500f205fc06180bf0176015c1188031036207041f38d511b7a083c20a86630a9615341da8db680d7169c032819b02fe015c20d883706b201ac40c8079016219ac3b286e30c8a1d846958d5d1aca355c8cfc631233d46161a78bbe8ec3030c8c287610422083c6a2518583360d6406180bb036206cc8c282311a8a18c46968d77233f0d3c2638bbe8ec3106c0bf805700f202c4336874b0e3a19ac3b286950cce1dcc359819b06b2198c0fa854d058e4704318919f0ec234e426391dea383152c20d817f018602fc05d8d9f1b3a35c46c084c7046208b4018823307720a7c230859909f1467e3188761069e467c8ef476180f2106c5df8761233f131c6c3481980ca066c1ac841b041605fc06180bb1a26346c6878d171a2a18c4108834f046220640d8876080d701940cd883706b2106c105817f00f601ac6898d1b1a1e345c0dc8211069e1d8241bc41b0b4e082c0bf80bb00ae20dc26f8d13233e43cc68a901f016215ec82183e70cd644ec68f835d06d21d9468e86e323cd467e105817f018602fc05d8057046247448e38031036232e46888077041e198c2a5854d076a347a41bc41b0b4e01940cd817f018602fc05d805700f202c4335866d0eca1d2c37186950e3a01ac32288371a5634cc69c8d2d23ee18c42638231041e13e401691fd08c20b1c09348378836169c0bf805700f202c433587650dc601ac322866d0e961c7433387730cb601940cd80c301764704318919f098e35dc11691d1046620dc66551c180f2030c05d8d71045a474411988371989467e0bf80b709ea141c21351678c62131c84fc3091729191606180bb00ae0f2c1f3803106ba0da41188d731aaa420c8b1406b8836169c0bf805700f202c4336874b0da219ac3b286950dc6199c3b9865b00ca066c05d864520860f8c1f383e906ba0da4855909f22ce01ac664816b22ad459e03c8d5f197e00f40b5808c80d701e402b854d222a0eac03583bd2256331a84fc0571a5634dc69a90838a9a479a322c17f0b42420c3228d9ea10718c4186834d066916862d08d3298eb15ec5c745a780ca066c2cb820b0186033c06880c91a1e34cc69e8d3f1a5e32ec8e890ab1a5a168669c830d0af6131c5c740658b2e0194105817f018602ec02b8cf119ee342c03c85a723d2168467c82310062070467a820f0d2e34341368c750cc6034406491eb19f531d605f854b0a9a0ed46824663a13e07da2d0c0650186420c0328cf704ca165c68591e9041633c42d08d070c8b131c2e8c57b06162e3a2d0c20b19e201e40bf80bb00ae410c1f38d0506ba0da42a68d03077a0eac37187650cd602c40678cf28b2f019410585e50bb2067c0ce82fb19fe33c467b85970422083c67d8cf5238e33e418686971a1a16840f98af70b3e2bca2d0c065033a33dc2cb821119f61a5c1058cf1033e33fc1078cf5238e33e418685a700f209ac67980cf02fe015c32285a10ba22ea2322cd0d0bc217641138ba50d4e15b43ba90430cd2341c20a80b08ba306740328cf70b2e084467d86971a1a082c678819f19fe083c67a91c719f20c342d08593174d16862f085d91a1a15b42bd90431a0d165e032819d19ee067c67f8cf30bca) (ReplayFast.packedGroup 6 0x367418686d29a9342e4431c0652392218c34b80c3029619dc8458269052e43746b748638d2e019414b814b10c60aa410591c921e605fc02b80b1212643740cd8d48a12719b43a5871d0cd21dd437986a70d0243cc0bf80b7212605640ab801122ca0c346ce8da5208645ac6cf51658cda1d2c38e86690eea1bcc6b891631af635f41ec863107d213d42838420a12705fc05b80bb02ce424c84a91651b3a34cc821816902d6367c6708cc50af601241ee83e90139459618686d3172a2e3c821915d8c62480284acd3f1b4a4254186823302b6003c11050939ae234b46bd8d7d0c62069c27a46718ce202c2112c30d0af60c8411243cd9a16131c68342a98296019406182a9033e067433b83cd1a06410c2b590f50266424a87acd0d082a341a681c19d1a0543868e48d750ad6353233bc67704ce09a46ce856b1b4919de8e48d711aea15ac88f43cd879a0aa40ce819f0296082c03291c921e605fc0618057016219a43ba86810d4e19dc821856b217243840aa800f01c2089c87a8d0ca1c30aa485c819f09b60c348e950b980ca47248ae8d2c8cef34146ba8d9d01c2470a1e6c2a9033a19dc34b83cd212732f469f43cd80ca47240a58d4d052e082c87980b700ae05ac1e68415229245a21e6c16b015e05340a7908f212a333c1ea83cd0466092c5b482251aa6438435487650c7d35368b184151af919de154819f00ca472484886771993447c8f6467785520674848814f02ce052c14b820b00ca4724879817f016e02ec02b80b10cd21dd434086a70de642e4369904302da34fc33b8d3907ae15ec1ed822507d2022411980a119751b4e0b38d3702d205ac6728cc9226e424c3698d4ca17301948e4915885530aa485c9101a3f6342a85cc2a9098e340c82191691a71340e0a591651a6d166e0b59148855301940a588632392068410590f302fe015c0cd8333061a099c058859b0cd21dd434086a70d2e05540078221044e08cc1548db71b8a410c90042a9841601948e490f302fe015c058866d0e961b440a58297016e030c263908f0c620aa419a4863818616cc8fa8db72406259a2cdc16700ca47240a581a103360ccc133830d041643cc0bf8057016219a433687750e961a9c36886970b3636dc6e28d3d208605a40b58dbd19d633342bd9093046608922cdc33304ce0c34263908f0c620cd40d28d3720861682199cd9d1b46410c2638d9e8343458c2638d7a8297082c03291c921e605fc02b86972172052c6938d1523d209a4058414b86661a5c03291c90296340c5c781a1033e35c46d288630af6367a0d0c14b1a062e3c5ca91010d2e082c0d0908b0b262e420a5c14b22020ccc85c8697041601948e490f302fe015c681859b016247c41d185d90bc612240d091eb2115166e8808333052e082c03291c921e605fc33487750d02055c070859b19fd340e880833321721a5c1058065239243cc0bf80571a0602c48f391f1833e47b66b882691b49479e03291c904160684845826922b1340e1998d0309b6067c8e9d1e70ced340e880829700ca082c0d090dd1a6204cc88090b900ca030c05f80bb1a16131c68383e721de0da46815101866642e434b820b00ca4724879817f00ae044c0cd91d31ae2369413480b10cd21dd437988632202367a431c20b00ca472487990b902fe015c19986971b4a35c413480b1018602fc05d83e721de0da46cd414b8296218a8f5c26919f235ec2348c3f0b4a3102431c86303360a5c03290dd1a9334c40998cfc90c7059c19990b90d2e0a5c1058065239243cc0bf80571ae23694699826902d205ac0588ce1198a19a489b90930eea3524119863b0d4e218a8f4d0b90d2e019410580c3017e02ec8d483e721de0da468e516788a61312663c3e907c51b4e0da920c866701948e48697198e46a41998d7d1aee34b48ae91671af50cce34b8cc72352082c03291c921e642e40bf8057223e02c433487750d4e0c341998221046647a2199c697198e46a4186820b00ca472487990b902fe015c88f80b10cda1d2c3688297016e030c05f81b12392447c10182c70da60cca8f4c29723b702dc06182ac85530d2415451a980ca4724105918789be45ee80f8d26a2d715ec1ef515d80ca47248ae48e78c62131c473511f84ce47b2663d0b90d2e082c03291c921e605fc06180bf0176015c1f183e707ea42ac1f48cc71afa35cc13790ef0161331e85c820b00ca4724879817f018602fc02b8267016243bc68e8cc7006e44ac69a50ef8cd61d94371835d0062015c1de91a9075542e634b8419082e37140ce8d99a17234fa5e9d0dd1b2d166e86e8cfc852f01942cd8bd31b020a5c0034bd380ca166c5e99105052e36326c7c16b1135350e2bd8227044a003c190815487af099c18680110026056c1eb822697a7082c03291c921e6166c6b6826702fe015c058866d0e961b44105859b1a2e01940bf80c3017e02ec14b8d8d1a5e2f4c6c5819d026633ea5e9d1c91ada099c1868631172a0ce426382c71b0e0f9c01882028b37019414b859a97a3015c88f459b8b3601940038d3317a601948e48007106e166c10590f302fe015c69f8cbd016219ac6878d2d06b21d941868b4916861b8c2bd8bd097a701942cd8007069634ca5e8ccbd0176015c2cf8d3920860f9c69b835d06d20eac1de8d3492cf410c6de486380ca47246b8820b21e6)) (q (ReplayFast.packedGroup 6 0xf3404291f5031a01e40d0881304b609ec13883e7066635746c083690a9a034410890dd1b35204e0d083cd0d73021469d46a98b261664893814f11e519d68458da48343029c1e69043043e47d40c6807900ae35f46aa8d7104da19d487c9123034119d610f8d7d1aaa09b40538d71079a021413a83e706d243c20d0c67500ca0d1c16386b919f245cc6b740a7879a021410f91f5031a01e402b86290d52096c1f183e707d200c400f835d06d2204c8e48273034235cc6b6803d077a034405380b1010e199c12a87730cb61b640478385109a14b40f44813879a1aa412d881304e2470c8b4d0ab22d1470e10f85d9079a410c2f0856d010a0f9c1b491f5031a01e402b80b10cce1dcc32a90ef0c620c248c1cbaf175216445d950ef80ae35ac6dc8d8d1b5e084401e83bd00e5204e10f88131af91aa61e68085043e47d40c6807900ae43e435480612392068488f80b1203635cc87783e6a1f3021403280c70192029c118802301891aa610f83250b2e0f3404291f5031a01e402b80b10cce1dcc32d86a91a76204a85cc037011d204e318821f0bb20f3482185e10ada06846aa854d06122ea2354c08500f235f41168231046600c40e083e51aa60fa41fd803b011e333a1e6c4c7043e47d40c680791b7e1aa44098d77079a367c13f82752172478a1e6c4c7102635dc354825b043e36fc8fa818d00f2015c1868631079a09cc6c380d1016219b43a586d10d9f0d2c19a43cd843e131c6df8631102635dc18686a904b603048fa818d00f2019402b8d65238606e487c80b10d9e0b1c16583cd0252048c23980e51b7604f467346cf80ae0ce436787650d2a01b40fa50f9898e35940dc8631061a063403c86690cda1dd43a586a70da243e26a7c4610251204e354825b043e131c6df91f5031a01e402b827b04e2367c6c3863101a202c4336874b0da2204c19a834f1a71204e35484c704f60c246cf46a9843e131c6df91f5031a01e403280571a9e35dc13488131b3e0d1c85c80b10cd219ac33687750eca1d2c35386950da2460c35450b9819e34e2409cd77061a18c440b8813018a036485c51c39b7e17842ec91c29a9f087c2638dbf23ea063403c8d4f01a203246c391d11995478e6b28d8723a7084431c51c38ada450c5d4518385da42041e646a984d201946b291831b3e0d1c1a282c70d51460e6b281b904d2063403c830d0c6243e611083190669353e02b8083232e08c46b28023006206c40e0826d1a9e083c331854b076a450a354c057213a08446c983511b0d087e03c8057043e43e48c18085208635241f38db71af60da46d6803d077a42ac66680c90b66096c13b82811b1635a411c81b90422088403986590d51460e87c821f00f2015c6de85b304b609dc140828304fa362c6b48da31af603440dc82110316470c1ea9182a387015c880d17f0cc5365e1a88d96a1f301e40c684c70b6602f412d827705020a0c13e90f91ae20ccc6cf8d8107c60fd41f380d106ba45fc8d450f98b6609f4140827704b602f4263818d043e01e4880904307c642ac1fa83e706ba43c48b480570b5e152c8d48d6321f236128d4c057082e448c8b2516981a20324661516580ae1b8c34a83ab077a357c6c181b9042207da878c4c7031a01e402b80a71ada458c6aa8d73019200dc20b821121e1440613e828104ee096c02b8d771b0e359406890f9842206e42d7854b03ee198c34a84ed0eca2ecc35486cf04420a4c19a50f1877a052e0a580b0a1bb0ef45e850c18422198a848c0830462008c84850b99b0e35dc192862901ae34e41ac8ccb04aa425611c90f0a12318a4041822d046203140e090909a6b0ea431fc4610249087e31f821f2201197601280c4851308d4144463f843e18fc6d1828322e6365a31fc30d041635ea10fcd35043e439c199421f9a6a131c0a9814f02a201e402b8417212a439c14b8d9f019200dc04283e307ce0fa41ae808d0cbe19743b287750c7e19a400a821f0161425610590e71ae134d61868d3504160682848c0d704b13526041827d1a7708c401883e69a6b0c3420b84c700f2015c1058d771a5a029c04283e3019e00dc1f4912b1a07096c2d9420b84fa16ca0a5c66b0cb201ca032c0c30416052c0648065197242ac2d991a899ab159c1db48639b8a11a468646d38bc617641d184891ae233e46bd8d7d08d218c462045a1a156333214bcda3198a131c87c40a79af633042638cd480cb052c06880cf00ca34bc05390dd1a61029e0a580cf019232ec8558d3900ca472469690911a7e15ec69980a7061a0d845c78d35079e10145b440a78296033c0648cbb215634e403291c91a5a424469f857b01a234bc053820b21e634cc2d0830d1a7a067467980e1052e34a40df824b21810a5e02b803b036a34ec113414b80ca082c061814b052e347c821856b235119de6868da501c20aa6186815a852f0aa40a5820b00ca4724879817f0186015c431819f033a19dc34b82971a06410c85c8d490d021dd433486d3016135260ab815901c20c3467f42978d2e218c0ce819f0552052c6a482970b36410c369d0f522f20c345ca8b8f0b4604cc69f459b9a6e166c89242979a921a5c06180650296218c0cf8677033a0aa414b820b239243cc0bf80b700ae02c433487750d021a9c37990950da6410c84980e102b60c348f1509399fe341c1eb916a8da7) (ReplayFast.packedGroup 6 0xd2e0328d63220e33dc282846f026e359a199c08304de015c05886670ee61acc0328333018214146cb910708de36641088dad045e08cc1a5829c9b5b19ac3b2869500ae00c40d881f70a960ed26cccd89026e33ea6cbc0830cd61d9434a86670ee61acc137806500ae36141088d51046608bc01681b103ea0b1c16581231a093546137829d069e34da6a7c08304de01e40c58057016219ac3b286950dc601941d18d511aca450c6c3821103ee07e40d88013058e0b2c11883af1a0e03046a74d5180f2015c058866b0eca1b8c032836317661414280846107520efc69ec5151acd2ece1b18057016219ac3b286e300ca2eca663c08300ca2f4e138823100462f4606c80c492ab09bc03c818b00ae02c433587650dc601946bb8d5517a235d4883895519f12f46032805706c62ece2a689b38cde0eba400c0a7052e01946df8801224a441c6cc48019afa020c8cb8d6b064a165c0c5807900ca015c058866b0eca1b8c4008db9220e34344aac50501c20b2c479c46121f92006032836310020efc6e1884d8a2a1402400c06500ae0ea4337c4610a090f4633587650d2a35f404191971ad60c942cb806500ae0f44138820f036608c40fa8023005a0b1c16581231a190a5e23180650a0a42fc27782970cde441c23785a10d9f35e409b8cf88cdf18e41058d748c73104410f44ef84c209ac6ab429780ca42fc0c5807900ae02c433587650dc61a5414b86391aea13bc13e91168c731414230818b00f2441c2d08d55034233e22d0c27d212113be02b8d631aea3614041827d046208440d881f6852f019428284610a02015c10f8363075e0ea42a583bf0b6e09f4112c5151af1087e1058d768343038416590fc814f087c05381a1208636dc14b85a107ca368c11283cd9b8a13bc134841900f2015c0dc83cd0a9a1b3c33143e58b4201e40c5830d07c9168606485a087cb371413490431b6e106404280570162199c3b9865b07ca362c855830b19990f96821866f1b8a36dc20c826900ae02c433587650dc61a541f28dc504d236dc20c806500ae17842ec8d690ada06e42a681fb10020eb416382cb08c204a46854297843e029c6e281a1208636dc20c808500f235ec8cb8d6904da153442682971b46062c31c484d814e35ec0d080d121f209c46c54639810a465c6b4866f208636dc31c8bd10d9f08446c5466fa08636dc1de901b1b5918e603282711025068605381a1019e34f22d5c54d17490f3e13891d08343087c0538dc51b7a10540d08da3052e35ec2bd83cf09df35a45e98006879f087c0538dc5052e35ec03c8147079a362c10889b30c7213bc4aa43cd80ca09d46cb8344852f01e403280570106465c13d8d6904620d1c13681b103820b1c6a8820f03ea1a6438f866f016208960c08d3c8343087c0538dc5082a01e402b818b04de02c433487750d021a9c0d091c91af615ec1868225044e003c0aa41a1843e029c6e2841500f2062c02b826f016219a43ba86a71ad206846bd857b061a06e411341a1814e35a410f8dc5082a01e40c5805704de02c4336874b0da206846c58211052e0ccc05c842307d20c243678415016219a43ba86f30b2616641ed80130cc50cce0329090852f09bc05886670ee61acc1a582a28343020c33487750c76199c3b9865b014e01e402b827123a208b41188ccd046606c401b90b901160f3c0a68014814f087c03283cd014e068419985ab01920a5c13f8813000d16ae053821f079a0684199867504d202148fa818d00f2015c05886670ee6196c2d580071b020c2c14b45ab879a06841f2c065066b09cc4094333831a01e418683e504e645a404283e507ce0da41ae803104e6099c10d904323ea015c31480b1066619ac336866f0c621d943a5871f0dc61b443a68339066a42ac12a89f711e616ac42682931b0923ce16380610a96081a426c0570b560eac14983bd1b050f961f280c90c8a18c4036895a87cb099c10d904323ea015c31480b10cda1d2c368884d066618c419a90ab203609545d989f70526360c5af83bd1b090cce8fa826700ae02c433387730cb636340428645061708e466390b88343029c1e6821f0616068419980c9052e09d48b44333843e0f34053830b034219d404283e706d20d7412d904323ea063403c8057016219ac3b286e3066609d487891a90a9a01d2199c21f0cea015c1998d5d2106366a0d0c08507ce0da41ae825b0bb2410c2f0856d23ea063403c8057061a068405880c9229219143188ba90a9a44fa0d0c25b0bb217842b6818d11e619b43a586d10cd61d9437185d90bc215b48fa80571ad636e46d781a1077a13ac1d4430b879a0194185881322d10c2e053821f07ca19d413485d9079a410c2f0856d23ea063403c8057016219ac3b290dd21e2448c33a91650a9a0c2c5d451659aba01d603a8d5aa24709a4042806509c2406c1f183e7004a0d740629165083a167c2cc8c72a1e319d46ce8d6323a6361286ec84d0799369616383469027021440943e5843e17641e690430bc215b4053818d00f20c341f288f38c62460a1f2c3e5019219121f2cd6b0372099c821808523ea015c05886670cd21dcc3ba86550d4e08844268d8d21de08e41b48ccf07fe0f92426c08500ca204e06c865d8cba0f9a0d0cba9067207cc4ad40a780ca029c0d091c91ae209fc1a382ed22b1068610f80a70cea)))) (q (q (q (ReplayFast.packedGroup 6 0x254a42cc0a700ca14040a68d8f0292340c69e8411029a051c31586290b660a0c13e8d811b3e35c48558cc504aa05e4699816b0472216269ec0a700ca14040a68d3d1b1f0efc8738d798a2a368269ec149014e0194282846100f2015c69e80b10cce19ac3b987650caa1b8c1d4835d000a0d8c81680731b0e08446b24d3d829a06042d982831a6505261d180a700ca1404282814d00f2015c2ec85e302920cd41398d3d0cea44946c182691b5602c46c78d791b3d36ae0a38181228e34cc17683469b1f0d8c139806108c2019402b866b0eca1b8c1d7854b040a00a42a7c0d90a9d360e8e485010a0a17642f18d711af314541a382ed090934f613985b2914f03542a74149829a029c03c806500ae42fc33a84191a7a26d437187650cd602c40c081491a7234cc1fdc275102505260a690bf0cea106403c80651a7a015c05389b50dc61d9433580b1029205440c086df0ee6196c0a3862b07960fec1428087006e02341e98179114d26d620c83a300ca1414230850100ae26d41ae8363205a450c6a783ac9a7b096c134826d0b2e0d146aa83510106036486c49b58832019428284610a02015c1d483af077e153469e49b1975e16645d349ad935a26c42cf89b4974f449c5d346a984c609b46ab414d814e01942f285d9064a053406380cf01a203246978285061a32ec03f86a90a9e452469c8d371a56441c85f82fb19e634fc6a1c2cb10ab15ec57946a9829a033c0648cbb00fe03446978285061a031c032854f21560fea2a7c06104e603121fdc3a30bc2176485f856d1a7234fc695857b0b550a1669683cf1975089634086a70a9d05360328629044a086c18682850796410c0a683fb0d520cd46c2914908c636b40438239211e168c12a89f68d53410c10d81470c5618a435490bf1b0a4524043823904aa34dc0bc816b10a91aa682183cb028e18ac2f085d9211e15b48a480870b3605e445486a911590fee0a680a7050a0894186841907f6191604283e706d20194280830d04360c9431490bf2156145412a83590c8a330c5ad89e305262cca661c3bf077a36aa322c62b028e05e46c18cc31a5e0ef46c743fb810a0f9c1b483e3028e18ac6d783fb0c8a0ef469f81791b1d05360538065050a14042828461010a0f9c1b4835d07c60fa4821822504ce062c03c80570162199c33587730eca196c3718d431b4e00f40a6834b066a36148a48239011d05361428085014e0f9c1b4904300ca14041ae850508c2089413380790316015c05886670ee619ac3b286e31a86369c01e86690eea18ec32d81b9002a05348ab4d4380ae0ea41df83bd0a2a36aa142c0a700ca0a1428287e71a8636c4883846f1af2341a2b5c2810ad5350e0538225050a1f9c186841507aa350c2318d669b7711bc2434d4380ca0c942f285d91b7642fc8928d431ad6441c16582fb15e536ee19280650bca17646d6910705f640dc1ac8b429b5b0c946c28d3706b2365e1a78b428fcf019428084110a2a34e409f8dba850b0894133818b014e01e40328057016219a43ba86810d4e0a143f3854f1b62441c683850508de35e609b8dba8fcf0a140538d6708c61f9a6b3c0650a0a36e46a1846f026e370a3f3c0a700ca1414230822504ce01e40c5830d069606e40d08d430fce357e2d78d5180ae152c33182110b4d1f9e13b87e69a8736e48838d0c8343062c03c81a08fcf0c9403285e50bb216cc6dc8063220e2f4417d8d0d05961f9a142c22504ce01e40c58057016219ac3b286e30cd21dd43538681061a029c03282850a9e141428084611a9e350c1d44d4f877e14546dd4d438d4e1a0403c8011002605543a0c3210441153e1868267031601e46a14285850a153c2318dbe8a9f089413380790316015c058866b0eca1b8c33487750d4e1a04053806507ae357c14085051a9e1402142cd51044a099c03c818b00ae02c433587650d2a19a43ba86a7061a029c26d82851aca361c0dc8211044e445428f857d0a9e1d043bb877d0c66256a142c22504ce01e40c58057016219ac3b286e30cd21dd4353868104360c94053806507ae0ccc282828508c245fc1d74d5f844a099c03c818b00ae02c433587650dc619a43ba86a70d02029c1eb83329aa3354485f8dbe9aa3089413380790316015c058866b0eca1b8c33487750d4e1a04053806507ae0ccc282850104ee353e23083a90a2a16de1df8dc28667019402b85050a0211841d483af077e152c2db85151b8508960c580a700f20ccc1e5808520860f8c1f383e900620da41128801232e3524118822f04e208cc6a7908f1ac636146d38211007a45248728d509a9f410c20c8daf0c8a43bc01e91bf011d200604283e706d20f2c19281470c56458c6b98419077a35f485585b3198205e413b8d2d06b205ac6b6834f115d0896032850508c202141f3836906ba00940189043064a015c11291971a9208c42cb82710162199c33587730eca195437190ef1002365c6b1480180ae0ea41d783bd0a9a357a112c08507ce0d741e5805722c6089437187650cd602c412d85b3223d0cce0538065052e20041999125082a441c84090f486672004137818b014e01e40328057016219ac3b286e3066647246bb8cc71aea441c67c850508de04dc6bc4cc7a3920d8c112c06500ae1414280846107520efc11243339002029c4aa8cc71a9e029c0c580790666) (ReplayFast.packedGroup 6 0xef43ba8d730d021bcc80d81490b66087c05c863f87b20fa421145d1836208cc3cb43cd8112029c03283cd0c7e363439b91030e8217446b6474184f6424239bc0071aae36342f085d90c520e8c2a6856d18be2e344cb820f0e6e086c2bd821d1b0e284485582548e6f35b413d8d448c7f439c1e6c08900f2015c6c0818b0e82363413780b10cda1d2c38e863f1b0a36046c6818b014e019439b8d8b079a18c46b684f5212220b628386a98172109a31fc0891b02062c03c80570e82363413780b10cd61d9437186690eea1bcc05380650d5247246b6863f079a0efc1f2884d1b111aa66c689b50d511d0623180891b02062c053807900ca015c2778d57016219a43ba86810d4e16846b691cb0e8101d61088074806b118423981a11a19001603c8057016219a43ba86f30d02029c01a80050002000c01b83d902ae1e5c66783e902ce08cc051479780f2015c058866b0eca1a540538211213248140fa473780ca141423d846f1b310ece1d987368f2b01942d046a9874617642f0856d1b02355c6c68d8b0c621534631463f80f2015c0449209016219ac3b286e30cd21dd4340821b014e01948e587f902b6036c00880e1075218fc67d45a580f23554108917f10b10f466c5846919f50f366c083331b190bb62cb86a921150aa687682651aad022605380650112018413982a905da43842d983cd0cea036406288310b4620b21e6c0a700ca3192176c2730746204c85f91248553022413980650552062c6d542a9811209cc8e48061014e051c032862b05520d1c17685b32116456406c8813018a01fc41681790af61e5469c816b19950aa6154808904e6472403080a700ca16cc1e88c7518ca0f321e8c67501b2204c66380c4879b35f46b8863101b220c40624333861a18c45ca42a9811209cc8e480a700f201941d182a9064a0d1c16382ed217e422c1e880e106660f342828d8308c209a487e4335866a02c2199c3a30bb2178c26d848906650f46154808900ca09cc1a382ed2392029c03c805719f2204c1348d0701622c9c19acd790cd10cce03c80e108d230fc62085a521f90aa604482732392029c03c806500ae42fc66480b10cd219ac3ba87650de61b8c3cb83d105520f94280833512d2353c1b18b2706650f4603c80570112472413990bf199202c403080a700ca31941e847979ae219d44098b271b3d0f46053879707a1331e2db8d9e98eb09cc8e48061014e019463085050d9e319618687fd17a11b3e6ba847b08de1b3a630cdb71af63714821830d18ea36f2154c66b0eca1b8c33487750de61a0404491c9014e01e4032805707ca14142308335075225a400882a887cb029c03c8dc51af60f946de8b2786c645aa1e6c3cd1af525a633587650dc647246638d769057062c0c68da28113022413a8065068a0d4485d80a71056036440990bf018a35948458083105a15ec6aa482b8112029c85f908b04ea01941a28351217620ac6c8904301b2364c0628083105a15ec6b7482b811209d4032834506a242ec05385e10bb20e8c85f908b0ada15344158bd092cf019413a834506a234c2417d0fb01610536132909c8113022406c80a700ca42fc33a814d1b3a018c8218d9f0b6e031413885d11ae116de04189691059053633a8d5d0bc217641d1854d0ada3182044c0a700ca17942ec8089029a42fc2db859b2086441c17d90f51ace453c1658b290b462c9a2cdc0650a02029c0a3862b224a42ac80d851502f2369c2cd8db3078223022dbc0650a02029c0a383a308324494409901b0a2a09c466191d916a1053685f91f51b8a106420a896718c90226044818b00f2015c03290bf0b2e02c433587650dc605344da85010a2a40dc6c7414d80ca1414230850100ae359c28a85b7029902260538065217e02246b48d6b0c6203645ca882f1062031418691d68113062c03c8057217e165c058866d0e961c7405390810746410c04490b9061a2e3c8ae8b94a173018c03290b91af6436606c8cbaa173062c053863109ea141c473c0d9084d0f5e0b588e68113062c03c8057016219a43ba86f30d4e1a0405383d1211e036418681b907ae0f643fe815904420fa404481670466028466750818b2e029c2f085d90ada3194840909f8a9a318662f8c630b263182840c6690eea1a9c340818b014e01e484050838c6213e463183a717ed42061e8830d0e8306e43a081589b5b1b846bcc7750de532ee04182710189319e04283e298cb17842ec8db71b7215b43188c6318ca1644633485980ae02c433387730caa01cc00186628f2f18c484f44f98c6213e20a6c3a307520eb41ae8363205a450c6df41498316029c03c801106c6056c186821e814f01940a680a7018e033c06880c91a6634bc65d8275068a01fc86d40a780ca052405390d510b1029e0a480a700ca14041398859068e0bb428a84868293052405380650a0214146bc88591b5a14543cb9037a20e121a3cbc5d90bc6358c6c284850f2e36426d6c8590292029c03285010a0a17942ec82750a2a0d141a3835105ee11ec6c7cd37027e36ca6bcc14d10b234f6873867490b3052405380650a0a05346ce910708de33fc09b8da08293029c0328501029a052442c8463000e35e409f8d3290b305241d1814d014e01e402b85e10bb2216433a856d083226d435486e30eca19ac058818102a234bc695854d0422)) (q (ReplayFast.packedGroup 6 0x32466290ab1b3e15ec0378bf48113357433a85e10bb215b46ce854d18bd01ae053806b00eb001406880cf1a5e001406480cf050900d685f800501a2019405380351b0201ae186894f00da0016053806501120014057806b00ea422c00380a10832453c3a08d4d0422037a03ad0e700d7001404480a700ea01ac0508157061a2e3c5ca85a306b234fc110c34f1675055e002806b23ea45e433a8da3208610642cd406b88c60014032822102ae01ac6d18d9d0a0a11ec6dd41578442055c03a8089014e01942f285d9061a0a5c1ac821d16760bec1a791071a6d0a5e14b80a700ea0c340ab8d690422253a14bc00502ae45341088075061a029c4a7422182ae01d400280a7028e01943158411082e08846d18d9f0a0234cc855901b0a2a05e46628cc302d62302110c005082e104404480a7061a088432287e68443086c3148dbd21560954666823913d1055e23180891b0201d400280a700ca17942ec81571b0a440c2098d8b220e0d6417d821da3be2bfa0abc0050112104420b8d870c8a362a03ac0050112029c03285e50bb201d48fa80a10292106420a8d4d0106465c40c859b06b232f4821910705f6367c1a78afe829319d46be8083232e35ac1ac8d3f04220d3c4af40a1a20a363203ac005011201942d08d7100ea458c1e58413052e35ea03ac8010c7100d62d08d6c800b022405383cd000a00d4845800705da028403a80df80ae17842ec894f133626642cf821d0af6164c4cb903b208615b2050c089000a00d400382ed21160f340538079028e019402b85e10bb21d046aa8211133626642cf8593132e15b41d19163226a1ecc0589133212d00d68738005879a0224053807900ca015c1058005239220dc05886690eea1a0435386f3006a052418580df0cea36748218d9f0b6e15ec8b583dd0022004c1f481570446059c1198239198a035c05040df906e082c03c830d171e1ff40ad8159001e037c0708167044208cc11c823522920a8c84983330af631848838db08617052401a820b00f2015c1e68089000a472441b80b10cd21dd437986670ee6196c05383e50cea2c9c6cf808521560c2c66243e5829200d4105807900ae0f340448005239220dc058866b0eca1b8c33487750de61a9c34080a700ca0c345c78b950ffa056c0ac8011001e037c0b38221046608e411a82a30666167c4d983e4854733bc6678d53009e1cda0a4c035041601e402b83cd011200148e48837016219b43a5871d1ae235bc0a48d7505460d2e0308cd4854735f405384610d9e13e46304149800a47246b8803504160f340448837014e01940a4821fa3be0d6457f4149a39201e416382e30da633e428280e111e500d6231800584160f34053807900ae05242cb80b10cce19a433587730eea1d9435986810d4e1bcc34a85d1000a00d46ce8d5d0cea410c1088d9f222a45ac2a58361203a366a01ac0a70b2e082c03c830d171e056c00782210472452401a91531ad500d61058079014e0c340ad80db0ff22e5403280570422427488a82c7006a048c33b40058ba2082c03c80570292165c058866d0e961c7433487750de6199c3b98655079a02240538065000a36746ae8d7100c6410c84882111b3e02e410f901d1b3600f41b0807307b20f041f483b71b421084230846f0a0e13cc6d1421f816219a43ba86f30a96169433140058ba2082c03c80570292165c058866d0e961c7404480a700ca00146b58d55069635a48488631105a13d2002c5d1041601e402b81490b2e02c433387730d660f3405382110f2e020c10f87950182152c002899b006b167c2cc8b8f06520a8a002c3cd042201e402b80b10cce1dcc32a908f1b72001480e80731b5e0f041db80351b851e5e2e88149079a02240538d7d22c60f2c4aa8c610c620d648c28d2c8f2b020c05886670ee61acc4178663058e06c48ef822f04660a7210fc083043e0f322e8c20b00f2015c0a48597016219ac3b286950cd21dd435386810cce1dcc32a83cd074617443ca830d1aba19d4108854d22291e562ec85e10ada02240538079171e2e543fe815b02b22e3400780df02ce167c1108cef21de08cc11c8051199e1cde06b809a8ba317640a485e1074615b42cb820b079a029c03c80570ba235746b886750422020c2a68c5f0cc6318c0d885930c7f08bc11990968ba3029c0a485d90bc20e8c2b6820b00f2015c2cb80b10cda1d2c38e866b0eca1b8c2e88d6b136a420c6b445d1814e02240a485d90bc20e8c2b6820b00f2015c2cb80b10cd61d9434a83cd00ca08442e89091017217642f083a30ada029c84f80a701120e8c03c8057016219a43ba86f30cce1dcc32a90ef203636fc1b1863e8ba30e8c6be91510a9a2e341968c62843f08c42e8822c8293082c044807902921cdc904821f1aba06e46af421f80f2015c05886690eea1a9c34083cd0112029c18687fd02b605640078167044208cc11c82351abe087a39bc08900ca1cdc2d08d708e6f082c0a483cd011209843ca91631aaa01e402b80b10cd21dd43798089014e16cc2d780b91aa216962118013215d082e0c581811a6505260a4808924120f34053807900ae02c433487750d021a9c1058d5d061a1ff40ad8159001e059c1108233047208d410fccbf22723502105c66b0eca1a5402b8211230105261e680a700f2015c1058d031ae2062c05885a50cd2) (ReplayFast.packedGroup 6 0x344c89d841901a2084481683691a3a0ef442c90f7001607da0a4d043000a019402b8d49205a00bc1b490051a3a345c68f8d131a2a00f41de80d1042201cc32a87730d22460201cc15700724724185808100ca0594073909b07c6055c01c91c906160204032816501ce426c00284df2392087a01cc03902ae01ac2cb8285213613e403581570072165c142808100ca0594073909b07c6055c2cb806b00720a1484d85e50bb20bec00284df0592086c14b80a1082a0f540a44297a2de0204032816501ce479484d8297059a166c03e8057016219ac3b286950cce1dcc359865b0466001426f8211053e42642c891df0cc607e41e9800303660b2c0478cf5048e32da166ccfb025e336a164c08100ca0594073909b079a0a5a142c00500ca349c1858d171a42347c689807d082a0a140c78035220e33c2142c21101a2020c00284df00ae02c4333866b0cda1dcc3b2874b0caa1a5438e828519e20b2c41781f50b2206c431f4285842203440028065220e3494318828501ca463c6694285800a01948838d2500c6015c0918125058e118423981f509ee348c00184af00e500e60ab803923920a12151c06520f90a16216830a843f064c10f857b0509087e0978cd88327064c68640df9b0e35b42bd8d8c8073055c0358597043e426c27c806b02ae165c10f80650bb2426c1d185e30c8e055c2cb806b043e020484d806502ca039c2cd815700d6165c10f909b05920204032816501b617942ec82fb23ca0e8c892803901be45bc11982a28593178c2ec83a3091217842b6807d1b7e341c6de914308d220a2151c211074617642f0856d00ae0f9484c90970a9a449c193882e81bf361c8f08cfb07a201f487e4039843e426c8f283a3224a015c01c80df0592361c03d81b92286430210fc3a30bb217842b69125000a349c6908d130546153403e80051a2e08440688bb31a4a18c44d74157800a01940ab821f00c20a042b58d1f010205840b280c501ce16da10fc15700d6169484d84f900d6055c2d28081213601940b280e70b36019403581570b4a020484d81650042039c017821f076a18f210fc0650c721414230806b02ae1694040909b02c247940b2802101ce174413e80db09de015c2a585a704220b3488a807b03721a646a8871f0cf2087c68382cb0235087e2f285d905f601ac00284df07aa087a2d3c06b0b4d18e603581570b4a02040328165004200bc31c8d630abe0ed231cc06b02ae1694040909b00ca05848f281650042039c2e8827d005e13bc166863d076a18e41f1463d9a0a04bc6724639837201ec6a884131a1604bc67545d180ca03142dbc62b0b6d1696277800500ca348468f8d130b4a141423d846f19e204dc69145a5800a01942d08d15037201f468b80d1006a349431e8d5e82af01943158157010205840b2802101ce169414080c50b6f035c0be45a582ae426c27c806b23ca0204032816501ce16cc13e803907c513e60c7818519e500e61b1841100fa13bc040806502ca039c84d8057016219a433587750eca18ec34a84f90072166e67b812f19ad00e6040806502ca039c06d909b00ae06e400a803919b6334410882cb213913e6040806502ca039c84d82cc82af0014690846302ad0a8e0c28d0e82af01ac0028d1700ca055c28082a30a2a348a151c005027e343a0abc0051a2608442d9827d1a2a06e4208807d04c2034402b80352201032690488371ad901ae00284df00ca42fc0648d1b0cea02040b2802f0fd2032403582711ae1032685f80650192472413980a70545032600280650192055c042904309e70f9c68f802f02c9055e06490bf00ca055c0538271085b0204032816501ce426c16483cd07c7341c0978ce6879b0204032816501ce426c00284df0af60b3666c812f19f10b26040806502ca039c84d829682af00140328d1f0616018c86c40c9a17e165c002806500ae0324282846102ae0f2c04283e307ce0fa4018802f06ba0da48028d1d1a4e344c89d803d077a10641d786df0dc21b943b987750e3e1b6431d8699070a0e0c871800509be147402b90f31a2a06e488a9155002a083c16682c9085a42b20abc065019214142308501074642fc2cb85d90bc6055c84d864082af0e8c892800500ae349c6898d21061615341b191c7075e344437281b3041e1c7c34c81f68193176485f85e1074615b42cb800500ca015c01a8157079602141f3802f06ba0da48028d1d1a4e349489d83bd083218c41d588350dc61d9433580b1019242ac65c41578bb242fc2f083a30ada165c00284df00ca17942f19125079a426c05382fb091209c406f807b07ca15ec8a18dbd1a0e18c40ab43e5810201940b280db2136001401a8d0d10c635ac16590fd019e34fa1e6c5d90bc20e8c2b6800500ca349c6898d2506160364318854d010609c441980c4814f18ac053430b800a461a151c00509be01946938813203d055e2348c5281bf17642f083a30ada35ec0ab80de852f3434142c12f19dd064e2bd8cf882af35f42a68d5481bf35f46aa8cf90c620b2c59640af84d63552053c08102c2059401080e7018a03540be4075875201be862865480d700140328d1b1ae202048858164806b063c0c98d0b21363492002c005019e03446978035000a033c4b3403580ea029c00280c9006a01ac66286752156367c2bd899900ea00d433a80a7000a))) (q (q (ReplayFast.packedGroup 6 0x320c8888c7e829319b43a586d104ce00146468185058e02041a483370c6232bc0cc8bd081bf001464d40ab800a329c64a857b217e32c2035c0a7006a426c2f285d905f6051c022909b010200146498ca7191a321c02d826b00fa061416590bf196210542bd8c9522de471c1e78271046208cc6478c7f005a032c0208065200a0f4c0cc8b290c6232ba01ac035239202ac231806a8157001464e8005194e00d405583592392001464b846302c902ae0028c9d000a329c01a80ab217e47241398061000a32c464a857b061a202c11287750dc22f440ce8c8701be329400291c9192a0c342bd8bab0ace26c206fc41506c620145d78005175616641d784652042145465540ab800a327403a90bf015502860ce91068113020c8094035815e029c03a81a1018602ec01a8359029217942ec80a1033a0bec044822d0442091c06f8d2b1a5e33cc69482cb041a484c14b40df846617942ec82fb043a13bc0c5807901be0d3c069918d07aa064c0d48cf700b20a842c98309169106a68c6805b054242642c9820d16120b2c67a41939ad6354c02d820d2131037e2f285d905f6355c8f0834d052d02262f285d905f60d6427780df032634ac6968d3f19e60b2c0444193843a062c03c834f01a646341ea819300b202c4336874b0da206a42bd8d5505960a5a0d4c18b1ad635f416591ee81bf037c8e590c6814300d41ac8149050a355c69780a11b1a362c02d81a88343001465380350292087c14281a1053f0014646429786122b920d0c4ef000a324c052818b00f2034c02d8415016219ac3b286e3000a141423081a1190e441c8898ca4850b00d41ac8149000a32c464689fd195e0d3c3188bbe8443020c31490c9045906a6277818b00f2131c3188bbf035a06a427a80b1100e1c720b2c00519623254646857b061a365a0a4c03502921a5c2d041498d2e01d40028c93006a0d6427781490a021414283846102ca00e418682210a2a00146468cab17960d3c5a18b3b07a60f5459a81a1080a321c6508b33220e0eec6524221806a087a0b2c05b0c5618a412a817902ca087c0028c8d212a31fa10fc005192d05960c580791ada3304696816b019a0d3c0d788bb116a1a241ea91ac82af19b40584149806a0d640028c95192e32344fe830d044100d601a80af800a322201ac005193a00d403ac005194d00d685f85970c5617942ec803505f601d48e383cf02f201e40028c93190e32c46468c8f18fe016c1658415008205ac065889322560f4c44540758bca176401a82fb217e01d201ad0bf006a0674055c0050c5632c44fe8caf191a0ccc64a83cf02f20f5c63f40a7800a3272052c00519610226186885480eb001464a830d00e900d601a808317a50196894808e806b17842ec8035217e01ac0c581891056367c6ae8d710cea33fc883857b0ada3674044854d02a22e9201ac00500ca42fc0358039193a17942ec82fb006a0c340528d651a0e36fc02d81b901c20b2c57b8af30c62167c6de81fb0a0a1a64230871f0cf2046a052c30d0bca176417d8075800a324c6438d431961019601c90bf00ca01ae8bd81aa80cb00142f085d9192632746538cb1061a15ec5c789fd220e15b42d58ca48073001464a4035806a099c1328d5c806b02bc6b84005800a00d401c806521a900e601c8035000a01940534039806a055c002c06500d6021410f806b010a00d400280391a2a09ec69d40398072001468b8d13042201ac82183cb006a137c2f085d9014a422c2b6913b21d6243c85590cc80d700d4032807501020594016910900ea426c01a80a5211601ac00284df22be15ec50940a5a1ce00d203ac03900d602940558035000a019402b8d131a2e084403a808303de09ec1188233068a0d1c0d8903880eb00d4873830a80d700d40358285029201d4231800680eb01ac1428149052e01940358035050a01d40a44285806a01941fd91e4829301ac0428065043e01ac01c9043006a001402b85e10bb2344c68f8d170422097c0a4908b0ada10642a687610f4a456a035c03500d6019413f834705be0d14142835b052f019401a80a784fe029a142c03500d6055e032807584fe0d1c16f80051a3101ae01a85e50bb201ac03a909b23ca46dc8ee835105ed01d606780051a1d01ae01a80650bca1764035825b068a0d1c03a80812136059417b802d06a208c4154915880eb00d4032825b068a0014689825f2312345a035c2a3007200d419280051a2e3484689806b082a34f2035c211000a348403e803500ca015c058915b0cd60c2c68a876505061a5489e8346807300d400280650bca176413a8345068e0d448ca82f6806b001401a919b1a360204032816501ce04bc670403580d6001401c803500c24724064846300ea061427c909b1a1d01d68218085000a0194279808500ca01d410f800500ca015c68b8cf121e6349c0688419016219ac3b286e3205a0d741b48d1d077a0ea423084690a0a349203ac00500ca015c84d8d1721e6349c0688419016219ac3b286e3205a00bc1ae83691a3a0ef469a40358072410c035800500ca015c0ab80a5015a00d4282902d09f211841ae8369213611c468e8d171a3e344c661803d042201d403941578072410c042800500ca055c68f909b02ca039c31e415780d600e4042806502ae087e0b2802f07cd055e27781490796001402b8d271a2e) (ReplayFast.packedGroup 6 0x5bc7574bb38c920ea25d7c279038e08125d5c27316852616026809e92df26144bb837b12dd2e960e681cf0bd92d0e0df8204966b140c594c0b708490f7e2088363075e36b41ef4b2781b2109257fc41506c615341d743ad8a9a0eb257bc0cd01a6372a579c04901aa091404f4a13832e0572508c5ff0c691de63bc876693fb404430d42d780be0b5a4dac5bb136719343b749b19d2e04dc73f42d780c61202167c2cf0b8a0b5a1ecc4c707b1266e11c899a9347013c086499b8116469c8d949998af60f6a4cbc08304f603124b4c27f0405259e029854503d5255630985ec8293097414e81492365028e1f185870b12028a47ac19501da04aa2e6c46f076d168e2e687830e3216942c9857d0b8218ca158c0d5013d0aae15880b9055513b627685a30c6523ce26c88c1813205f245ac275068d1bbe377835a8e0721342718703200218ca449ca4f063a27da445c31d13d5218e44e831b166d21561928356909b10a4246843e906710a441948378e5a14ca41ac5d10f0520ce246917d087e1c1c3bf4831899e0f42088c0e702b9042e088801b021520be2c98634905b176431744f986de40c21f8c6690e850e8627c83f0872f0e5c00f83a0905719342df482981ae027a40cc7050e5a14c42e3843c902717c43174807871e0f32402c6150911200e30a82f4900310c41ea47f988620f9237dc38f07c516062c9858089f313e437d47e98e0a138c391c7230a151f9e03c807d0ee610ac3e8d0670e2d1ece0d685108f4b04141e647978a4a148c01947958fa20c44401477b80fa01dc1f7477580fa01ec3ba47778ed61d0a3bac51d0b051dce21584cc8edb09ec8bb46e580b61b9488e90a92242002c0fb4765803607923b1c367205d0ece1d985528ec3013404e4339861a0ce23afc04f03d51d668a086e080df0eac03780728e9b1d34723826f1ca11d3e2f881ea8e9b098c1308e628e97134c0be47458e823f1c1e08fc28e830ef41df8fc48e7f162c207473b817216ca39cc19502451cde23d902e8e6b162c398c5170c5d1cbe13b82ae8e5314ac2f6472789aa1c7e2f9862e8e3b135c317471b86e60dc42f646f780f6099c37b471186d60e62385c43107a11b4e12686d283eb44340fa470181b20aba37fc05f0336031237ec04f20811bce0ce8122867f066c13a835105c20cfa378c27705591bbe13a819f17a108760cf821c8ddb0d7c1d446eb88c20492177c2ef05d217b2371c53d0bd91b7e26a83e48dbb00c41cd46db8bde18ba36cc47102511b5e16390fc8dab093c31746d38812027a368c54503cd1b3e06b8405013d1b2e1b3839c835301ec11a81b503510dae1b6836b0bd91b1e2e8850a8d83097c10680408d67043426b817880830334020823f0d491ac6215837908791abe23983b68d4f18942bb42f98c2a0bca178c2f10bbe0be20d4c25d03511a9603b90e880cb01dc032466380b6198a351c05b105d1a66065912a8d2b017487b469180f646f2347c413221d1a36027903c8d13018c5e8468784ca44c2340c00513f919fe02781e48cf302e46a5407380ae01ca0aac07902a907d602d81f4811f01dc047422380f6088a0adc07902b50eae02e83aa811701dc04543db80fa0f6a1d4c05d07510ebe02e83ae875b01741d6415980f205620fdc05b03f507de02d81f683f3016c0fc411b80b2046a1ecc07d07b10f7603e83dc811b01dc046422780f6089a1efc07d07bd19de3b687388ceb1db4388466d8eda1baa335c76d0d8d19a63b6872e8ccf1ddc37e46478eee1aba322c7650d1d19063b991c08c7f1dcc378463d8dae1b0231dc6d70d6118e636b86a28c4f1b5c33f45d18e521c9a2e6c7290e3516de394870a8b571ca438045a78e521bba2d2c7590e8916863ac873a8b371d6437f456b8eb21bb22a4c7590e6111663bd845889f31dec39f44f78ef61cd2279c6d50e9d13be36a86dc86471c7c19144e98e3e1d3226fc74b0e39118e3a58688802b1dd400a445f8eea1b6a22ec7750d19116e3b185cc88b31d7c2e643238d960c8a00ac63b0029053602d814c88af018447a442d8c1a41d21fdc08320a10f9e0279044814701fc051409f80fe027a101c0610405081e0308206840b0184102420980c20822118c083046108ae041822a845f020c11743e58be61162091c05f024504a602f81288257017c095409d80fe027204dc07f0135049e02f8126824b017c09243e38be215221ebc5f308bd0f562f9845a87a317cc22b43cd8be611721dcc5ef0c4d057e040815e82bb02040ae41638102058a1dbc063076d0ed61e58044869b020c8714337800a1a1a199c36f205d0c2e0308ffa859b001465742c9800a32aa154c00519490a8e0028ca0852f00146494285800a323a116c005190d08960028c828443001463f421d850603120d4c6a50445068602f90b48327162c129416584c2034c1a7829c8293268c35340b1804200bc1da40ab89d613a4858833880d7018c1dc404581be00d413a8351068a02dc157403581be001464e804500d647241ac80352136001464b8c87191a0d3c8b08005192a325c314911118fe095411c830713c101ae01a909b0bca176417d804506b20bfa022c0a7006a051c058804500d6472405540b180d609cc8e48061006a00146538c95217e32c406c82af082a099c002909b190e0164646818500fa0524058812d0196)) (q (ReplayFast.packedGroup 6 0x46623a0c1bd09b6146466741bd837a333c677874f195a0ef41df8ca90e820ef41df8ca9000a339406080b51a8a108a654cca90a263fca3a0c74f195a33bc3a04d518372198a3a0c3bd077e1d04672cd4f1b511d061df83bd000a030405a806100be0154011862f1a563cd47d787411a7a034412f8f6f08463fc40c183e90b161024208822b1d6e33947dc4d4d84ca44b2656c74f19de017c0318cad1e7204cc7b94d2b816a34aa656c74f0782018c6568d379a6e3db26a2d029055934de031805f02663cca672c0371a8932b605a8423199e06f4677874f195a144c0028d4f080618ba656c005016a018c7fa8db507823fb46a68d368ef31de48cc4ca9804a005c22a8ca389a20e623a7c74f0f311ad622e86b48f3302d4211474f999e06f46778cad1aba1e643a74c9f84be06cc11f8065011e0e9432f910d03ed1e660318ca919460eec64f474f8e9e0fa42898d57018202d4031805f00aa008c3cc8e711c0a38647148e690306011c3178d3d0b16102473b82ad045637642088e4d1aa6032c6a880648f331d3c2898d5719ca408c0318e2700c238c406080b50046162c20482ad0456375c7258d51041a1e62672c0c1016a018402f83bb1c5e380470a8e250366060c3178d3d0b0e162c2048e670ae60ab46ea807d0822152c72480cb041a1ab23a7cd57002e008c672874f2045357666781bd19de32b46ab84031a9e408a6abc0bf00c6017c2f185d9090a14126aacd41043d354e030825f04ba38aa6a8c239047e387a6a7c025002e17cc2f8839c995b018c73d8e73077639ac6568d4d804a005c2008455073132b60318e731cf60eec73582cd195a02d469bc62f1a57100c2114cef999e06f469b85150a2e397470d82cd195a18946778d2b1c9d33be02f8e0703060b3465680b501a6108c6778e6b0c5e0fa40308e3504be018c73980c100aa008c69e858b081239e41158ddb082239046a5c0431a8b08e40324289851200e26a1c021002e1c7c0864d41804a40b40224d37999e34dc1de806300be145469fcf3b02663dd269ec0b507f2108a69bcccf1a6e06f2677c45319dd34ee2118d398b0e15e269bc021002e41fc02f85151e6e04cc7b84ce789aa10820dec063037a37bc783805f1d7e333c28a81371e0906f666781bd077e017c69b8ce71d8534de02f85151d8204cc76b41bd9be6333c02f8ddd1bc204d428a8df0837706f40dd84589a6b1af435082149a6744741d74d318042005c26a84d9021d34be2f385db090934b62d387709a5734943174d298af215dc29083e29a4b030405a85790b120ab234cc0790d31348e2a2875e9a3b13543fc4d1b9d06060c73f4d199e5204cc7b04d1780c6017c788812f1da93446218880789aa201a687c5f70c65192632483ae9a1b0ca48394d0b888e12f2683cd071bc2371c0b58dde9a0f341c6e5816f1c11341e0b881691b91000e009800300dd33d602f8cf48fdb0c443f647598eb20232682c0ff0889340e106820f1c99209e19282fa903b3c6c71481331ea9206e40e8827095e206a40ec499093a207267fc12d1c3133ee09c8f1299f3396c09a8dfe99eb33cc67a8de900be33de0968dfe99eb017c7098cf399e604cc09c8eba99e73b440978f0c99e307ec859811a99df008400b810c99d704cc7b44ce7825e04cc76c46c78c6e1b1c3c14ce5802e008c2c3858b03d93346668905699c31004317450f8ba2143a66dc0711c2533660998f6299af37fc709812d1bd13356108820f1f01334e00b802303d532c6658872299a31c3c3904ccf816a109a4cdc4291336323682c9056933703fc42646ad84be198a34ac69503ed1a6e2f385eb03a103ce07980e902ed198613681f68b53043408384d707a105560e5820280030c3411c866102aa000400785a88cc31a1434186ab0cc21a44001808a8d0f131c0ad45a984ba266a279c18901c2046a14ac26503f50a3e028839a822305cc088422380fa15ec0dc82230cc607dc343869b052a13cc2d44223851e088c356912f09e6473414d85a8851f0a441478c8d0b51333618b8a4a883b10740624ccb82f21d2c0739004998f2e0c1888aac998b331407d80ff1195331643b80fd152d330e030820500520312660c4310c2a17b265fc37f088a1c2438685490c7a14d465ec5c9058932e628e85308b8b17142a485330b82172430d90710589171635e876f058a171430d4cb789c232dc2e385c30afa429c3194cb789c2168c6574cb189420dfc40c4caf89c21322655c5910a3e15f2653c58b01320952652ce2d1f420ef47d147bb8cd21d523d7c0f905891eae3d587bb0f5d32860eb8536993b12e45e947ab86261eaa64dd0010c69325e2db843c8f570c443d54c9580fe020c12a82510b1230fa649c5490d7931fe03f808118fd1eee18e87ba991f133c25a87f8991b13a48ce4c899d9a05ac7424c878a3a14ca641c0bd017602141a3803498ff134c0bc478b8d661e2a5fac58903d52f461e984c88f93129482e4791896e17bc21887f90c1a121431590348f0f1e1c07e80fb0f911e1e3c380ff0f211e2e5e88bf50f152f4618a8bd085a718241694c758852124c21f4c658c12046424980fd08d6416421f46b380fe009c00c80810d6605d2630c62d02f1317e00c802903c931062ab85ec987f006401481ea8c97192c3bf4bf586221e1a5e9c60d07712f4618f87ba977f) (q (ReplayFast.packedGroup 6 0x29aa45dca4b062a21f243bc0b9016e08c4016815c90eb1284251848d17dd2186430831f0622228a430ca43104b0c5443a482390420c4418f889c904321bc18a8a3c8fd72b542cf8ae08fab0c7c8d047c5862e0c7c18888988f870c5c18f88ba8f6f291418a88768f631ec418d830f10d11ed6524831510f51ec6435831514711ea6528830f14751e8e436831514751e762698cca8003098400046f783161bda352c0cd0d491e6e2ff8cee8e071804381433984ce0ce239cc593196d1a1e0c686868daf17cc66043ad88320eb2369c0d908451a462148c648d1f099c348467980ba1a3a0e4c1c9191516ae195906481c303b439c40c181ae1b4a05fc0d50cf1017e03c807d1a42410c68f807b1a2a47246898d491a4e17842ec85aa804b058c0178161205a065c01a4023804603041188021017e4014879805f045a02bc070806305520094816807508223554030829704be2094166850508c2062401a8bcb0dae0d1a3a3c19910c1057e0cc815e8cd3153400145ab8a9a15b43ca43ef862e0c443f543a187420fbc188880887df0c4418e83ef0b121eb21f7c3110cd201f403b807b0f36160c3a385ab07dd1e6e28e87fe8e8706fc10146698cd216242c387428cd319a4410858b063a1ed23a1c31d0f6119a618e879b0b16208c3ba851d0e8619a43a487a28f371edc3ba851d0e8619a43a4879a8ed703fc63a474983b214ca31dc4bb07710e863ed863b0e921f0c03e80770b12162c3e787d50f8a0dec1d087748e931ea4148879c8c771f6c3ea8ca30e9218ec64f876b0f29327e65190a50ea616442dd476b99461d0c334876b0f5216242c587cf0f8a1474298837b0f851dae3b587df0f3a01dc03d824103ae327a651c76b19461f7a3b5c76b00fa01ec3f185810fa91dae3a1876b23321f8a651c07d19561dd43ca8c9f8ade1f3a64cc27304113246016801b03d5322e16d8206990b06fc10346958b7e26cc30f400380061a52601c19f0a010a560dc8294977f013c087486390c60c3c18a88b0974732645df8f4695ef284c60385911815284e2cc8593180525b61c0837f12d9218607a9004909717b41b5881b8a5200ca373cacf06222e8a335c55f20610fee0e383fa8cc303b485142d185a2198442881d910c119860ea81d710ed0b4641d884b03b620f20fac0e505ba048a0dec5990c6a1dfc335867705a217242a941158926126405ac49f185901562a68660802f015400b86e7037a017c05a83bf19f502d602f822d1c0a0eec40d8e00811f13640be4055999e005c37381bd00aa0ef4047851700be08b43178d2b02723c3a047c05f1a9e340202ac017190a284a00bc1bd025e005a01fc4d50799005e00b8c91037a284c096829f0c4a00fc28b8c8b19c500fe31284c301f202d431284c50862339c1e64017837a04b46488a130dce06f414f86251a9e02d40308055025e383c69580171946372c708803f15ee07d4262842107d20e3c047811483eb0a7c398411599a63832047c1b304be08340478c9f0cbe04540fa4ca39a8202d43128d25084e15e428b8812802f353c00b4c9982e205a47544c91837a04bc0de813119fe06f2640c5dd0bd60bea509c1bd01f233d200bcd2b016a101421080170c5d206e6958d4f016a338421146e7837a1b9c40d80f91a2d206e373813903791e6630a82fa802f009400b84cf19451b9e0de806300be380c0968e168ce3179c1e642d789aa10c41e641bd999e1e6416b81bd00c619c43738e170c4a209428b8c8119c51b9e33887991c2519c6648879910360b5c0de8063030e346406f8c991cae395420b835f0a2e1b9c3388d2d1ba519c633280b500aa008403b80cb008619c413584231ca60fa4046816702d6284c70546e780c6395c02f8dff08d2105c06086e7075e152c2a685b51cbd3466648879910360b5c0de8c810a2e34640318e651a6e375c02180cb0552061c698862e9a6f018c1548d2d9a5a18ba698c0c1016a018c02a802308460fa42c583f9045639bc71e841304ca019411c82ad1c9534b605a84090845346616b85171a5a06f44128799190218ba412c4db017e018c02f80250042178c2ec822d205a401424484690d022092640c021002e17cc0868c80995b26cc2dc4c8580be08b464285170c4a338a648c79905ae018471685170c4a0184648829719c51e6616b806300c200143cc8cad1f463bac6b086251a62338e68c862e995b1e6416b8cad199e145c00280631a6e338c3174d37800a350a698c021002e114408484d3098932b66988cad007a1e640de80c1016a018c02f805500463cac69e819108463f747b183e90b16102420980cf04563ad47db826500ca08e41568fbe9a630b5c696c6251a3302d469d408f847e023a656c81b0f32018c69b47999036017c1de8d19077a206c02f8cad05ae333c3cc84d1000a189469c8d42995b3af40998ed290370b5c00b8025195a0e6c2a0839908a60894227881a995b0b5c010801720fe08946564cef8b321542672cd2d078532b62008d2b103532a62638ec89037353c31747418e82395c1e08fd28e830efc1dd8e5485af1d040128021002e0b5c26884d3099e0e6440d810f1959206e0108017021e018c40d8def07823c0240dc3bf077637b216bc741037a136c16b80b508421004654881b195b018c6f88f05077a3c0a654c741016a34c4210474f9366) (ReplayFast.packedGroup 6 0x12545344f3b89ae3ff4019810307c92d765ae8ea9861e0c5c48d4b5d9d5224725a3cb4712d529e65ae831114f11e66601850109fa06743cc4d4f9a9e2a7a780cf0116f12bae194832b15d53cde2538b4e9e673f3c7e0834f1ecd2f6e2528bda931b138c270898c9e233e6c66a8e449e0f0afc1b54b47861e256a59bc0510219298e5318317061e2932531cb4714c52bee59b832d15f53c061888aa0900b04844024d439a86299276cc60f1db13bae26986da81d303a407585ec9db30af41794ed589b21cfa764c2b7056a2bba761c4d9083d3afe0778484919f0ca44674ebd812605e275dc0c501261e7275bc3111761256618889589d530c444a34e7989a618ba613cc27095239e2613cc27093a2f9a73cc49317e139be25584b317c139ae1fc862e8b071214379847e8437086c1e585829ccf3df47c8857b1f2939961b3806a822718040894ce989d633a2724c31d124536ee08c8f2c940736ec50149b58b2626d48354ce9885e41522a8c5910aa132fe07f8cbe8fa31cb467444cb8fa2132a6eac6010e2618ca413c4d707c9206e2c9904e8a4f18442f6846b8a4e206a089c70f200210bc275846b0c6e044c41347138e2611aa11bc593046d18fe31f865a9b3318648088c8697b30e041bf8bd89937326c3a84c77812a023a32ec0850cb931be6378dd518ed36460ec8d98994301c47248ca0996312946588a74846f075c64387bb046d245e25b87f88aff15fc18e8d908aff245c4e843f189ae369a11ec2990b7508de28e85bb046e08f41f8857e9cc704bc7924dbb862e36ea501ca0314c115fe28e857e9ca32b542c88ad694070c745014e4f8a3e181c2c8855383e6154a725c4431a2a32e240cc8190dd20f22724c7330b4e0f22723c17702f23906024810c97b712bc24c8bda9c7b12a42498bea97cb12bc5f24e35895229ba34ac2990d2938ae07881269c4f1d6c2854cd199a2142a33ac6751ff1389614885ba9c2f10dc2f64e0185221a526f6c5931b5130d653e8a9315360f4c61a47e989421fa48254ddf803a00b4086475b8ba21d6a6edc42f09ba415a6ebc4f70ea137562c88c709ba70de482545f98b4626cc2fc4caf81fe1f22391c4e10e4632ba6e5c42b07a612841bc843d07da166c3844dc98b2616e26e2c01d00620e624aac5f10a42255231ac6030c69309625284a917fd2b1e1488da8837b180c0de487590ea29e456384a1153d21d643a84a5095a29a243aca6f094e2a5208ac0b3084d02d605a88750962045461240b5816a37246e2499b89c6266a05ac0b51839372624884a717d537165ff848f189536fe6df8abf09ba2ac26dfc4e309c22a8a264c3d3099136f6258849f154936ee4e6831914c136e608c8f3c9b6f127c2598bea9b6b14940e84db3a05a103a6d8c0d7084d36be1c78d9e9a1f164c687473987a61ce26d5c4dd0e463fe2656ccad20d536a64da91989b4f10c425b83d08b4716642dc44c9885e13ac2d184c89b4713ac31944cd828e13326d0c5872029367e1b483e09a2f10c468b46758cea1c5a6cec5f70bfa2cba61dc4e11875242e0ed81d91215345e25b8d168a53184c29485ec9b37076c0ec89149afb13ac2708c4a939335f44e44d978bce17746cb4d9983b624226cbc1ff0ad9364e2758c429b23075c49a4d8f8c2217b26b8c1d5133935b6029804f079927f64fe8cb8992f32e464b873290af215c6b6490183b607644804d6d9ada35c242bc317063e215a6c6c0ff087d362e029839c9b13167c2ff86329b0f0e0440c4d858c1a17b2437c9bf064221ba48bc1d9122d360e19088669b03138c3194d7d864221e22aac55503e624ba6bdc4f70ecd35de28f859f0aa135d62e884e30a1535ce30982f690af0c7442b4d7190a20c644354d6d863635b26b7c31d10b535b619089ba9ad7172c2214d6981ae0272465c31f11951e3e18f878e9acf1e8c18f91ce9acb0c544364c3b89c630ea6b0cd610f511e9626a83910f49358e07381069ac30c5c1888b329abf0c445ac4b6f86222dba5a2c31116893576017902c8d73030c35c4d5784f635560cb83448e471c543914d53861e291a6a7c31116ed2d1e1888b469a870c445a44d41862e2cee1888b3a9a7b0c445ca4d3b94820c3c52b4d3981fe34de15a82c49a6310dc0194d2d8c060cac31a4d2b8bfa186a693c02f003e0432692c4d10db5348618a88729a3f184423f4d198972345e306847e9a2b16dc3994c35952630d454d4bfd8946129c5fe4d13832a03b40ae4d019586138467fc6c914e933d62e5843e99df0c7c4684c35986a2a82676d0a519d31d4c2dc4ce78c4a384a63ac5ff0b3218ca61aca9d0e722a523a4c51d0e9130be6178c348f871f0c63a4c2f8b3230ba602c5930b3e3012637c5930b3e31ba671c11920b530c62c9859f1861338618f88d495ab164c2cf8ad499bf10e42f64c4589d63112669c439023e2012667c01f03d5193e327844499970c3c5224cc186222eb265bc2a704b132ae6558311062e2cda655ca3d061e294a604c30f149d1f562c88c328aa30e9c2a845858a3e167c2c247b58faa1ed2509ca131811194e2c98652994712842468bec993f0e4c645c1e307c528466748cdf0c6233b2467c59914211f1618f88a28f83005c3e047b1863e233a1f8c3f10a651dde3e287b08b031ddc2c04c7590f60c6c52f4c21892a3082632c4a1091a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc4c18c8a3896072c0c5d4832716592816581832b06522bc24f0ceb913aa27841968a049d7341c44ef832713ed3a867b38e13026e3c32580cb01065a2cf274ec137027a04fc75c4239847208ec11a8ea084733a7411c8f16a2c33dd4401515f8242457630a848290b7457442d80ff10a1457607d80fd137d456e18b831d062227828acc3171255043e028810e919b233407f887882c306640b0515781fe03f4440440781ae101c210515586520cac5774fc79f8e06b40d388429f8f25840d28848977b0cac7e34b87970e2c941938bbca1df24744808962a02b0e7401890ee9ebf10c46c74f418852124421f4ec58b0e3b12763c42b01fa10fa5d1cba31d8d3b1626a838f01093ab664a81e49d5708ec11c8ede9c43162c80a4dd19ebe04cc79346a5806e1a92644cc891d8905be7558f4102de3b326e7c16f1d5937366e78e211b9a08d46e84e21847208ec7104e39886212d42424e1f88a60e726e7cdcf1c3e08fc71c4d359a6a0b12563c593158d454e018802f057d19c626a838f0ce21bea409c5891025322e2c483951915454612b90df81aa02726b8c52503c21bea50ac5f10bde15e2494c9291582075c4e2490b921635c450a498fa1be263a8a7c1d7137d453602981eb00620e728a4c0d70845450e00981f6a28310143b0513f8be217cc36548d391a603fc43f513d8c260bea89dd0310911154e3038552a27316442dc471d8be61c7289ac46f066544ce2f982f305ee066c7dc86d702491b7600e86dca263162412c512d89aa0e3c1e84e0389b6345a14ec05705391ad6314825305110a7602c805d1c0507760c481811bed0346068825d036a00ec11a8213053a1ad40ee512b88da0552389c5fb09ba413231bc6010e2618da872c4d721c9449e81083690069435621887f907a201448205061991e133c25a8bd180a20f423e4c42f17a114363e490610a193b3e26b83cc9d4f16642ff904e979f05c40b48ea696072f3c5a0832d160519a620c86689d9709f41184acf959e3a1a763ce971d9605ac76b4acf9d8e05ac7674915934e24cc0ed8914945f07540eb8ace93b7435451781d513b543560ec81d7136d1ade0d784630d6d33e667c813f02663cb26fecdfd027e04cc7924dfda24e37f26fccdf9027e4352893c1351c9937e671481351bf144960168106a24703a4083511fa0661d7a38fc4cf0e3d446e64784cf0a2a06741f284350249445e2ad85eca22b00940575113816e108a783c01b1e0d443e4e6910b862227ca884c19d025105260da8235029106a67458e8503523a22783c02f07351996018802f1e0d13be2778664917323ac0d688b8a20f223442481f311d5071e0e3827904054416870820901e2030c09151038c16183410480c30251415e0769056a2030dbc03546638dca0eac006c00d0026198a476c1ad034e22ca45ec8ed178a069c45e48ed835a069447650fb80b2016c16a50f981ca049a87bc281041143d60cd8128a1e71c143b550f1850e16fa877c05303d943b62c987d1190d43ae1bd90e98b721eec29850bb905e0c9485d50e59ffa0f42278c4f102ad36a62d0878099cb339430c4ced887212121a1c59306860d641438da88afb33b42be50e38e5a1c1429b82c30885192e301864b20c9052e02b814aa1c3072c10350dd810609e406250db88220d8c1d450d582663c6a864cfa705963f3a863c0d100e54306300864b22f91fb67e8854d1f991f062cc8fe8802f1f0400b87eca17b38b42a68e56a1770a1c1aa50b98b1219c41f150b5833e0d1a76acba504610ce60c58338993f026476a4aff8b16327a37dc5870df507e62a68aff223607e2858c2a7054a0312857c051208e0422856c0510731429e13b8358a13f096412b82a5046132de0498cb6810b01fc042840ea13b047c81c5097823e0bda84ac08100fe05d2000c0cd0001207e25884b3103d424e2158442a123067c1a2508f862224da845c4352009420e1f08034a10305f40bc80e713452ca659485009c2f185470b507f924e0f4c490507d861e26e266bccf319ad41d61c68433079941ce03883c899bf184466f4fc5810a3f12838c32b0652274a144c21f006a0a24142506786222ce282cd1ab02f10d0e1928342a0af06540925055818642f2828c289043d1d960168764a097008c0bc817d010240dc073917100a200d47e2c36900652dc67e28b53094e2dc27e2c4a31f893cf61f0852306d20f8a5c9c31d1e79287e1898a1e957b2af41888b92a08b33ec76b8df102663b0267dd03d19f6381281ec12d025e386281dc27b04610a260f78288a07340c42425037806200b485b9021a05a00d26a1c2f705e6066c0924c099a860c5c604501f86f20fca809c27f0409404618b8a429ff33fe47fdd0051c8d3fe60cb8e469fe33f3c7f286311fcd3fb63098f750bd93f1e1948ae6970b2e7c2718b849edf25144ad832712d53c467b79211127133567888e2319aa3de26dbc4b11b6d3f162568b4c9f872a541888b709f730bdc7cac0f10bd93dd615d8f748d9f01343674f9185ba17b27c0c4751efb11b42f64f3d862227aa788cf3d1e213dd615e80329ee30c5c5584f6f86560cb44a34f6d85020812675c4ab09622f72111c26d044530b672e8ceb1e5d30967d38f8b041e396a5f2cc2517ca30b2582cb050b3e2c0a7a3cba106222b2279ec213041a38b2632cc651522) (ReplayFast.packedGroup 6 0xd8c1af800b1d2911f6211814d205111de1fa8422874b0e94743854b08ee1cbc74d854d1d2613e4369901d0556053439f4477874a3a1c2a584770de23a6c2a68e93203a15cc27c86d3029a161c2074477874a3a1c152854b02da07a474d854d1d261a240159030874b152c1398bab175e0ab412b85890ae5072e0e58204870b098c890437180261aba19fc1871d0509f6099916a83f70efc1e08cf083ef0494091846d08ea3e420f4cdc71d1a3a0c009816d196a32cc0f485570aba056c74b8133230a39fc16e8f7d024907a66e38e8d1d061a9c09f8e9682b7137c6e3415781b235120a6c42309a2109a06dd0051d0101b60c18e8280ab1534838800d8dca00341d740219d1e265c74440139b8e42cc31880db005e03b4740807900420cfc0098e9b04ee0a0c13e82811d163a3c7448e8722560c3402d805500da3a4c8808e99205a3a543438413218501b601080131d360a04743806d04fa3a2413b8e8b20e20534163816d025200840098e9b05023a1c13e8e89037218c400d82771d1641c402d80ed1d020a0c747830d225603bc19f807901e2036c0168cb5196626c40fb815b0d0a1a0c35581570d1e105c1198e9903d211f437141f78042004c74d82811d0e09dc745907104fa3a2403681b90c6207dc6e3805b22560cfc0768e8100f207ec32b91cd08220e9474a846320360dc20fdc02100263a6c13b828301da09f47408e8f1d120c3400d8e8b05023a1c83889b1037218c46e3802f005a44bc22f868f044e08cc0f4902d0a5a151474a8e9106c60f4c1de803d070901b601080131d360a04743805b01da3a0413b8e8b22560cfc03c8631005e4434890841121b101560098e9b01e203bc65a8cb317c9004e19f802101da3a0403c80f101de18c465a8cb300263a2c13981fb00aa371c03685631d2501b6743805b083247340678e8280ab07ec349802100263a2c1398e8700b603b474082711d1206e419f80790c6211dc8e680b11d2601540368dc683f703b4740802100263a2c13a8e8f04e23a2418682731d0e06e4318802f225e445a009c0131d0e3a3407780f1005a0b8c6cb8206802741c489586631d32106c19f805b01da3a0403c8631224244748ce90a902da07ec749854d00aa1a8c00982c7075e118409441fb81e203bc0178cb5196640d20a5c8590296152c01e81fa8cc700bc33184190e6e3a4a331d12b1b8e0cfc02d80ed1d0201e43189121005e05b439b8e930a9a3c5c35183bf058e1b6474b433f81da310474040218042357474a402182da431c7478021023e0d1a010c6631d2616cc74d8415067e009c010816d018a031c8638e8f0e6a3a1c0768e810c6200bc035854b1b4a141474c46638b663a6c39a8e870a9a0cfc013802102da031406390c71d1e1cd474380ed1d0218c42088da51d32198c620c1811d05198e03c86a30cc60b1c6204da580f206346d286a2867f431c74787351d0e41c4746833f1d15431e86380f101de32d46598be50b62431a880c47b00d5431e010802702da431c06380c488ef03bc076841b0832105474c8e931d2a11dc88050c79d3603b4740818b0e6a3a1c02d8631005e00b41188e8903720c348639117844e15ec86cd02d1d29431e03c8631225e473420c84151d26410c74a4735a2ca1cd26cbccb3196a05b40948611222d1cd601682028c631cd412d802d04061cd43188e9b04de458a318c73504b600b4318473580423a1c0b690d88d5f05b4092466b824a39fa2b4c2bb1b2e14a2231c211218d0eb680d8e9486e300f474841af882e06bc749416d9b8e05b48c48e8e835f106c2098e9b1d2a0dbc335416d8d5e39fc74180cf032a3a0403c819d1d3215a4743826b00b605fc05b8cb519660eb427a8e9b1d1a109c312850706e23a4c20b815708c61cd4745834f02da06ba39ad113016e109c39a86f0a313066c859d0b31d0544ae0698e8299e33a4480e8e928ad3371c8a180c3196a32cc1d684f51d363a34171820919e215a48955163a2c63a3a8a1ce831b8e42ce0998e7e93633a247428e8b04a208d447f46af82663a0a318c56104090eb61d684f59d2e137e09f8e82875b3a0c0618cb5196604cc73f8e8d075a3a1c171820919e2080c2b2846d03950eb64d881331cfe3a3431283711d26033c0bf805703363a3c13781951d0201e40ab84df2242443488e819d1d3218c435783ad08c213d21d6c3ad075e01c48a144f59d323a040bf84c30982141c27a84c71d2a40b46338369086600fa1b8c4730ec640bc26184c106e23ae626783cc8d5f152c2a686af1d2526c620d8eb91d3206744d84eb98832106c20a8e931d3244d474a412b833604aa678c203005a049a0fdd03106ce3a42005ceb9084500260c780590596002489090fd221a003c0fd40098012002c67846ad80f606e483886ac89e707ec85984f284471054111518784a208d410989029f2b03bc7ca51858266460e0918e7ea3030efc28a8e96a2ff059c0ae517b830a0984320517980f6099c89050d984be099474590d91d1145de38d902ea2d73a341718e7ea2d30674092516585c63a328b1c2df1d19354603d8d50a0e308446e34f178a9a106488e910d0756004c02a4eb987ea3a42675ccb5196618ba620c19b025211c474b83bf1b8d1ade2a6835f08320eba0b2c165069e061435b4be58aba31025d4cbe5147312cc6754319a2b6)) (q (ReplayFast.packedGroup 6 0x12e455584bb1536122c56e87030b7e1ba43828dd3151224bc26882911396162c35186da8e0716e42cc8ad3125e01c41e4837f0ade2b2a37cc1a907351bd62fb85f10642272c2c4862f0c36133c3b48a9b15721c142558ec68de3134c28c46eb867a0cec20e46e38d2a24ba36cc4a70d611abe0a7887b064218bc356c58b13951a8e16684eb157106ae0d585188d27127c6dd468981fa12a478141ab89a61ed20a7c87b004a06ac524814f15711a1e038892e8d0b462c4e541c5838a14f43af46799ba2394a335c1d503ae2b32334c5930fa232e2331cc9b0b71036e2cc80da8c632f6c71e8bdd093a30722e7c4d507a10eb622983ac8b5b01ec86b43a580a2387a11cc3a504723a7a2b0c5211b1d15768a9871a8a67121407285828a3726f418889e28a1f01442299047021913d617a82f704fe072a277cf591e3a04cc716436d8a8215ca1b4c4cf0db507d621887f907a201441cd802f06da0da41b3847f090a0674851812303ea00d436b44e9862227d226fc043070613bc046446389ae05f2208cbd917c60dec60843ff8622255a1fcceb715bd0f765ad831114ed0f6e0bc917102f90f6609981351bb10ebe238910886e3158487b400b882a002a1b1c36306e225ea1d6c0511a4e0e721d2c08704723c5411f8f20870b299c1c08a6886e325bc1b1837912e10d8e4b6896e8697233407e80fb15310cfe193832d176d0b9620983d8859705e40248176852b03ac698427d809235a213cc0490139089e5758afc83fb173c2ec902883f707ec0fe8e11041e3d5a0fec213041a383a0fdcf511c1a08447a741f98c0236046ea87030f0604b428741f78e5a1aec65e8532807f0e4401f41e98b8610fa0d7c58b04b106a6017801f020d063e0c780fd01fe21f20c7c8d101f62a720b6c16d119203ec549416d81fa03fc439415b91ee03ec56f4151987a138c62c414d833240120a5c5dd0bd60bd208bc58b0845036e28d90e8815b33e4750406f8b120f8a036cb7d06222a92031c3750796327a030c5cf105901561898a428057035c04d40218bd2176c179401387fe367a006c0d30709002e1b0899880132ea477e4003a286000c06c837100123a4c239815b1d2d00266e38e8b00123a1c1b8846100163a6423884f48017097c6e38211082e0cfc00180c700c20032004c01302da4594091400383d2000c74980090a960edc010800b067e3a62005c47b1a3500260048e951d36000c749816d00c6008403689971d1215ec0158e8703720154005825f1b8e08440098d4d0d2644bc6bc822708460fa41ee815101b500860048e9500fa000c749805500c6002c0158e8704be371c108912b02da02b46a8806f004102b6005802b1d0e097c89580091d2a01f46e3805500063a4c108814b0a960edc0fd8e9708e642ca037c055001600ac743825f1b8e0844895801302da1a8c163814c80db3a3c0c28e828013000c74984f90a9601b474780031d260ccc02a800b225600ac743825f08c2002473f847906de32d46599035002605b409182dd1d1901b60018e9306de01540318dc7001600ac7438211225605b44cb8e89205e13e42a5901b1a9a1ab474890d1007a195423183c11d2e11cc89a8e7f03223a6202ad14300063a4c009816d024a11ec0d78e988007004c0b68003015a0152001c01302da000c163918300da01ba001c06f1b8e002c895802b1d0e097c108806103d23a6c00183bd1d22045c0fc83ac822f004c0b68461022e19aa037c01302da015603786eb00a901862a6818e80ab015420884171d2a018474c4055801600ac743825f225601540c740619b8e06a41de918100c106a6005802b1d0e097c6e38211225619a40c7406f80de063e0f48e9a80df371c005802b1d0e39fc12f8211225605b4334841900aa0efc23084691d2e3a6428a850280c33a441fa8420805700ac13c8e8905023a6c0058cb5196601847498567069640c427c83731d2a15ec0378c851c2e0724746406f9d120a1c6e38e8504a2084c0c7406180c20eb401582791d120a0474d857b00c209fc747800b22560a1c0fb806f03520d3c74141f79b8e084c742806f837e259a030cdc71d220ef4030802b04f23a24005828700de32148c38e8480df371c13e8e8280c300ac1408e9b083209e4744807b04fe3a3c12d800b2256371c2a5855b03fa07dc74a901b1d2200f41af83bd00c201ba0fbce9b1d1201ec1438dc70af60d8c0308975077a3a444b38e8504a2063e11a891080c3152c20c912b1b8e015c009816d196a32cc1098e851d1a259c74883bd09be0eac74b911d03ee44840c78e7e80570184005912b1b8e015c0b68cb51966217c74a807d00563a4c14a841106c6084c0f48e851d1a3a6c5a18d470e860b8c16d82e504c6152c2ad8e8f1cfe17b40c79121223a0eac1d78679077e0ef42308e991d2e3a448c086251a1500ae030816d018a00ac2b39030852b01840b690dd018a3a240f48e9b0af61e9a0a6c2cb2305002e745816d00160a540a68e86852b09cc2b38cc2829b002c6598cb508fa07a474d816d00c632ec7448269029a1b4c1f483a503720ab413a8ceb1d1e0fe42018e951d2210542bd836107b61bd437c910d0d5613a414a8227065a16b2005c3a5196a32cc74981e91d36108c0a6800b02ae0fa420c8dc704e23a2467583f908063a54748857b077a0f6c6d683aa8017) (ReplayFast.packedGroup 6 0x3aea425c0171095087600b821c818b005c0624033802e00ca5ecc0171ff92efe0ec8948976f0c744f14bab8b161b6a266c099193e05ec1e584cc95fb2d6c57e4ba98622247a5adc313062226f257ec9e3063a28ea56ec3111ac92b6e2c5809904ad2b66188814e91a72d541888a7091a3234c4684ad38712173a565c0e502492b0e7ca81248aa3147c2a8438386be0e0a55ccfdf1f4e15347f3471389b61bc224bc4970e252ace7c98e7b041e3eca555c1f303792a967738de7041e3b7a54fce631de92a6e0fd8dfd027e04d46fc820d1bf52a562c4871c9513046478941af813206ba53ac5891dd5297e8648f2c9493114c59b46518c160ee2167c651059d28ce1098e328b2b16542dc492989ae0f5a485c5f301d211343564171921624a20b7cc8902de05c40b48ea4800305ac000497b9b7e25ec5594a11800e40824f2c31113c91b367fe83cc8673062c19c830d0d9a433c0ac49f589a605da087cbbf021e0f8a0f4c70503d1102e20587609397012c0f549b1862a0c4443f499988a6042a0eec1dd1c12060c6fa499798de31ca4bdcac909d62a924bacd9318d525c627084dd17e125be7ff90031a5925b618f831d22d9255e18f885c925f3aac001491183360d5c82a48f7a16e05d246ac07b04ba4482469c4611b6e12645ff48d19b6e2fbc2578c4a919b45dc2b648bba25a179c37d416382c638d454a4163895e129453440f582c6344c07a802f227522a65de8b5e914f147c2a9487b89f6457a439c1351bb9217e8ab88d501f62a8207bc11f01ed21668188d2e907302f47ba883882032884441810115d120e630a90d322c120b607d80fd1479032e218883080cb032c032482b91a603f407d8a9e90330abc12847d78bd213d2135c0cd00c9099e13582671f2d175e2ef85d70bca17ac76a47d391761f46188831f11511f0e19690648f831f0451f831510e11f0618f8311113d1e9e2478d748f0717cc7af47818c1e440a000c18b00011b8e26786e283fb13440fe44078a26101a18cc23306311dfe03f88a68e4b10c48304023a00a039c012862b004602040179021214205f2391c0d722811bd615e8fb88ddf1804674422380b6088a098c131207914a615d85288d8f2fa45fb84e317e51ab6027906883db013c0198107134607b41c690e48d0b0414081846a8c6f09fc104414f829e20e2184c4b703ea10b20a7c14f15860c24555849914ea2b7431b8adb029e2b0c1848aab09c618043644637829e107c1848aab157210bc34282fd0c6e28ca342c30915562ae4217814f15862b7430084e30d0a182c1dc84bf0e461b1c1e58325006a1e0a342c3091556053c5618add0c02138c37a8ad915a616bc3e0463786122aac08c814f15862b7427186ef0c6d0c26184872514e90c261848adb15ba2ae42fb814f1a010c8e191919c86131e0443d87a708c2053c5618a750d5a2a6c342877f159615bc5698add157217fc27083088d0b17bc26c87c30dd20f2400286848f871c148da8ab88d5b29d43c0887b0f4e13641f884b706ea0e3c565892f0592328435686da8f4f053c20f47838be61354342478182ce1ed23bfc37506fe0fc454d474382321a2239bc0710e6b0dfc40c4725829e12bc561471b8b32198a342d0290d091c0e05b85028deb053c184846109f91bae28186af816e109a344c32d057243020afc15f09091a1e04c866d89b24162184c309159619b456d814f19fe2b0a336cad915ba15bc7538ad286132aac4978309153629d40a78ac308621b2456d84b7095e01c428587250cda0f241ba837b0b9e2a222d5c1ff03a10c260a78cb11585053e53a85ab029e28cc3e1830915b616ac17e906d193a12ec34385558216335a0a7c5ab06122b6c2f78ad9029e2aac56e86030dd61664569856f0aaa1344357455595960c2456d84b9193a15542d5887b15120dec37a8a9b02160e5c34446f5899e07d20a7c4610d0e24bc2d5887b06122b6c0a784db0d22046454d84bb20b51bae0a784db209e2b622aac30915b6053c26d8ad90bea183c306860b14662b745558ad318ea16643bf867714ea0e9c2aa45ab925e053c26d8ad915ba1bac51985ab14be1bd414382912346272c0cf8347017209ec65384228deb2b640a784db15ba1bac51985bf0ea2400483286ef865a29222d5c5ab053220ac3c046eb86122b6c0a7851520da20e2371c4bb07c91a1e0a7819d0f6a134c09280ed01ca05da2c7c6ef06ad0c2656e814f09b61f4c3eb91990ef21da4192871514920ca452f835906260c244e590b109f62aac82f8ab88357148437d414f925e053c5658ad915ba06ac245868715b641ac3b7864d0b7e0a1c2b586e314be38044e586eb151213442c587350be61c0c2c746eb891629d41bd90728b1f21ec3438adb029e2b2c56c8add0356122c835876f0c9a16e42c787690dc6297c3e987d70be62a6c0858d8701fa2a2466e8a110dd60c020a7cadd0d0e2b6c38d887b029e1bd238dcadd15b21a1c56d81ab09161c6c2c486e314be17c4835876f0c9a16e42c785bf050e134c31791a306b60a7c166818722891cd614384d10c5e053c04c90cd23451c6e56c868715b606ac24589cb1c0224ba371cad90d0e2b6c0d5848b0dc51c0e04c86a3a1020962343c1ab14ea12e455584bb1536122c35186870eaa19b41e483c706fe0e9c565856f15a51a8e56c81ab14ea))) (q (q (ReplayFast.packedGroup 6 0x1b365098c0a8d870d6c1ab88b504ea32ca349cce71c3119c63cb8bdd0dad193e3388ec5071e13542c390751b66012c3668d71005519260d78adb04e23b521b2c05d06ca119c32446198e5a1c1429885c78b8e110a251c4a30a211686041807f04ad086e28e89fd0436321a2a9c51f0b3e154a1e3cb3b14ad0c8e1ba83038b0e34a2169c30f236105160a284b31ac1068e18e814e828b1a2c0a281a3062e0c3c51041a3828a288c1888ae4828b0c8c0a2831b062e21f20a2c32310ae2d141918cdb0bfa18643b8867d0ece1b0c30b81a3028a16242fe86190ed21aec30b83031086042c169831f14a6294407e80711bd10b4e458864f10d50516181884305a60c7c528807114b223b408c8143028a37fc0b480e11c150b4e43588af056a01c452c88b302320b4c6ff80e11326382c71d830d1131068e2fe86190ece1b0c3b7864d0b4215ac30b83031086393c46c82b5063e43ec3c68693116e22bc230859500e216e470985bf07920f1c0d1800d06be34ca3dec28d141d193e2fe861701fe193c69b837503a634a2198c099210206ba197c29113f50c8e1918b450d2a3aa2191cb4502ce17f430c876f0c9a25ac5a483190f7a1efc1198a650b2a194c4da832f06620cb414d832296930c445a285fd0c321dbc3268dc9169125ae6e4896a99b7185c2bc4a59896a396a431c0ff10c523664358a5914a2069c66d46938c2e130c34988d91ecd35a608281030f2d354e33886fb020a040c76287969aa308447dd49bb863e0b42480c90121de075c4dd4a5581fa03fc4364993824e04a401680c30461086e0e9837504351a4e34990f9132523b652a831f1165236647688d890b3148442c4d4d8c56412a666c62917ef09641a68256861318341844b6d81a645ea0b2c0d302c91546302855092df43e45fb421b95b6086c64f487d90d621f44b7888089232db42488f3696db127c5b64c458bba2332620c01f012e01446d9439f80a20e7a226c5ed06d611348564c3b83a6366251ec02f076235a24f2ca9d06222dd24dfc9e5137e0c4c51e49e5863a279251fc32d147d2d1661d8b4514c130ee1878ccc979f310459f831114b525be2c9896e8563092c1584bbf9d7e17b2428cd5110a20c4c4344b41863e35ba429c31f1a9a214a44ac31f112925d661d89749607354c52e4acf86220c5c5a04a05940a2c0a50fcacf179e373c7a1415182a21384622483b977e20ec18e883c9127287c44949d393a60c4c18889b693a7274c18e8a209ad310dc2c14d6586b2067c0cd848093db27b45228313138d0c668ad831920fa26ea6a8c321062a26e26a6c31d1b05351e1888b569a8b0c0406f4d3187a629b2696c58b0e4d346e6788d1295eb0c4457a4d13939a0c4c5254d0d89f61de2639c5f318e5342e34b83469a0346d455d4843923a0c7c42149ed86220c744f64cff81ca45a267cc38d17c90426074810899eb03c417a4c2b8096013c0be4bfd8872326a5a6c38d169927be18e831113dd12c65fe84b1185533c618e910a8c3b18743b487050d7633d41624ceb8622252a674d1db06b132ce05b82ac89eb176c2f485e10bce17c427a80e5024a030c0cd8cb287ff0ffc4984cdd81721d82661c273197b03641564b4d8a420e545a64cbb8e76109a65acc9b020d2b9e82b8ae69967149410280209963419c52a4c9b8c2a42720d2c1a51171315e30a843116a9264e72d8efd02723d9a3f4c7e913252166291885898830c3c18b8a4497d7052c0e5497592ea315a47fc8fb06220c7447f48fb92360c4c47d4bd19b22249a5dfc315064223fa5dec31f12692d562f985ed0c560f925a8cb4b00652d362f98bd917e11a2e345814e8d0b135c2f3868507c9272e12989cb04a9032e39280ca96972f441f2470f8bee1c3a065c39b01952cce255849f15212c3e0cf80c495f313ac6864ae781ca2e8a454c33d0189226e21b85268ef3133c3bc4875896a032a3bcc4b50a311c4e8848f2c8e1f138482646ef8d8e13842758bea8c97026426c8178899b133453c45c5823213ac32544cd9ace326c266831114f629dc19685c509161c4c2588a6e8b8b0cb443a44cd95fa326c2668b5514762d7c377848b0b8a310404c84628ddf46643b885d10ece1c3c5a886ef0b8b03e45df85c48ddf41ec5a98c8f0dde2d3a266ca79099a2b741888a7b14ee2894196877910eb194c0a7477989161c4c43a44cd95fa2d545a68ae714762d7c301831f056a466444d87690ece2d4438a842b08b2438c2978375070207dc2668b4a8b1f31fc2c786f0899b03e426647138e261de2266c4d909990cfe4548af911520cfc59948a991520c9c5de8b0e99432e941174c9b944a32261888ae698e710c429341379bf231cc7aa81371e1529c60ea81d714e131ce6fc8e0c98d712ec62cc8e70c4a0d6a48fc4090c5d240e481891e9883135c1f283d708660e6c026817c987b0c445db4c1d86020d6a332c6650735240e0ed8902975337f47ae4949975225225ffc0d5055d2fde0708176919b179c2f588cc97e7065c889840918c1221615a831f1109242e05c8422802f005c48546cd802e1b32356c0170d5920e600b88388d0b005c342458f802e163a0f6c01703d90a5600b829488d7005c2354527802e149a5f8c0171fd91e5e00b879697df005c8584be9802e3f125f2c0171e75107600b841c97bb005c7ba4bdb802e) (ReplayFast.packedGroup 6 0x225e5d28a5690ef35cc0728d4290af14b4480483795aa053a2e0c5c1106d03de21c80f68107020c03f8254873b0e744c38c76903f2b3c58147f9880610146a68e788faf288c213476d8eda329a3d5c031199d1b5636a90808cc34754330817688f3074c69b43f388f20fca3b0c31f112d1cbe18e89de8e23138c46b41ef83de2fda221c38108851c2e474831f15810c864e0832110e11be61f28b4b0df20f4202acb9300a919c62f78a5888670e3c44c4347805e2ff217bc43315a5028682180351806067c282827521220d442f280a10bb20d1c17b8c9d0ace15da0d2c349034905b60b3816c8cd719ac88745ab8f3a093473c44b1862a20f2255c31f12d90ade15a82b7126d11e618f83111159112e1888b6487f71db463043f391020c5452743998026336a1caca47062a21e21b3c37920e50d566e4814e85b30c7418889f684ff0c4c527422f83b227320e8c20904fe0d52009c617138a004c5f3822f0a4201bc05e81d119160e345ee86130a420c1406f8857169907465f38521045e01bc2c48013138a37143098bf7009a07441cc8a5704a60d9c04982af0e5e08042b6427986221242117c013063107be024827883bb179c6b48ece817f179c2f087d680271b4c009408988620e3464d8087872a0e343384013810e02fc57484d70026122c4e286170112207c6db870b0ff20e541c681030ce218a41fd408983de15da043c0131cde2bec1a184aa802702240ee801309ae17c411785890c5e3cf401a835101bd004e30b81dd01120a1c11785891a520dd46e290470026427c04382d907e6112c1888b79172a2e845b58dcb16bd112e61a8a8f15922afc6e58a7a87e746940a742d9a0d61da43338705096226d41f940138b1217c42698e791a9a004c7fc8034845f02241438d1b112626d45e2814e83bb02244e28be70a422144153806f0ec207742c482570a4201bc30985f1213e3cf4022844b17490776428858917ce14840378089054e1d8412b82a51b8a08c2087c0e9021d022605f8ae9011107463098dc507320d9c8e48ecb0ad902261ad80bf138a2f9c0ee86170be21eac1178d290c52022426b86130a4217c41ac82d9067a0b7c0e8422f8a4217c46cf8289169a022411741ef89ae184c29085f106b631fc1ac82d9067a0b7c0f784790c5207460e8895521160b2a0eec0bf0c2e27145f381dd1a5218b4314835b06b20b6419e8955200e3fea2b4c4c10de107761ad80bf0be227145f381dd0c2e411c29084c5166e0b2447b8613130a013439d83990e220d9c16d856c83bb411c2698ff906b102fe4e28be70a4221442c4825304b201bc64a8761009a15a41c68daf17ba472443b861301721cec2b6902f0f06001410f8035017e45cc0ee91448ad3371458044798be218bc1fdcf3d051108be15d85aa8113184c0f783fb045e022465081cd0ad244f423c88cc97cf185c2bb414988621fe45a5814896d33cf401a4149835232d2068c0d106220522225c44b0c5d1d3e3a78dc895d316245f343f3829e0fcc1888b68896312c41f98ae897db322c67c4be7996e108a5f1c4d700de35a485c4ae995d230624f4c31113d12f1618e9174975337245474b879a022a724e2c1450c2e27125a4c9c3062629024e2c6d31839015602a89c4936726cc6e44891863e2242452c31111492d0618f888691070c7c188888286cb105c1b2496d86222102428c96d10a121be5a0886e9677089c19f83a714092ce630a85ed090a0b8401a427994ae09e405c82309603427c66e8230895712cc2558be295f712cc2558be695ef3e647bf820f1c8520662ac8d2e83a307442f640bd810601fc05980bd103107460e88bd884830a441204729a0661ca2575c1c71e3d232664c835885632e645758b9a8097012c158475b8eb6231c21788c895d734ac6bd8e4e8eb710ac21488d68b7b1d6c2de429580660a54072848295d346d46084ae5925e3b72193c32722aa2c0211cc239025e37321ecc3d9103a08fc5d4470b89161c2c3c64a9f874e12747ef4a59886e36123eac7d5186230ba193cba1178a0c9c5954a23817216d2113cb87044e0cb45758b388fab30e43ea8c3682a305445114a57a2a2094a195cafb06520cac5744a53a372317238dc5ff0e3528ce8e28c03091105460a88c6309ba314a511c15118e125e60388978819712d443a83670195288614f818306b2087c1419144830706040c180af213608b250fd0431aba160a0b7c16f1a0d284e308903f0a65226e66f889b0065283e81d86b4841b378c1068de493fb00bc1ce49fb87a218b41f148f791ee0d621eccea307b23aba27ac52109e905be0b7820f143d23460978f2a916f09d4156478d8f1a234244cc5cf1d8a2f62366c8990d991e366db88b68e831d043c649af9c620eec717499f88ae25a41ac49939326340c71482111f05264e7ce8a331ef5261e028839c92e325c41088a9e92e33bb40978f1e8fd3267c4c387e9135d25ae2a2901491db23b471947458e8a0844476cfaf077a3ec2377c6af210e109a141c2831a151b1e37786c712e2300246cce3f1cfa15ec73b489995ee2262331c5930cc522de257849d189522ce1c7841e916311a47f1478d8f1a3f5a457c93d023225fa44ccc05181921f671385be90af07fc899484390862fb45f0848d17f5210e4218ca3091e311a421cc2118511e3672d83bd1fbd)) (q (ReplayFast.packedGroup 6 0x17a42ef80c509de03946ac8d5b014e2b0c17482bb008611842398f9f022204341ae8fa3082e3d242298079194a0ea488e917922423e5c1378ecb1f5503167ac80c51c5906065248fa0819b0ccc7d240c79c5a015c06b8eb1006e01dc7ac80d91f3602dc0598d591ab604fc2778139014e3e9c7748acb01ca1184239847108da11d47d184171f52061c0c080c70caa19648628b6d019a1bb41d48f9f1f2e3e841ae82ef039e014401941819c5a3d6409f8fa709de02dc09c8ee9159611cc072817f94923292063c05701b2031c059807319aa1ab41ee835d05162eca062c4ef027211c467f8ee8814f3d6471684ef0272068477440638a3a018a051c5f11b41017642280fb1245010e5ee82f88017259c003c62b067e0fa411980072392002c0f082430a8a091c81d8ecb0e7e165c1e59043066e44641519115043e088405284190086082c135400b8bca17842ec85e30b1209dc202825907ea0112003c5e115fe0cfc2c4800704ae101405140078c5617842ec833f0b121514042800b000e095439f90bf2086036405282a9018a153c88a803904ea0a5c2b680a70a9a0c345d34007867e08cc003402583060a7a003d137215600d488a8039043e0a7c03a90e70302034c05280070af610541328296801716243158545010a0cfc012805f07d2030c05b817f00ba00bc6d99021205a44dc0cf86ff21ce0a8c01c821f053e08b41668075014a2844176800b01a601648fa833480bb16243158545010a0cfc0f1805d226e1ddc1ac833d000101762a2862b067e0fa42c482550e7e42fc1e580a504420cdc15191150072017420c804304d21a6414f433f8be2019604c80650c9638843369037018608c45674065867e151464f81e10d6617c4479864b01ce078c1b79005213642dc06180b7033216cc213847d03fa0d5c2f28001059a019417d434d8d72401219fc6b309b202644fb85890be218bc2f185d90bc21794666903704ee00b459b817a85cb069c286429d8a6a16dc2e342838c02164c6d1406589a60b7c17182fd06b20364661829d0af208cc409829f006a47d40c1834d1992319c23b90ab07d20a8c110804300c90a067f488b11e6109de2f883e30c5217b2136cc91185608e44d881ea84731b540f342238e0a424a0f2c1e510da03f453441e594aa03ec45f418b86c20fac172863f011904ae16381190c4a0edc09590f91ce23dcc09c8f048257189479c40038472000c57240c9803a4492004c4c50011007e00f891480b730ac0f2401f803e28bc6cd89ce803f269c5178a188003037c0178031003e0a0c76586970e76029c01a8039200a19740578277043e42ac1108001053d007e064812b003e17842ec802f0062016c02283b50315016e0648297014a09b402d812b0062087c111803500ea40ec20a80390d6a0a7c5e581b90af641e40c182330b59088e2f085d9003e00bc01883cb0317410c5f483370ada0a8c1dd86a70591032600f802f0062472422b8969040600e410f80c9014e00d4061828122960f2c5f4900518ce029419b82a3015e0fa402e84192156062c6a58220825700c40958969014e267c19f412b82560a0c34b873b014e00d432e90a7067d04ae14b85e10bb200bc01880a50d9a152c2b683a307620dbc19b8035008a40ec85b812b043e00e48a382229777357c0a74bb98772182c2b94b958da60d625a7c4d706112ca621884b70c1a0fc4413838d14d740c429949ff94d60c445a7490d921a2f244b1829113fd28b68118b2883c7078c0f0803292b328b451381f9145124ce4ac89329727351c5394ae98bda14f464848b982e206b442bc85721de296c0ea89fe834b22e40d281a717852a6e239812694a7014c0268bf6920724bc48149f99cb239742638e0a92eb27e44ba8c4e83f31234271842903f1259e2f88ae891ab1b744b340cd819a2352505c0e9134527e64ba8a5287ef0fdc7354873a08a3a744398131027637da439ce9d10e637824cac99505320a444fc499594160a345dc4983892612644c149079536264a3decf111edd0cbe197890712ba0a4c4ca432f8f7a0cbc5dd4b6b8556036408b4b03868200d41e580a716760cda580c1c7193209424fec01b13f92ba62c3900a8f7b0a643de4ad5927204644ae4ad38c1e0ee250bc05700ba395a20dc41b08323f82388c31f0e21105e7d184171f5126960c7885f0b320d2a132c05b04c92436486828d142d2436486829313492b3e3808ca691af415c6304265837209942d6471189c21c4241cc11f11ae20e410245258b1214940f083e294fb179c6458bd894b31384831905c94af136c82748d78c2a235a4fbc38f17c5277e67a85ec81ef0af407b463b8c1e18ea4e6c6011b1236a46bb487d89c212bc43e49c589c620d6285883518e926d629d81dc936340dc7234985a0a20a121c5c38b07262f7243bc61310ed24be0ec81d71379244e0ec914e80c719a4031857c92030a6414689cc845f240411789129203075c0ed893091ef2f446c881d713851d5e6a1875716860bd40618124847f183c2f78beb05e1000e001892f047e3bc2177c46d05dd219607d886491af0af484b48cd867a0d5a455c37f14f90f562548d0487230bdc5f28391020a0f5a1cdc6df07360f5244cc9b1149a0c7c45544e989d2273c1898a4c89d30c7427445518aa244e2207c3330ec6103a2a8cdd70aa1) (q (ReplayFast.packedGroup 6 0x2e7a111ca43066a25441588fc305aa2d4c0ea89eb067e2d9c1bc8b891742168c16182230ea50ac60958b9f064e187c3b7864d173a0ac45d0412b85aa2e748088b3d025641b41948a428257404459e82d50ade290c5a9895100e212dc5be8b9902560e9c17e83b71cad0cce3128e44864f122c1938b9f066e41b41994337864e2e7c16a8a43173a0ca64a8856f00de2e62193c4b316a50b5616a8a43172e2e744458b9b17420bbe031886085ab2e845a98b9716ce0dec521895103b214dc3968753173a0ac66e48b9a80df2bbc2a5806f05622e7a037c06f15de07cc303854b1d922df408c82d50d8a43cc7e1812b16a501be57781f30c0e3b245a9807105de3f0c07f84a91a6a074c03783270a3e2e6a037c31d13d616241ba837900de2d9c8298860864f34142db845b08562e22177c4b708620bba095cb9915de2df419383a7093a04aa193c329064d0cd63e28a4284c31354130433394860c5c59e432796fa2bbc08c833322120c9a199cb7d15de04643e28ba116fa135c5c484eb12de3cba193cf2706ae0c9a194caef16fa046487a906f1e5e2e842758b88861b07cc17cc00f03a332640e842f3a1f2338a177d12d083d0bb672885ba85d3218c43542dd8cea376a165c6fb00250a8e52b86f085171d3c0a74029a1ea0d6200cc02900323ab2137ccc1029d09ae2ee85eb086a1d5a133c2dd024d099618f88c2848f091c83c903084c3001c4094247a06240741b983e28487354472942218fd225ca10dc5f10ac1076e4ed891911fa076c49f420b8afe26a450d81d515a1073e17b8b5080c7164c03141cd963a2c6c4e28b16838303f407d8a26836328a451b84eb145505e60bc82cb0087035c021419b946a07cc49841819a262b848cc87690e0a336c0c08a9d14ee129c5c3837915160cfc3e941959ba60f720c5c329149506060c0841f031612cc53b418b9576060457085f703162b341cc8c3b029d062e0c0801315c21f74835876f0ece1a8480087d3032a298450181e103162ab443a84b50a7e2fb20cac181002617dc3ec87db029e13b468984cf0692074c11988131262001410a8219053e009412f80d3054106063e9818115c1062e3b3900115f2292a0c0d1990ed2429439685f7029e06045668c87043608ba0c0c33f1a3505fe2c98cac82d707cc00741659dca3bbc1078df282b32cc45968591165d044602489ac821342f472f40e5924a075c4e040e39c922412066cf191c4604cc7a940c79dc23bcc1098de8818b2fc40aa40ab86b622dc1ab40a786222bc2024c5990b2626aa021c409022e20a201ec53b01d1003e0078f58806f042c08380eb07a100460728a48801f38b409c813f09de3ba47d380e50022003c2398a9b10ee0eda007c011027e3e9c0628fa902723ba427780e5019e3e8c0848f49006e003c085843b08a63e84652803d06be041c0d480491d6205ac0c584df1f4a0fa41f0400f8336059c0618fa9030e03940678a491f4232940078127058e0bcc2fa860f09823d2420b8fa908a205e421d816703363e7c0618fa3030e033c02b89ff08ce02ac053835f007a066c7cf8079030e033c02b81c100860eac063865700e633541228910818f07047bc81b100620d7c7cf807908be00541c1838701c60fa429783e115e60ecc7d28f9b06a6467a021c6e1223a117c890838304c20fa45798f9a801f32947d08f9f1e92105c7d180571ab2356c230846d08ea010c7588ed5001d00de084813f1f4e031400881391dd213bc0728d591ab604942368f81006e3ac403f80490a4e1e5c7208d170ae900de7a484171f463ea40c380cf02d600dc072812508c201e402b80c7149205947d086ed031644740668fa4821304fc7d380c5082e3ea40c381391dd213bc07280cf032a0444758917f20ae11847d180e5006e04247d28a4902ca3e8486d83eb0eb1042603b905708c206540728057018e29240b28fa10dda4474066d12104b61972008c13f1f4e03147d4818702723ba427780e5019e015c6ac8d5b0bbe17a40088eb100ee00dc0ac82c705d20aec5248fa102ca03347d1841702fe042484d8f4882133ea40c380cf02d604220bfc0c304b62b0c8908461223a1bb2084c1471f3e00dc7d48057021205fc055cf9704ce02aa0bfc07704563b2c1198fab011609bc89440cd88e6415c7a4816b031603320b2c0e514923e8401b8ca508e60ccc81790571f4a06a47a48167031505660088eb1027e3e9c0628fa9030e04e477484ef01ca033c8e280e121f22a6c7a484611f46105c0b5817f02130604021cf491f3e00dc03b8fa900ae062c3768fa5223a45e48908f9704de35247d540118bd2177c09f8fa7018a3ea40c381391dd213bc07280cf00ae031c6ac8d5b0092010c0cd81951e92056487c8a9b002202741f381090df6114c68b8ca50999004620b8fa308c201e47cf80c3009201fc0b3800f039a00cc1ae80110752447489082611f3609141154011994a1014889400f9f4601e47cb82670dee45e48ce8011001e4474355868f075208cc3678ca482b306547a4807903363e7c061804900fe3ea40c380e5058e0aec5ee8121020e04341ae816708a6029c7cb8267061a02ac5bd84c71f4a0dbc7d18417194a2eca055c30d00f202ac186807902b20ce434184f0814f3e7c1158233048a091c7cd835319aa0d3c0b2895f09ba2572021c04900fe) (ReplayFast.packedGroup 6 0xee4836831f03a20184007840103e6107c2c7884681b70c9c0e68375014e036c8368bd3077205ac05381cd0ca2399419c8c890b1e141c2ec831f07d6223c444858903fa1c7c24e83a7215e3c1219cc327039a029c1dc8bd320da2ee42a08c89063e01847618889082a2232193c1cd064e0ee42ec841f0672100436d43398806107a193c32717a605ac8368efd21f202b2193c1cd0bde409c1dc85d917a615041b48c26839b07345e9906d064e2c9405383b90bba194464483a7067212542478b2b10622c7a193c1cd20da32241ca80a70b3207340b583b90bea17743288bd320da0c9c58b883107a2135c2658b22864f32241938b1106f23f6c5118422864f0c744eb81fd16460c9c59043eb863a214c2c789d8872b0734053841520da0c44441858f00dd0c9e2508a58839b41b432880a7061a0732179ce2111fd088647689af07820efc7d641f983f23fbc1df8e6c83f30eec1e08e74839b19445e982f31291029e3288bd303f2088405382f317f1029e5e9865104420bcc8368bd30ca205ac0e68221014e0c9c1dc85db0bba2c344ff8395065a2d5a1cad17d10661df45ef86bb08f227ea193cc0705e70edc3a040a7839a0c44053865112a5029e0e6865120da029c0fc81cd05de073417981d902d634dc35e8549190e0c9c24c865117a63142193cf8b192205ac77e804f04420ee42ee85a885e707e41dc865117a631a46268c7b09c60bcc8158fe485e7313424c8c68844308840e6865113dd08861dc85d90bde0c9c11082f31a4e0e7c710810a85e707e40b5865117a60bca110c32720da19440e8837503f22f4c2a2822109fa05441ca43278ca207e40b583b90bb22f4c5dc832710250e560078f8d041e3972193c45505e713f40a88efe83f3163c0e68651063e22920e6c327039a194454c83b90bba1b8c8368a3103f22f4c53982f312590c9e32881f920da28c456b82b109c60faa0fcc65117a62aa20e6c65117a62aa4836865115ae28c40e6887914621a442758ab6839b10a40b5858f0562138c646884c82d719440b58327039a0e5456b8a990982163c158883703f113060b58651039a0d2a1cac1cd02d60ee42ec86510bde0d2c1ca8e2113dd0e560e6816b0ca20d2c2c7832717a603fc6198fc309c6126459a8fe4839b05ac32880f907721774413839501f20ee42ee816b0ca21b8c5e98151104e0c9c0e680fb11d6238c21783d6864f05ac1dc80f90bba19445e98aa9064e307c4138417863e2372193cbd30ca205ac07f8aa882d72f4c32880f90772177483681cd02d60c9c20b86e30dbe107a20bc30d12fd0c9e20b81cd077203e42ee865120da130437181d1001e07cc26683ff064e10544a444cd839a41b432881d1001e07cc5de84168983105c0b581cd20da19440e8800f03e6123618f8922882f194483681d1091a105c0b581cd077203e42ee865117a641b400781f3108a1b8c88384fd131a12647f2441782d607341dc80f90bba19445e9906d0b1e209c7e184e303a2003c0f988af0932105a246c16b039a0ee407c85dd0982209c246898a89830734328906d061a213a0b5c0ff02d6073449a848d83e60be6328906d05f105ae0e683b9091a130407f84cd092604640b587811e5913362c780fd1079130607f848d0b1e2f4c07e8870891b123407f8bd3155a0ac421d8c651b7e20d2246c0ff039a2f4c83682b1091a138c08c84178e263f920e6c4c101fe073420b84c120da2d020e6c417099a19445e9906d0b1e137c58b8fc30932073226fc0ff0981105e26080f907721774328906d104e22441dc85dd01f241b43718827098213342fa8bd3082e2254265c5990e22413a260c4cd077203e42fa85dd0ca22f4c8368a31146a166426086e312f6413a260c4c1099513368368a370ec20ee407c906d146e177441380ff163d132e3288bd320da219c51b8a310b1e28d42cc8958898341b40e0449fa0fe053a23bc00120410c86190831d12ad11d60ea8a0c88cf164c151445f8966127c4ff420d954a083410982111db5115e2188532827b3d54706813d1d9910ae68e88d5100104be7878e15025e3b4a20bc3271119105624a89c487d70ac424c850b0e42400456b87c3148d0f5e24c8cd0876731bc6364037871e193c45d804f006e0f5a1d8c2fd01bd0eae196863480bb017407e80ff107900f602881a9020e00f414743a98976133c2f186e316964104243439189a6204a0b0c5d502c10b9607e82e4870f3214580438389ae0e4205fc5db017d099e077826686cf060456f436194420d6a1afc4af06cd05862f18c4481eb058407a40bf8ba602fa1a9c05312d5051e215894902f212a40a384ca8197134c2f984b510ea34342c781a10ff20c04243860d0db638e42a080ca86730edc7ef43378002420a19ac2b105df0c4403742d58c6e383c719813b026a37948ea8dfa85632b140a78ac90b260b54560851d05de0ac454142ef80aa2b2416a82ef15810b5616a805486530c3c0374327862a01ba16ac06f104a0b0e19f841e856343ac537422383b214dc64982c480df0ac47e182d516a601bc5cf8b710c3e1da43828a43063e228c02a833f16ce0de41ea406f85aa15bc8088b3d14862e645ce895105aa01bc17e8ba104460a1c1ad422396a601c411182190c721d742d1422394860cd40e982d5173a088c5cc895103aa27ac2b7833f0026))))) (q (q (q (ReplayFast.packedGroup 6 0x41b405380e5044a074421c8217a1460d620e8cae90b0505ae00b816b039b06a4818416b811e183483682250bde03ce2ae9030816302dc058812281cb115c085409196aa14ec1cd408f93fe023c00b906d00e2024407281f301f241b40798207005a0436093887281e738cc09d8e0e81cb28a407d8888812327fc038808f002e029c836809101ca06a403580c9040e03cc0f981d1145103ce064810b13fe17bc1108e33052e188c69184af007a387415888bb131d039603885ef1be208942578623164607cc6f2910510e5024604780a720da024451481f313fe01c416a80e51bd628fc55840e5814e27fc038906d011e28a40f982d5002e03944e08aad0522085c34e84f71c9e053a072c10b099e41b42b98813006e0cda048c9ff00e2023c00b906d063e22240f982b51a6a07640ea88db10ba1624048810b07521c7a048cdf1044a12a438f88c6811f2aa400b8416808707641c082c50d7a1afc2a4829c802f0244053906d01ca005c0b58043011e0d44079876d0c9503ce2f780a70c1a15bc26c83510cc203cc83681e7130a1b6c167810d0b061d1c240410d814e15bc26c83510cc2079c2b3890681e7136421c8c9101e633b40d789850ac5023e306856f008607340f3906d0f1628f426c85ef06b2476c11b8123204208ec00e82a307e2043404783cf0efe1a6c13842a38c1a28f42b7839d086231cc15982a2859f13647238c61081a0fc2151c58304e20dd43658d1d01f2088c4f642718b5221ca11dd1db0bde136411b83831ff508de016801b005e10e407990211426226c2b1817701c234ba021c23704762e54017802d014e18342f78ced0ab240b42b78c9106a240ec35a80e9008508ee2b78b4f083e134c378814d1c8d08de05385ef046e09c411d835884e31984851862b037908ee0538351172908de83685ef0bce17842f48a13008508be4c9813b041906f60778cde8363076465f416b81ca055c20f906d014e15cc0ab85ef09a61bc40d88423059e28b406c83590a86198448341578ae605ac2f180a2802f41b400b8a730ae601c45948a9909520b240518a8706f20f243748705236a2ada00bc56f002e0f74566807102ae2d3c1cb8a9d082212a47344157959a0f7483685ef02ae12a425782371539055e1648e2103ce08bc71440178ade005c4698071037a055c83684a9095e2a5c11bc2b1019634720abc4d911a601c42f782c91c421b6c0f389c7081238a41488dd91c9a08ec0ab82711c7d06f62b788d3169e2a141cb8a9709520de47344017802e107c26986f109f6108c06b9058802f41b426c80170de204fc27d81a10f3a121c20486da802f053c2b785ef0562005c0b182c91c42079c0de80711c521cd448941bd94f608dc4de4017829e1474836878b0c1a0fc42188d1d0d0a0dd429985310abe1cac8008017095e289453d8a3b0b260eaa00bc2f70bde1e2c1c184d90592388436d8017174a0ff473388d900e2240a0cdc31116fd03964ff819b037a0a8c2c5858703ce01c402a84af1c520bb40728aa685db076423a42a389b21b6c16484fd059a25ec25782ee837b029c0cd906d037a3494000836106a240820dec19b09b21bc40bc81990a09066e836841f0de204d6369842306b202e485a40918a9615cc09a80910bde0cfc2c481bd1cf2107a09ac0910a9641b409a85e31c5615cc051819b09a61b6c36981b10a86241a0cdc1350bc6152c0cd8572826b024483680a7026a0a8c18e882713fe152c2f789d7141207cc25480ff05923bb431190e0854702444ff906d014e04d4038854b01f20c744eb82b503e60b5469a81d9141a2e54051912d059212a450440918a9641b43068573165202440b582a31a4e29aa0b5c0a309b205aa151c54b059e010a048c2a30a9610dc176860d0ae6178c05184390bd6179c8368b290bde0244505844d1c820f8c8028c608123152c2b985e30146010e20f84d30db61d2c211809100850bb68ed90311ac90a8e2a58573067e0a8c20f42cf8bc618ac0b542a3a0da31fc3788a7509f62fbc1b0421184b20fec12841cda0da17bc7109019143e00d20ded06d0c560b244b7850882d7029c83680010bb2287c01a8661207104d609a816a8337028c20f4135826a053a09fd06d09a605dc0708872826b152c0de80a720da16bc0e6813f064a0d440cd8135042228d209ac1f3114e3d6c39e8135059d08468368a370bfe0a8c15884af1449066e7da8fc9042239f209fc1cd0a9616bc0de906d06b20a1c09f8fb5033607cc51b85ff05460bb41588751200231d42708a2a827f0d6414381cd0a9616bc0de906d05f21bc426d813f033607cc51b85ff103504fe7ad813f1c6d0be60e682b1095e129453d83dd0a3e16ec3aa87510cee40043cd855318ea0e8c7018a26839b152c2c887ea837b41b40d8c637119105ae8368a2903e62ab45588a3f0379036e17c8948814f036c0538bd320da05ac5148a37144a06c44e6814e8363036c5e9906d036105ae8368bd30ca205ac05380db039a0c9c17c8ab1124a28fc55542f982320be2193ca7b12922aac186c32d1475073606d80a70ca241b40e68a3485f30e9c24e83b71e7243e478240db81b6029c83683ff05f207cc57a41fd9922268a0e8c31f1111073618683fe81b707f43288bd3039a399406d80a720da074400781f3153e25220fec1cd17a6036c328836d014e) (ReplayFast.packedGroup 6 0x39e2080c359011e1b4a058c87301ca3424047871d1a4e0e7c05840e580060464836908f1231032e3528ea281630d8c79a40918592028a018c0a30bc644b2001c003002e00ae49283111299005e00180170956005c001802b006202c407f906d012217bc17784d318fe1bc409f84fb0342121c73c80cb047216345f7835922920842065c5ef090e39e437884db09a604fc40985431292051c3698179095224240b983d8816341b40488fc3127a1bc41ff84db1316180c40d898881232d3c2b78b28806300ac00b800320da00c40488d1d01960c4409540919f861bc418e84fb0d0e2412018c03107fe136483685ef087603fc17786f1027e09b426d84fb1292068434384a9090e207473c81db0416051c301881b11ee316a015c02b00062524257808f859217bc179402b8a0e107a00bc0030056107c00b906d0bde134c378813f09b613ec07c80cb124e06844918487028e39e2015c003002e41b448c814f07fe00ac49a860308cd00c62b78156805717bc00b82b1129212bc16482f2802f183483685ef1292005c0d4810b01ca07342b7868d011e0ac425782c9107634b420f4017802e064c02e4017802e1c8c4a4883d0c1a41b401580310122248c2548ba2812310c42c1816b090900ae1ba8949074640742b7892b0056064c491402b8952186437483c2802f252483685ef1002248c02e84a9044a37c4781837f06f20ef449589211e0a15bc2c3824708fa02c44394003802e000c080802b0c1615bc83681650122323c3d1807102c6217c0c7811d0bce15642ab8583029e27f42c981f91cf904760b28091191e029c83687a30bde21cc09e811d037a048c8518ce8827b04f416441638f4601c40b28091191e37c409ec4a91041047683685ef037a048c05b847c81230594836856f012232440b7409182ca41b4305813d0bce17a42ac855b0b0602440b1811c827b0ac40b2906d0c1617bc09e81c110da29ec0d385ef10e60a7c0de86f31a2e29a41728a6c838312bc164825502df1abc138413d8562159c09e8165056221b40d3816f02c6079476b416f9a3a107a0b2d06d0c1628f42b785ef0216115c3468567011e1e8c158813d895e04764738992811f156408587790e4a04ea015c1010006005c047860b0ade41b451e85ef0056206408e8431090a120c439868d0276014439285cf083d04ee064810701d2410c0508a0f2041047608e856f11a6042c0388df10952232a015c11d0ade234c83685ef01c204ec0858225027a05942688bab03ce1464379801b037a00ac2ad816f00e20b446f14165a0da047409d856f0bde042c11281c102ca1bcc64881bd0ab6239c10641659a3e10e40b241c18ab206f40b2c6af024504f620f82250c1628f42b785ef027a089423d86f304aa3244211855b01b2083209ec5ef2226048c21c80ef206a346209dc11d0c1615bc469906d014e28f486a84cf027647541ac8287063e1c2c47888ef10fa238209dd0d5099e1354218906d01c220041cd842b0dba3c1c02686f3133e05bc0b288f111d21384470411d8c1615bc83685ef01f2331468e8801122e10c436e8f070c56160c15f8562811f41b4001860b020215bc00b85ef023a04f404781e502760dfc07d8311113904ee00b80030202023c305856f20da28f42f7811d027a07046c58e69027638520e0c1d91c52076409d8e0c811f005c0018101023a029c2f7906d0c1615bc09e810b03b207dc34f808f10e504f60ec819301f2115c34681f70ace1564142869f1c3a03a410c8107027a1c9420f41939a3a057e647841e827b10c468e84d508ae1a345a5855911ca448a08ec00503b241b43058a3d0ade17bc038815f023a10c468e880108563c1c1ba8583206a0acc1118139027904760ec906d03ca221408e415f83b228f407c810b08ae10c481a82b3023b0b1435e85490e920992080c0170f8103ce09380290036437a047cde3043232441438216806303840af84808007005c83685ef011e183408e80f9000600c408088010696079404d81f3052e03cc11041018a8a15ca04dc1c1110e03fc4334031800603e483680310136064c14380d5054a09140e4834b031e42342d8859110be2bdc2ff85bb0eaa1d4433b90011c9e20bc18381008393245c205880082d703bc048409b8062000c0b5906d01aa026c00d81c923b6048a0e4c0f910e500c642881930ae6162484f80a7054e0d442f78031204211f20c9c00302d703e40b54091887200bc00d8091100105ae11781fa800703e4053906d061607241038c850412326400e802d006202e4061816b02460e1c3c8800310b5047600b906d023a0c2c1038c850412326400e80b902d60e1c428416b8136064c04e411d811e183400b906d0bde05ac0728225046e047411d827b0b06121407781d084f744dc21c906d014e183407282250db6085c2038480823b08dc836860d01ca083408e85830bce21cc106822520da048c06180d50ae60ab4409858908160f8a08ec0d500fe183400d8ced013604745f742378ae641b430680e5044a08dc2f7827b054e11f213dd06d0c1a039411282370bde476c138843904aa11fc29c862f0a261402138c12310e5095621c8bbe846f41b430680e5041a0954240847f0bd608da12ac60d047641b407282550eca09c212ad06d04aa0d6413d90b484e31bcc439423b8a8615ca11bc5ef0c1a)) (q (ReplayFast.packedGroup 6 0x2fda028c5f30bca113c02684b708a605f415d80510c5e0aec5fa405197ee162c058404d857600fc0288053009a294c065862d096e05f4058403f8862162c04b803f009e2fda065c431169618b426b8a5310020f9c0f740b3857a0534402900481630e6444c409d88962a02048c999012210e408f82bd005e006c013802d0c2a33b414a8347227e02c4050809c816302441a386150036047c676913f016232443b285470e46432a058c439057a00bc30a9021013b086c88f4091823e00bc00d8027005a185404889871e0e0e946768295013a18a40509021205a40ec4e58288813b17cc08f861519da13540a48439057a158a048c5f10036047c0178027005a18544cc8ced052a216409d408b81661082039c0ff137d01067c08802807721944e7403180060c02014c1d921d9000e0018029083d000e01884cf0a32000c0149112800719bc0014031806241b43788029026900c6014800308c241b404e9113025100a6836800308c20104268808b006201cc014803b090e04dc4b389db19c629c44de4041800611848368041221221cc04884d909aa042a048c00300520ac424c80b1012200dc08540b180520ac4001846120da010488480310052000c83680b1137226dc3a189d0816300c40f38003005200ec836813713b6082c0eb81190d12291204ec10b10e50106018800300520ac424c80410122079c26c906d08c225bc01d813713b604644bd8f3e8083000c01482b1006200ec230906d008243e408580c90cfe22ec24c813705a2276c0d38a888083000c01482b1093200c401d846120da21cc0938129005a1d94061897b04062aca018c04109b2135408580310052000c230906d013a4424439409d800641b408582b1093211844bd8f09013602c41eb4041800600a401882b1093211845d5897b09fa3702018c58b0006118483684d11a4a022c018402980061184836802909a2022c0208bab006300c4000902e808341b400184610052134404580730082027401d4041a0da000c230802909a20104045d1090a310106014800308c215bc02040738006118483681e70eca15bc0938041876e259c018c2c9045a11941544029805201cc02080310076000c23086310116032c06880db1dc60d2c0f283a7076e3e3a06dc1d510b63bd41098df081a315bc4dd8ee31f06216c148818e81970104014800308c241b48ed812910e5022e473800308c241e40f3856f00d641b46428765024e00ec1a980ca805301040458073006241b4068856f0a8a3214473800308c200ec8368029076e032e31880cb0e8a37c40988e0481a30104045800308c241b4648810c819707944b88df08117162c03980410062000c23084fd00061184836808b0ade18c406581c71932094a065c03b0006118455981510d8e0e9c03883b71ce102c6230842f02da1d6a045c03b00061184836808b016207644ba86311e1102c60018ee3011f124c24c8fc281171184662809b211a076430482b50a3a321c18f872b0eb61162039c04111e600ec018808b20da000c02084d908c225bc03980ff1f86126467d407383ce118403986311dc50106018810b011617bc03284d90006118483690f9007618c41648bab011e0102045c00308c218c404840658216268c3b28065192100c6018808b019202c4219804f117502c6018808b0006118483690f909aa00ec34684871756027609b808f83aa276c671851a811713541f2800308c241b47158872806300c4413892908c6103480b403189aa41b4001846112de022c018849d023208b45d58c3c8063022c83684d5000611844b78031007602c467181e711a6240c020408b800641b404580b113a5022e24e8499161501ce0ec89ec8083000c230906d21f2207201dc003008201cc01d800308c241b4045808f013a43e40d480b107c20c7c48c849f1b7102c61648d2c813b022c039803b0006118483688731c561b7c04e408f807620ea045c03b12da20f2039c03b000641b4039808b107e20f442488451336213a045c0730006260c01d805d02160c7c15881a71dad01ce01d805d0216000c230906d011601cc0588919107a04643488ec109b6049c0478128816300ec25540a7863e210204ec00308c241b409380f315cd023e5738519003602dc268809c811700ec001849300e71234422403b800600ec020c49d129100ee001846120da01042b7803b09ae25bc4a482c90e3a0ffc0398119128215444a140739c0a0edc79c83bd0a823cd201dc0410ade023c001906d014e00ec48c892d12460464230894906f20edc1d38feb1e72411c093403b99d6000c053906d008215bc03982b7007501ce3028609128100ee07f876b0e1a18f416285b7062210a4296816708b606dc01d8119126d00ee18e80ff0ed61c3431e82c50c4e1c242cd81410286033c01d81df0c8a117432f86570116407c03940a7808215bc047800308c241b4490893b12fa25dc07f80da8083023c001846120da01044b7802909a62c9a020c0e502ce029c83683491e2604041a88f2501a601040658f1b023a3814058824901a23c8a065c34920da029c07283511e4a08cc0b390851e3e3814058825f049e032a08ecea31e4a074c3608aeb04a1010607280a702020d44792816720da0d240f38f1b023a035c75180410d82097478f81c71e450476047842501ca342404785ef0b1a) (ReplayFast.packedGroup 6 0x1c03b83110ece400418e808313ce27c44f98283112503462f582b30f5e0f32003c181000e03445588a7b14ca24d424d869481a3053c0c089b300ed02d66e489d0800f060429080070596074c03b876f0c9a1a843b487150ece02d426780db102609840a7800506862ac43f0893514f602045278a8f0bf6085410c8595085e0f4c804825f03760a6c0a987150cce3fdc1f6818d06ee0df406840db88be03940bf814e816b0ac46de80770ee217444bd850a800f001c30b80b501b612f429086131b2a17c407980ac81b7001c30b84bd016a0b2429080e10b0e001c30b84bd0c2603d443980a301b503d629085f10c260b8c1338ac312aa1a5c0b040f38d5e2b0a070c0770ed21c1407981810ede19341aa400780ee1da438280e1064a2ccc00380f50301001e0708b33064a17c426885870c5e0604003814f0ca6039207ac14f0ca603ca070c0e1030201dc3b390010ed21c1407980f714fe03d454040f780ee1da438280e101e606043b3900101ee2a445518b330d6227fa07bc0f51526374c53640f58506053a079cab115422a3c6e98a7a81c30604070800b01ca03cc27589c3124e0c4c5638b8e81e7060449289c106262b1c5c040e584fe2742070cb33030217c403b87690e2a0384558893501023fdc1e58e01006a40344e840e1830201dc3b390011a1e053a03bc07701c200748cc889281c3466457d861e80b739e40bb903700b5036e2f8810e81b30c3453d403980720d92006c0390019034601c8642802b00e400a40cb80721902059c039054102c601c909880870e040ec80430b92172c29a8d15088502be2c4800716d102861c2837b1155025e25d800281271894001409181062d22045cabb01130c445c840879a8234ea042c0ff0c39020e18e89e8810334f455f407d8666393203dc51f0b2215f203cd1130f3901a604c874a80bf426c8e482310bae00b485b82fa807300e4034919900bd01de22f861e80d301a44068311030200e2034c76900d242943ba807880eb042c2f9912280d301a403a814e80d31da403483110c8e1e8403d87ad03aa01da03dc3110cce01ec18f878880f70cfc3bd87ee80eb01d402f407780ee01ec1204075807201f403d8581233100e601c807480f32b64404407587de1efc18787b880d31ffc18887ce80bf020440a403980f201a4042807d00f6020c02f803900ea35741a6408580d2000c2458085010e1e1407e87e70f99021e001848b01fe1f9c18f8792810b01e4034800309761e3c3e3408387423baa03cc33500d2020c03c808507420c7c1888003010e1fd425b87f2810f000c03e846105ba12fc3f2878907621c72042c003091601f43e384b71b561f2a03cc07900fa01ec3b987190b4a02140a787750fc61f3c2c2856f0f29021603e80790ee61c5c3838cae81071f3418887fa81030c443f140698fbe0c444084067867622a2029c06900ce2522028c4d700a601440bd809902bd014e26b805100a617cc75e847c80ff180c331405380a2135c00e843100a612d422985d91d7a01fc51980350c96319a03fd043193e1082029cc830bb214cc50f8035211247141a08483045a02bc050821d1806062410f91450b1d014626b805302e601fc1f88d4d00a101fe029817302060414040801d086217cc03f80830c2211ac06f8783057e070c5d2864904ae162433280848107020c042c87500a6040c35790048107014c0b9801d01c217cc2298d4d0106407424088e701b2045c811408380a6114c0b9801d01c202042b88859226207845f6407f803a0c02029c15f09ae245c19f857880a334b44098308809b2fbc1ad40459ada07aa00ec033003a15e201fc58b083d00ce01f80450b121684019811f010e0132019c033007e1b5c42c8051089e204a028c0450b12013600e8d28808b00cc01f86d70a7e21d4291843104362a540228d11009a022c0f1404d8c2a03d407b4045806600fc36b86fd10b21144409403f81be00fc0268035008a087c0129077228901360038c66807f00fc25a8007003a00cc230854b18ce037c163803500ea0b8416f83b5045a0a5c10f825f009a459c8b88525015e40ec27981b90071013606f803505be0a5c03a83b5043e097c170822d00fa0b1c11280dd004a2f2c87e84130f320b3201fc62b0bc2001c2c48033086217cc62b83d11b3e00d406f8b3905c20b7c8ae80a11806067c04190cd04fa2f6c5f6822903c236d200ec033086217cc25b803f003a0e3c1c6804d0bc210b42b78d9f20622ce2026c01d0b1200fc25b803308621b5c10d853f0b42022200ec01d122e12dc2188b4b007e0134028842d00a602646a640538c2a07d2028c01d122e00fc25b8431169600cc02680030c2a17cc1b5911f017a2f945d28adb051d01360488106803b00fc25b80330c2a10c42f9862d0c56135426b84550dae0dac00e852914a60e6a00ec52b0e52007444b403f896e00cc2188da707e2173c400862d0c561b5c06481c503dd00ce026803310ea107a019c04d057a0aec02884d50b16021401f82d70066041c1b78c9e80a3013415e82bb086200fc16b81070166192a026c04d05760af4028807f0066014c1c4841e80a7013415d82bd00a201fc01983890bca021c21884b5099e1be4049842280a3013415e843100a212d443d8c8f0f3a041a028c05105760af420f843109aa162c0e78ec5187e))) (q (q (ReplayFast.packedGroup 6 0x38650a910481b3285471040b5942a1bd2057ca1501d1028e50a8e78813b28543984095942a212a048ca1502a9021e50a9032810b28542f64081905a227407f886880732abc07d88de80172b2c09284350799002630b80810052002400580390602037c66d80710a86021a005c4b30051002601484b3010200e40e98cdb0c2e00a404a8091001202144df4009867e002c180810b00ba0022042c0850bee17f4397409187fe074c30f87690d76024404e85f7010a25da04ecb151a72304a048c1d30c3e1da435d83110ede193438286670122251469c898a812317dc6e485a312960de436c8dd301220f7c6724095828a185c1b3861f0ece40041808919126a17f40a790bb1bd902461bc83ec811703fc0f4861c810f285472d87310989020604088510c2e022c0438cda8117020401c8cdb0c2e1354327803701920f9c22483010cfe037c00584c3043615da044cdb1081d020e50a862e8103020466d86170106021e06c841e810700a468d8083029e12cc30f876f0c9a02d40bf8e011269020e68d89d30bfa0c4430d831d0ede19344498dc913e1020650a8cdb0b0e185c01480811a8a39e2040c33f1126015425680808073336c009808300720b2c76289b48073336c0098083067e185c0148087064612cc30f8769137e1dc42e8876f0c9a15ac382843d0b86224c02a8d1b0d92128c2dc85bf078617e4273859d01a600e2043ca150026161c73c85e30bb217842f287f904ed020e66d8013010606ac5f3408399b6004c0148083094e185c2c38d2906ea187c3b48705236a0002041c0290966185c0418cef06cd020e66d80290c2e004c2c38d2906ea020c0bf8ce11541020e0a787b11b3a186c3b4870507a901a650a84d30b1601a471080990c96310481b81eb17ed0206387800080871ef433c4001810e010c00083e9083d010e07b80af09a6020c00184b912de12ec0148081163226040218c1a81030204188894f000200a41bc808101ee03fc001848b1a0a1c341888627010601c40a1808902322bb2044c0f7000612e45bd408181ee02bc2698083000612e44b780291456249c551804380e204643128dfe800303dc001848b0106010c25c84bb00022c4c5408c0f182a03fc08c90f30cf604040a1400181ee02bc041808100021b0c04580888003000c25d84d31756162c04c80e1000236ca045ca1509a60d441ed8361123d022650a84d306b2476c3ce8477012a0304317408181460cfc1b086c306a211da021c0f7000602bc040809d0112010c051408981e603dc001848b0052022449387371525022607b80290006122c5b781b101e9020604080f7015e135c001809100862eaa040c0f7000612dc0418b1316ca305c60a87430101020e040808701ee0bf41ab83250116020c38d8088811703dc043808305fa2aec04088550e35020e04580f7010615bc55b83111719020e04180f2820325e40144083942a02bc07b8087010604041d882fd119a0d6c2d5841e82030bf446686868107020447b808321da053a07ec4af005103de07e80f7078d03f61878317148103de04580fd062203da07ecabd0516020207bcabd0102022c1a18b8e81eb0c444a740f397160c4455a40b181a602c2072c37f005103662c48d450e3d02be05783111a4102be450831f148100fe5da8bb10b262eb2014c03f14f60394057802913fe12e400187a8805300a451280d914760ae42e28a6c805302bc072802905a6294451d8add07623baa072d1bb01e600fe01f88d306222d64072894881e72bf401f88d314760f7420f831510da018c0a7403f807e2e4c2b780ae814b000c021c62501bd00fe6b3854b15fa16bc36680af0052029477582c30ae500a66b080af000600a407985890b16053c5eb88d3129200fc25d804317c100fe01f80f3805203cc503404381fe010a079c31d16b628ea014c3dd01e6252407a8313062229ec4de858b005103d6079862d0c52234c4098b5a81e70f745af8a3b01e6234c314862d10262eda079c94901e6164c2c5892f190e1cb43a98e2513c503ce4a48029805203cc28e85930af903ce6988a6681cb0f7451d802916bd02be5dd8a7907ba1d3c8dd404b80160e441ac804b015d03864fe8397166e2302068cd3f1ce5029e05d8502804b12fc001401983362aa2003c007003209e40038311000e029c012801900ee1da4382877109b20cfc2c385f10c2e0c7461e89bf13ce3d04824889301f20dd43d3830300b601ba012c019000e01dc3b48705062203445b0802516c5034600380770ed21aec00981d30622006438280e1058a034418880ff00ee1dbc32680da81c3001c03b8769062200643b7864d0e0a172c06882c1087e036e5bc8dc916e503465ba81951705029e00c800700ee1da438283110922208c3e080258852363200cc01910a2001c1888019014e0094267806f063e1f0424b88a0814f01dc3b487151d8a1fdc40587fd0fe21f242758816804b148416581e10032074c003861300ee1da435d8a7d01a2179400280770622117c3b786a1014e08540f8807706221d9c18f889f1142044c456401989ae185c06d85210596078400380770ed21aec0e983110ede1934350801914fa03440028025050e038410c83fe804b087c06f830506b20094873914481a314842f88613169a03442f640e180ee1dbc32690f080330064878880e81b7) (ReplayFast.packedGroup 6 0x1c0498067000612fc2688031012e00a4072809a8063001c033810b00622eaa04dc06710dd00a6003809300ce000c25f80230916053c65c872b0e66400433e85a70b6e11144918a91154201c43008593028600a42348632812f001c0498067000612fc0118aad153a10a40728e4b029d02562c8814e8127001c00184b918b1022e473835a81133184204841e810b024c003403180ce00c4112406780ce001a01fc03f022d01fe2b7800680ef2c2414c8b3080270a44009406996d6027202dce531f9e05bc0b68fcd1cca3f2a028ce531f0a084c7dd403f93f205cc02d403b800e135c0894037800e133c25d80371062403c00f4037800e12ec267803b006e007a01dc0070976133c01d85e30dc61be406484050ebe333201dc007099e12ec696801fa2260152003c149028e00ec02880070b12051a003c14d003e054c0348157000e005c18880bd02aa00fc0ad405180a2107a034c0db028d0146003801709aa15e4028806880df396c7eb81731fbd01a6003838f002e130c3c680010d5e140c05480691fe605cc73d404b8186140a003c14701b60514003831101fe022a003c147062202f40038149009601bc0808a59000101a605484fd1fe9019e635800280b73f847a684c71fb90146044841e803b00d477b4017802e051400b8051028d005e25b8017003a0bfc216401d803a016c25b8017063101861c48bdd012a2614893405b803a051a02ac5050a3100ee02581448073397c7ed81731fc500d66f481731df1008e0118039031e217c01a809b01020cb403f908c806b00e4011814105fa0d5c01c8023006a1e1c19e8bef0046214201ac35b004600e40498140806302940a0402381f2134c3a58c7f009605dc06b815f004618a48b790ab200a00d400d809f083a09d402d86b4804703e401184d30e961bc40558625004603e401880390ad100c602584d302ee057c3a586cf01ae1bc425c80310146102401d809e8063012c269862900b634a2011c0f90a2a00c41ac874b09a605dc0cc80230146030401dc01b200900c63a580d718fe019c018858e807300e404b80f900ee021403080df026200ea01cc0f900ee021404b8c8f007204fc05b805500d102de09d80fb026d02ae1ad808301aa09340554085991e133c0bb905719ad01de0bc80f9012e01dc6478301010a02dc22387630af215dc09e8545100e15043098f3d121616cc2b682df05b600d44aa40b7899e025c07c8c8f1d7217742f185eb0002043405b80d10e961c7420481772226422a068c03909d601a205bc0d1016e381c0968e1a816f03e40b98139025d0216267817901f2025c1808c8f04ce415c1738001010a178c05883cc810b03e464784cf012e01dc042800b016e03cc0a34085888e04f4042417981f2145403b413d8a7615e203bc4cf0a32446c439403b863a00ea02ac09700aa1324000406980ee03ec03440b1a0361a0200fc15703b2036c00f40a9827a02a426e80b080530f140144173877a00a20b7c3bf005105b61e0802882d712a40144165877600a20b1c3a7005104062508028802f118400b40c5818a04020b0c43104d5057e0cb8ce8820b0af408240db86ce01dc00081450292012c06d415b8b72413c2e0875281b70ac402a87390276036c19f806182b6018206dc1570e7204ec06d831500c60182043cf630c4a3dca022c0870089056e18a80da800f001c6a74157800e1b9a01fc007007d00e6003803882ab001c5c2403b800e00ea0a9c00707f105360038932803f001c00f4149800e298a0a3c00709d1051600388988283001c415413f800e056a09ec0071af904ee0038a8c826f001c46240db800e293205ec007176902c60038c548153001c63c408b800e2dda03bc00715c501a600388f880c3001c43f4055800e09ba019c033143a0a645004033851a0a445e64013851a2c1a004c9dd05322752003c0690026336c5f38009000e00cc19a8001112600a4256870e8027002400983f3002601dc3b7864d0fa637243da401399b6018403480a9002601dc44987710ba2015483d80008027185c03b876f0c9a1da419f801303a60cd40458367029e02c45d4856b06be00a2058cdc91e01022e188808b01b62792054c069147101e6016801b005e20e2034c07900d20fcc034804b181101e6449806980d202a403c87b481531f440c0407986861ddc034c06900962d14025874f0d1501a603491990ede193403080791b9202a203ccac7034501a6678818080c300a425983ff00c201a430f876f0ee219342e883110f3e256c18e85b90b7e144428584e509ce167418b80b080d30ffc49a91990ede19346e4919280c32d7403082b111fe246c02584b080c32d7418888ff0956012c037405f987e02f2026cc7f06ae0d6c5f982750839012e269804d10260cfc03c804b053e060c02f824b06b6087c1b09145067616ca02fc4d3009a204c2f0858907c60cfc03c804b00c2037c1a8866106c2094c243833b00be143c0bb404d80d231fc889804d012615e209ac48f005104c62c584d1010504ae2018082823b156c2b2808480e301c401441179fb23f542638f4a8227000c3bb405b942a016a032ca1500c9010650a8040821f28542ae403d942a00f2062ca150189043650a9176820f28541fb4105942a277a080ca15039503de50a8f8081eb285456140f3942a11f2074ca15223d)) (q (ReplayFast.packedGroup 6 0x6402284e3076e1bac7f040458b5e016c19480d100e2397a00cc06d026e3dc400c8137035a331c2cc86a90b6a3daa003c08b00060114003813b026e04bc038816309c639742e68e56800f13f4001848b009e01944c88c4300e206b4003406580ee0002027cf69035a26740388e5c808b31a407681ad134200fe0388e128013000c01f80df008a00242368473028e050400b86af0d52107c4738123012227f4648804319aa00940be86870389011601f80090006051c357812301de037c07b846d0436239c354802d0406107c00b853d19aa0274343809b0ae61d94022403f8012049c01790f50252408400183af11ea40bc3579113020e02ac000896713fa00fa022c07f000600242d7814501c233540804043810e000a009c893067e0fca004c0430012004c09f804f083e239c35780df09b201fc032858b013206bc32586a321160112032c1e702e20332004c013009e010c004809f00ea005c032841f09b2239c03f8331015901d6021841f0006010c0098009013e12fc03f8075015a162c06f8726815b079c33581ad1ea501d60218009013e019614c88e700e23912004c04f0086019409e80d711ce107c03880df1c8a0364148800880cb01940118017026e01d408c80711bfd01d6001804f09ae005c009813f0086107c0d3807f19fa335c224804501b201d2032c43b0026013c02180df083e335c03f80d900ca01d60bd80cc8027010c20f8043009e037c00988e70dde01d435482090b6a003c06c81ab0fda030c7dd4075a0620edc1b991530325004e027804300261aa4104401381be0364007809b0006122c06a824319aa06040bf857320f215140f99031002601f47df81731f79013e05680030aaa010c00b819b019202e410483b719ae114c05e808711ce05f466a804f0a7a051403a40c98086109a056c555008602b403f8cd7017b000c00b81a908a61a34817808711ce33540be40ad8086335c06486a90405016e02d8f46813b042c02e817d1da1023e3d5809d205e0072037c14d0006021c0388dff1cba391472b834f08d204da021c043000602ac0a6851500de023c0ca807119ae30b46ff8d2708d240bc72b408f8136037c0a680031ca63f2c0b98fcd205e0514087406f81be012e66b80930005010e04d80428007000c0cc8149221202b2001c00301aa012c037808f017a058c061c033121e030c14983fe817b000c0a481c0811f023c7e0406f800603540258149076e01bc0e08fbe80df012c0a483b71fc2072c04540038332000a02dc3b30b32265a001c04b02920edc0378111011615cc2a280bd0b5e177400181a30da622d4896805b020205540ca81351849000e0258149076e01bc00180df0ae60e44391854506da0962088c04b025a06640a881490c6e32141db90f7022204047df8f890426395a088c1010292070c028410181160444080415184e606da096c19900960e1a080c1ab1fa101be0b2806e814f456409d408f82de3912001c003076e107c080808f014e00642d788430b223f8c0b78e5e820305941c78572814f023c61181011891000e001804b827e02f2001c0031fca05b46ca8fe70e06012c09680a70a062c3c0ce8f33032e082452f815302b1000e0a881cd039e003c8128fc1017a050c0e8808503e6000a0e8c0bd0286072c04d81951f9d073e0cc8370839b136c1db8ab901163fc40cc8636839713ac000416d809616d20b2c1651cae05b47e9416582ca05bc72a41c9803e107a03bc4dd09d63d1a001c00300ed004e001801280d3000c03441c780060ba2004c0030011017e001805e8067000c01940438006010a0e2c0031171070e0018b3a834b000c0d240078d26001a03ec07d000d0706001832e837b000c6ab41bb8006207a0dcc003121906de0018bfe8363000c4ca41ab80061ef20d3c00315a9068e00191f2834318ec003419b80062c0a0cccad3000d065e11f8006832b000c11341938ce2001a0c6c003179d06260018b448307000c18c4181800628120bfc00313c105f60018fc682f7000c42b4179800622f20afc0030e01056e0018d5482af3b64003415580060caa0a9c0031609053664e800682932f4c00341478972001a0a2c621000d050e307800682831834003413f8c16001a09ec003127104ee0018962826f000c658413180060d12097c003178104b600182ae822f000c52e411380062982086c003123903ee0018a5a81e7000c53240ed80062f1a06dc0031799035e0018b0681ab000c15540d180062582061c00312c903063128006817b0ee400340b780062802057c00317a902ae25d80068153000c4a340a580062cfa051c0030622247204fc00316b902762a2914c8137000c1a04097876e40c400b8d26812729241d680070c4214ec0574087800e122c31280870d2605cc7b0408b80063022042c003168d0206001877680cf000c17f40239956000e00380030c4a008a026c589013900967c48f8702e6388a011c023063e019c012810b010a02040268840810b0c440114029a00a10e40768488804b00a4012808a809b01c46f4403182c63be2011c023010a00a6369835a8047001c04980670006008c25f8625004b001c06f804d1a49008e011802900fe1eda011c023004a13440184025800e024c0338024804720ec049832100e22724003809300ce000c25f80230216058c1db8dee8053) (q (ReplayFast.packedGroup 6 0x242b980110b5e3f22008c0950006006414c80110562152c00480d5204a370c1c885bb0ea20c6c8008881119e21a2008c011012a0052008c01b001200640088ae08037002400c8013061e292c008c2990b7a1eca007c00f19960062004c0010011003e0c18189001e053c00880630101004600080a1001e00640a7859319721eec11e400f8002003c0008aa1000614b4038816b07e60b240088e68803300640798113029e000401180fb01ca19a200cc10d00fe045c00080030a96008c07980130b5e01c40b58e7c8017152c005401795c20a64079400795c2062c089400580e600060008007002e000c01d801d00360f440028019006e0cd200cc03b002e192c889805509fe02c400c4005800600ec00d83d107ca406c00280d50da20a2400f810301aa000c01d80170392000c01d83d10da22d2c0a18017225a15cc03080bb00aa045200fc143025600f200dc081000a000c01d801b086a00ec00b84fd0a0a067c8b4801f017632041c181ff037e22ec2b9401d800600ec00e87470037146400d401d800600ec1e883e5169644440738d631a9a401404184032225006e00383348033022404140078006005c07e80010a0e13f4003808500e2386473d81ad00ee04da003c4e11cf63ddc03881ad000d0056525830f0225004e2cc859f235d003e0728022801b01c46f88de702d606c2004c16b0045000e0608002800f028c054400580ce000e001800d000e0014007814d20ae04940d180f9001206844fa818f00e239147098e0b053205a40e3400f801a03e466b4003801a03e40038009000a06840a6800301be003c03f8015017e004c82b89a50a2e05da00ac02d0012050c05a90130209004e0178005029a001c006800f00fe01ac29d85af0071003e0048c91001e33540ab827502bd003e00485730036037c017802701f2050c100855b018a03c466b400d800e0024002814d001a004c2b9805f001e037c00a82bd01d6047443b40158006001400481a1000e004c006805f001e07f408584d301be020c69383ad029a390446b80150a2a01a4723806f04a206f40284015829a40ba007c009034205340478ee11bd2031c10781a30a9e003a009c00d000e002400281a1029a000c03f80df0722042c1db801d0a8a01a4063400d800e002400281a1029a000c06a8015001a01fc06f80130126377c27a867f07c633542c3890b0409005606a852d03ce01c4711817b03b22404722401181b20e5a003c009000a0684003857301be004402e839111f603fc0714011801200140a68003010a0ffc00380df0ae6068400880130126349c03585af009200e2009c0d5029a3bcc1db80c300620702008c0df000a0134001400780fe001c053400d801206840a6800301aa06e46bf8ef30126349c7228fbd02e640bc7df40078012068401180070852003400180e50916325c0a7400d8006039424580ff08821c242a48cb92321001e0a6802a800b0204003800901be001465d800d0d5e0044175855b0012050c001804101e900460048143000600842b6847301e9003600380050012050c17a82bd02960bc40018cd71492002406f8143000601fc2b380e9010e009420f80d90389001e35486af026100160028007002e004c6f48015000a00240098de90006001c23082c7002211cc23784f91bfe397472c805901ba064408d841321fe239c35485b51c8a384c0068e5e802300140098de9000e107c70980111caa10140148cf6802300140038e130d52004c20f88f3197a391406985b51cbe098c72b8419003200442308b43001e04240ad86b70066394c0c286e48033004c6d881748027001c0048011002e01e44d14011800a388c0088e57142e037c0018007002e004c0858ddf0126010c20f86a90d5e03641158cbd0b6a04c471d8e451cbe394c3a681b5046a034c20c8185069e16b405980b70af601ea009c0130ae500564d287d71cbd004e0028de9000a001c00b80150026107a00ac5af1cbe20dc07f87d480230014003800308de11cc2308e23203a0024163809720620d7472a8dff1cba37a402380590322037408d8673002a06cc0da800f175e38ea002c071000a000c0039031002e349c2398cf2800b014c0038017001200640b98035026604e40028f29003a0484085841f0d0e060a002c0030012107c20283f5000a11c4090811f002200a40008efb1dfe05746544005800a012a014c0090286000c2388121002200a40ba4035800a000c0048143010e107c1fa80931eca335c23881211ed2000426380291e8900660038003003211c466c8f2a803300643eb8fe2803300d4003800919a63f840018017083600645248ef9134a425420f80090006292477c800507160e4c3cb80f711a1006600b8fd30086006420f4035800e00246698fe1002e1f5c7f1841b1ec600fc7e98363003300d400c8e410272007201ac187019e005c09c80350216377c0b3800500ae0fa406c808d0cb6032c12d826904563eda01fcf6300060eb409c8ef880333acc0b98eb4800f001c005c52d0ae5001e0018007003212fc01f80df076e107c35786a90b6a22cc26a800b0a060a04022804f02f216640d2404f9d8a00240a181dd1aa60cfc5a1907902c244cc3d28bdc808b3d8c7b484691e1900fe0228019007e02bc63e81ad02c60edc7b1403f808a0064027816301b606b401f83fe809f) (ReplayFast.packedGroup 3 0x60044000818d00460394003809f03b214dc39985b7000a35ac11140058002001c07f80228007001c005800d00060c44052400380060014040833f00120b241c8841e801b0c5c0034005800e0b6447f800f0026001c0028001000603542a5801503a605ac038800d1cfa264c6ef8f6c802b000400180d502d601c40068e291bbe1d9462f81ec801f00044df4007813e001c007801180fe06ea003c003002a001c0098016800f00442a5800900e239f483b80071cc10056008854b00122b84009807100fa409473e4011812a000c00c82990a96)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32869 : (runProg 6 (evenMask 217) (s32869,get4 s32869 0) p32869).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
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
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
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
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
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
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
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
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h30 h64 h68 h76 h80 h84 h90 h93 h100 h103 h104 h109 h116 h117 h120 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s32869 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4402 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z961,Z5242,Z961,Z961⟩,⟨(R u104 Z1961 104),(R (R Z5692 u100 100) u127 127),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z3030 57),(R Z6756 u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4951 u90 90) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5365 u90 90) u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2237,(R Z5958 u68 68),Z2237,Z2237⟩,⟨Z3443,Z6885,Z3443,Z3443⟩⟩,⟨⟨Z459,(R Z5060 u84 84),Z459,Z459⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5436,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),Z6202,(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3677,Z7145,Z3677,Z3677⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5149 u84 84) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R (R Z5555 u93 93) u117 117),Z1729,Z1729⟩,⟨(R (R Z2743 u54 54) u61 61),Z6500,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3884,(R Z7512 u28 28),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4531,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1044,(R (R Z5313 u90 90) u93 93),Z1044,Z1044⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),(R Z5757 u117 117),(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R u116 Z3105 116),(R Z6795 u68 68),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z297,(R (R Z4971 u93 93) u109 109),Z297,Z297⟩,⟨Z1206,(R (R Z5381 u90 90) u127 127),Z1206,Z1206⟩,⟨Z2253,(R Z6000 u68 68),Z2253,Z2253⟩,⟨Z3512,Z6906,Z3512,Z3512⟩⟩,⟨⟨Z538,(R (R Z5077 u84 84) u90 90),Z538,Z538⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5473 u109 109),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u121 Z2535 121),Z6272,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3758,Z7227,Z3758,Z3758⟩⟩,⟨⟨(R Z754 u80 80),(R Z5178 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1764 u100 100),(R (R Z5571 u93 93) u127 127),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2837,Z6588,Z2837,Z2837⟩,⟨(R (R Z4135 u84 84) u93 93),(R Z7589 u28 28),(R (R Z4135 u84 84) u93 93),(R (R Z4135 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4907 u84 84) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1099 u54 54),(R (R (R Z5332 u90 90) u93 93) u109 109),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R Z2160 u58 58),(R (R Z5795 u109 109) u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3322,(R Z6826 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4994 u100 100) u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u30 Z1294 30),(R Z5397 u90 90),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6056,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3570,Z7049,Z3570,Z3570⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5097 u84 84),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5516 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u116 Z2598 116),Z6352,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3803,(R Z7293 u80 80),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z843 65),(R Z5199 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1833,Z5632,Z1833,Z1833⟩,⟨(R u57 Z2939 57),Z6692,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4266 u90 90) u100 100),(R Z7693 u28 28),(R (R Z4266 u90 90) u100 100),(R (R Z4266 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4931,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5349 u90 90) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2189,(R (R Z5829 u109 109) u120 120),Z2189,Z2189⟩,⟨Z3376,(R Z6852 u68 68),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z398 1),(R Z5030 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1373,(R (R (R Z5416 u90 90) u120 120) u127 127),Z1373,Z1373⟩,⟨Z2404,Z6136,Z2404,Z2404⟩,⟨Z3644,(R Z7085 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z5120 u84 84),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u1 Z1666 1),(R Z5532 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2646 116),Z6422,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3835,(R (R Z7445 u28 28) u80 80),Z3835,Z3835⟩⟩,⟨⟨Z897,(R Z5222 u93 93),Z897,Z897⟩,⟨(R (R Z1919 u103 103) u109 109),(R (R Z5668 u100 100) u117 117),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u121 Z2958 121),(R (R Z6733 u68 68) u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4309 u90 90) u127 127),(R Z7751 u28 28),(R (R Z4309 u90 90) u127 127),(R (R Z4309 u90 90) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4407 u93 93) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z968 u84 84),Z5268,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 Z1966 104),(R (R (R Z5702 u100 100) u117 117) u120 120),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z3034 57),(R (R Z6764 u68 68) u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z267,Z4957,Z267,Z267⟩,⟨Z1187,(R (R Z5369 u90 90) u117 117),Z1187,Z1187⟩,⟨Z2241,(R Z5968 u68 68),Z2241,Z2241⟩,⟨Z3472,Z6889,Z3472,Z3472⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z5065 u84 84) u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u30 Z1450 30),(R Z5442 u127 127),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2461,Z6220,Z2461,Z2461⟩,⟨Z3712,Z7167,Z3712,Z3712⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5153 u84 84) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,(R (R Z5559 u93 93) u109 109),Z1743,Z1743⟩,⟨(R u126 Z2816 126),Z6520,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4067 u93 93),(R Z7524 u28 28),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4603,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1050,(R Z5318 u90 90),Z1050,Z1050⟩,⟨(R u57 Z2086 57),(R Z5770 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3197 126),(R Z6802 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4976 u93 93) u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1229 u84 84),(R Z5385 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u12 Z2257 12),(R Z6014 u68 68),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3521,Z6928,Z3521,Z3521⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z5081 u84 84) u90 90),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1557,(R (R Z5487 u109 109) u127 127),Z1557,Z1557⟩,⟨(R u121 Z2548 121),(R Z6296 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3763,(R Z7249 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z5182 u84 84) u127 127),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1787,(R (R Z5580 u93 93) u127 127),Z1787,Z1787⟩,⟨Z2848,Z6614,Z2848,Z2848⟩,⟨(R Z4191 u90 90),(R Z7594 u28 28),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4914 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1112,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1112,Z1112⟩,⟨Z2166,(R Z5799 u120 120),Z2166,Z2166⟩,⟨Z3328,(R Z6831 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z335 7),(R Z5013 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1352,(R (R Z5402 u90 90) u127 127),Z1352,Z1352⟩,⟨(R (R Z2316 u46 46) u61 61),Z6076,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3579,(R Z7058 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z603,(R (R (R Z5103 u84 84) u93 93) u100 100),Z603,Z603⟩,⟨Z1606,(R (R Z5520 u93 93) u127 127),Z1606,Z1606⟩,⟨Z2611,Z6368,Z2611,Z2611⟩,⟨Z3809,(R Z7322 u28 28),Z3809,Z3809⟩⟩,⟨⟨(R u65 Z851 65),(R Z5203 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5640 u120 120),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u57 Z2946 57),(R Z6715 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4276 u90 90),Z7729,(R Z4276 u90 90),(R Z4276 u90 90)⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4938 u90 90) u93 93),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u7 Z1145 7),(R (R Z5353 u90 90) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,Z5838,Z2207,Z2207⟩,⟨Z3384,(R Z6859 u68 68),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z421 65),Z5036,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1379,(R Z5421 u93 93),Z1379,Z1379⟩,⟨Z2412,Z6158,Z2412,Z2412⟩,⟨Z3653,(R Z7097 u28 28),Z3653,Z3653⟩⟩,⟨⟨Z653,(R (R Z5124 u84 84) u120 120),Z653,Z653⟩,⟨(R u65 Z1692 65),(R (R Z5538 u93 93) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2657,Z6440,Z2657,Z2657⟩,⟨Z3859,(R (R Z7450 u28 28) u80 80),Z3859,Z3859⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5227 u93 93) u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1924,(R (R Z5672 u100 100) u109 109),Z1924,Z1924⟩,⟨(R u121 Z2962 121),(R (R Z6738 u28 28) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4319,(R Z7767 u28 28),Z4319,Z4319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4415 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z976,(R Z5287 u109 109),Z976,Z976⟩,⟨(R u7 Z1990 7),(R Z5714 u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3058 121),(R (R Z6782 u68 68) u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z284,Z4961,Z284,Z284⟩,⟨Z1195,(R Z5373 u90 90),Z1195,Z1195⟩,⟨Z2245,(R Z5978 u68 68),Z2245,Z2245⟩,⟨Z3498,Z6893,Z3498,Z3498⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5069 u84 84) u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5455,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6240,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3719,(R Z7195 u80 80),Z3719,Z3719⟩⟩,⟨⟨(R u7 Z723 7),(R Z5159 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1756,(R (R (R Z5563 u93 93) u109 109) u120 120),Z1756,Z1756⟩,⟨Z2826,(R Z6544 u28 28),Z2826,Z2826⟩,⟨Z4084,Z7553,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4648 u109 109) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5322 u90 90),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2112 121),(R Z5780 u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3231,(R Z6811 u68 68),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z317 7),Z4981,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5389 u90 90) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u12 Z2261 12),(R Z6028 u68 68),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3534,(R Z6961 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u12 Z550 12),(R (R (R Z5085 u84 84) u90 90) u120 120),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1572,(R (R Z5507 u120 120) u127 127),Z1572,Z1572⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6312 u28 28) u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3780,(R Z7256 u28 28),Z3780,Z3780⟩⟩,⟨⟨Z811,(R (R (R Z5187 u84 84) u117 117) u120 120),Z811,Z811⟩,⟨Z1805,(R (R Z5584 u93 93) u120 120),Z1805,Z1805⟩,⟨(R (R (R Z2874 u103 103) u117 117) u120 120),Z6632,(R (R (R Z2874 u103 103) u117 117) u120 120),(R (R (R Z2874 u103 103) u117 117) u120 120)⟩,⟨Z4211,Z7614,Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4921 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1123 u94 94),(R (R Z5340 u90 90) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2175,(R Z5807 u117 117),Z2175,Z2175⟩,⟨Z3339,(R Z6838 u68 68),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z340 7),(R Z5018 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1363 u28 28),(R (R Z5407 u90 90) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2388 126),Z6104,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3610,(R (R Z7072 u28 28) u80 80),Z3610,Z3610⟩⟩,⟨⟨Z615,(R (R Z5108 u84 84) u93 93),Z615,Z615⟩,⟨Z1637,(R (R (R Z5524 u93 93) u100 100) u109 109),Z1637,Z1637⟩,⟨(R Z2634 u52 52),Z6392,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3826,(R Z7400 u80 80),Z3826,Z3826⟩⟩,⟨⟨Z859,(R (R Z5207 u90 90) u127 127),Z859,Z859⟩,⟨Z1877,(R (R Z5647 u117 117) u120 120),Z1877,Z1877⟩,⟨(R u121 Z2950 121),(R Z6720 u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4295 u90 90),(R Z7740 u28 28),(R Z4295 u90 90),(R Z4295 u90 90)⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4943 u90 90),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u71 Z1158 71),(R (R Z5357 u90 90) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2222,(R Z5846 u127 127),Z2222,Z2222⟩,⟨Z3390,(R Z6865 u68 68),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z428 65),(R Z5046 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1388,(R Z5426 u93 93),Z1388,Z1388⟩,⟨Z2418,Z6172,Z2418,Z2418⟩,⟨Z3661,Z7107,Z3661,Z3661⟩⟩,⟨⟨Z663,(R (R Z5132 u84 84) u100 100),Z663,Z663⟩,⟨(R u65 Z1700 65),(R Z5544 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u120 120),Z6460,(R (R u116 (R Z2713 u100 100) 116) u120 120),(R (R u116 (R Z2713 u100 100) 116) u120 120)⟩,⟨Z3863,(R Z7465 u80 80),Z3863,Z3863⟩⟩,⟨⟨Z917,(R (R Z5231 u93 93) u117 117),Z917,Z917⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5679 u100 100) u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6744 u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4380 u93 93),Z7804,(R Z4380 u93 93),(R Z4380 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4467 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z5301,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1996 7),(R (R Z5729 u109 109) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z6789 u68 68) u80 80),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z293,(R Z4966 u93 93),Z293,Z293⟩,⟨Z1200,(R Z5377 u90 90),Z1200,Z1200⟩,⟨(R u12 Z2249 12),(R (R Z5990 u28 28) u68 68),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3505,Z6898,Z3505,Z3505⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z5073 u84 84) u90 90),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5465 u109 109),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6256 u28 28),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3738,(R Z7205 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1760 u100 100),(R Z5567 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2830,(R Z6568 u28 28),Z2830,Z2830⟩,⟨(R Z4122 u84 84),Z7577,(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4719 u117 117) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,(R (R Z5327 u90 90) u93 93),Z1079,Z1079⟩,⟨(R u121 Z2125 121),(R (R Z5787 u120 120) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3318,(R Z6818 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z321 71),Z4986,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5393 u90 90) u109 109) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2274,Z6040,Z2274,Z2274⟩,⟨Z3550,(R Z7038 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u12 Z557 12),(R Z5089 u84 84),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1579,(R Z5512 u93 93),Z1579,Z1579⟩,⟨(R u116 Z2587 116),(R Z6328 u80 80),(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3787,Z7274,Z3787,Z3787⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5194 u90 90) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1817 u103 103),(R Z5614 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z6652,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,⟨(R (R Z4259 u90 90) u93 93),Z7663,(R (R Z4259 u90 90) u93 93),(R (R Z4259 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4925 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5345 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2185,(R Z5818 u109 109),Z2185,Z2185⟩,⟨Z3353,(R (R Z6842 u28 28) u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5022,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1368,(R (R (R Z5412 u90 90) u117 117) u120 120),Z1368,Z1368⟩,⟨(R u126 Z2394 126),Z6124,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3632,(R Z7079 u80 80),Z3632,Z3632⟩⟩,⟨⟨Z623,(R (R Z5113 u84 84) u93 93),Z623,Z623⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z5528 u93 93) u100 100) u117 117),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2642 116),(R Z6410 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3830,(R (R Z7413 u28 28) u80 80),Z3830,Z3830⟩⟩,⟨⟨Z879,Z5215,Z879,Z879⟩,⟨Z1893,(R (R Z5660 u100 100) u120 120),Z1893,Z1893⟩,⟨(R u121 Z2954 121),(R Z6727 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R (R Z4301 u90 90) u120 120),(R Z7745 u28 28),(R (R Z4301 u90 90) u120 120),(R (R Z4301 u90 90) u120 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4947 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5361 u90 90) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2230,(R Z5852 u127 127),Z2230,Z2230⟩,⟨Z3428,(R Z6871 u68 68),Z3428,Z3428⟩⟩,⟨⟨Z440,(R Z5056 u127 127),Z440,Z440⟩,⟨Z1392,(R Z5431 u100 100),Z1392,Z1392⟩,⟨Z2427,Z6188,Z2427,Z2427⟩,⟨Z3668,(R Z7130 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z5140 u84 84) u109 109),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1723,(R (R Z5550 u93 93) u127 127),Z1723,Z1723⟩,⟨(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120),Z6480,(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120)⟩,⟨Z3880,(R Z7491 u28 28),Z3880,Z3880⟩⟩,⟨⟨Z942,Z5237,Z942,Z942⟩,⟨(R u104 Z1953 104),(R Z5688 u100 100),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u57 Z3020 57),(R Z6750 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4390 u93 93) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4403 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z964 u84 84),(R Z5244 u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z1962 104),(R (R Z5698 u100 100) u117 117),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z3031 57),(R Z6757 u68 68),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4952 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5366 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2238,(R Z5960 u68 68),Z2238,Z2238⟩,⟨Z3446,(R Z6886 u80 80),Z3446,Z3446⟩⟩,⟨⟨Z473,(R (R Z5061 u84 84) u100 100),Z473,Z473⟩,⟨(R (R Z1445 u76 76) u84 84),Z5438,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2452 u103 103) u127 127),Z6204,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3707,Z7148,Z3707,Z3707⟩⟩,⟨⟨(R u7 Z710 7),(R Z5150 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1734,(R (R Z5556 u93 93) u120 120),Z1734,Z1734⟩,⟨(R (R Z2744 u54 54) u61 61),Z6504,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3885,Z7518,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4539 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1046,(R Z5314 u90 90),Z1046,Z1046⟩,⟨(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R Z5758 u120 120),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120)⟩,⟨(R u116 Z3106 116),(R (R Z6796 u28 28) u68 68),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z298,(R Z4972 u93 93),Z298,Z298⟩,⟨Z1207,(R (R Z5382 u90 90) u109 109),Z1207,Z1207⟩,⟨Z2254,(R Z6002 u68 68),Z2254,Z2254⟩,⟨Z3515,Z6913,Z3515,Z3515⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z5078 u84 84) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u30 Z1521 30),Z5474,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u121 Z2541 121),Z6280,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3759,Z7234,Z3759,Z3759⟩⟩,⟨⟨(R u12 Z765 12),(R (R Z5179 u84 84) u117 117),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1765,(R Z5575 u93 93),Z1765,Z1765⟩,⟨Z2839,Z6592,Z2839,Z2839⟩,⟨(R Z4147 u84 84),(R Z7590 u28 28),(R Z4147 u84 84),(R Z4147 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4908 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1103,(R (R Z5333 u90 90) u93 93),Z1103,Z1103⟩,⟨(R (R Z2161 u46 46) u58 58),Z5796,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3324,(R Z6828 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4998 u100 100) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u30 Z1305 30),(R (R Z5399 u90 90) u117 117),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6060,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3572,Z7050,Z3572,Z3572⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z5098 u84 84) u117 117),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5517 u93 93) u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u116 Z2599 116),Z6356,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3805,(R Z7294 u80 80),Z3805,Z3805⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5200 u90 90) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1839 u40 40) u52 52),Z5633,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u57 Z2940 57),Z6700,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4267 u90 90) u100 100),Z7705,(R (R Z4267 u90 90) u100 100),(R (R Z4267 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4934 u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5350 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2196,(R (R Z5831 u109 109) u127 127),Z2196,Z2196⟩,⟨Z3378,(R Z6855 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z404 1),(R Z5031 u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1375,(R (R Z5417 u90 90) u127 127),Z1375,Z1375⟩,⟨Z2407,Z6142,Z2407,Z2407⟩,⟨Z3645,Z7091,Z3645,Z3645⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5121 u84 84),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u1 Z1672 1),(R Z5533 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2647 116),Z6424,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3840,(R (R Z7446 u28 28) u80 80),Z3840,Z3840⟩⟩,⟨⟨Z909,(R (R Z5223 u93 93) u100 100),Z909,Z909⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R Z5669 u100 100) u120 120),(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨(R u121 Z2959 121),(R Z6734 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4311 u90 90) u127 127),(R Z7753 u28 28),(R (R Z4311 u90 90) u127 127),(R (R Z4311 u90 90) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4408 u93 93) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z969,(R Z5274 u120 120),Z969,Z969⟩,⟨Z1968,(R (R (R Z5704 u100 100) u117 117) u127 127),Z1968,Z1968⟩,⟨(R u121 Z3046 121),(R (R Z6769 u28 28) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z268,(R Z4958 u109 109),Z268,Z268⟩,⟨Z1189,(R (R Z5370 u90 90) u120 120),Z1189,Z1189⟩,⟨Z2242,(R (R Z5970 u68 68) u80 80),Z2242,Z2242⟩,⟨Z3473,Z6890,Z3473,Z3473⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5066 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u30 Z1455 30),(R Z5447 u100 100),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6224,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3713,(R Z7188 u80 80),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5156 u84 84) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,(R (R Z5560 u93 93) u109 109),Z1744,Z1744⟩,⟨(R u126 Z2818 126),Z6524,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4068 u93 93),(R Z7527 u28 28),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4632 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1072 u117 117),(R (R Z5319 u90 90) u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2089 57),(R Z5771 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3198 126),(R Z6806 u68 68),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4977 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5386 u90 90) u117 117),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u12 Z2258 12),(R Z6016 u68 68),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3524,(R Z6932 u80 80),Z3524,Z3524⟩⟩,⟨⟨Z545,(R (R Z5082 u84 84) u90 90),Z545,Z545⟩,⟨Z1560,(R Z5493 u127 127),Z1560,Z1560⟩,⟨(R Z2556 u117 117),(R Z6300 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3775,(R Z7250 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z5183 u84 84) u117 117),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1788,(R (R (R Z5581 u93 93) u117 117) u120 120),Z1788,Z1788⟩,⟨Z2850,Z6616,Z2850,Z2850⟩,⟨(R Z4192 u90 90),(R Z7596 u28 28),(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4915 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R (R (R Z5337 u90 90) u93 93) u120 120),Z1114,Z1114⟩,⟨Z2167,Z5800,Z2167,Z2167⟩,⟨Z3333,(R Z6832 u68 68),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z336 7),Z5015,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1358,(R (R Z5404 u90 90) u117 117),Z1358,Z1358⟩,⟨(R (R Z2318 u46 46) u61 61),Z6080,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3603,Z7064,Z3603,Z3603⟩⟩,⟨⟨Z605,(R (R Z5105 u84 84) u93 93),Z605,Z605⟩,⟨(R u30 Z1608 30),(R (R Z5521 u93 93) u100 100),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2613,Z6372,Z2613,Z2613⟩,⟨Z3823,(R Z7354 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5204 u90 90) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1871,(R Z5643 u117 117),Z1871,Z1871⟩,⟨(R u57 Z2947 57),(R (R Z6716 u68 68) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4279 u90 90),(R Z7733 u28 28),(R Z4279 u90 90),(R Z4279 u90 90)⟩⟩⟩,⟨⟨⟨Z157,(R Z4939 u90 90),Z157,Z157⟩,⟨(R u7 Z1146 7),(R (R Z5354 u90 90) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2212,(R Z5842 u127 127),Z2212,Z2212⟩,⟨Z3385,(R Z6860 u68 68),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z422 65),Z5037,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1381,(R Z5422 u93 93),Z1381,Z1381⟩,⟨Z2413,Z6160,Z2413,Z2413⟩,⟨Z3654,Z7100,Z3654,Z3654⟩⟩,⟨⟨Z654,(R (R Z5126 u84 84) u127 127),Z654,Z654⟩,⟨(R u65 Z1694 65),(R (R Z5541 u93 93) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,Z6448,Z2658,Z2658⟩,⟨Z3860,(R (R Z7452 u28 28) u80 80),Z3860,Z3860⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5228 u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1931,(R Z5673 u100 100),Z1931,Z1931⟩,⟨(R u121 Z2963 121),(R Z6739 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4371 u93 93),Z7799,(R Z4371 u93 93),(R Z4371 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4418 u93 93) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z982,(R (R Z5288 u109 109) u117 117),Z982,Z982⟩,⟨(R u7 Z1992 7),(R Z5716 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3059 121),(R (R (R Z6783 u28 28) u68 68) u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z287,(R Z4962 u117 117),Z287,Z287⟩,⟨Z1197,(R (R Z5374 u90 90) u109 109),Z1197,Z1197⟩,⟨(R u12 Z2246 12),(R Z5980 u68 68),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3500,Z6894,Z3500,Z3500⟩⟩,⟨⟨Z493,(R (R Z5070 u84 84) u120 120),Z493,Z493⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5456 u109 109),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u104 Z2482 104),Z6244,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3722,(R Z7198 u80 80),Z3722,Z3722⟩⟩,⟨⟨(R u7 Z725 7),(R Z5160 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1757,(R (R Z5564 u93 93) u109 109),Z1757,Z1757⟩,⟨Z2827,(R Z6548 u28 28),Z2827,Z2827⟩,⟨(R Z4091 u109 109),Z7561,(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4706 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,(R (R Z5323 u90 90) u117 117),Z1076,Z1076⟩,⟨(R u121 Z2117 121),(R Z5782 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6814 u68 68),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z4982,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,(R (R Z5390 u90 90) u109 109),Z1235,Z1235⟩,⟨(R u12 Z2262 12),Z6030,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3545,(R Z6993 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z5086 u84 84) u90 90),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1574,(R (R Z5509 u93 93) u100 100),Z1574,Z1574⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6316 u80 80),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3782,Z7265,Z3782,Z3782⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R (R Z5585 u93 93) u120 120) u127 127),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),Z6640,(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u103 103) u117 117) u120 120) u127 127)⟩,⟨(R Z4221 u109 109),Z7627,(R Z4221 u109 109),(R Z4221 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4922,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1124 u94 94),(R Z5342 u90 90),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2177,(R Z5810 u127 127),Z2177,Z2177⟩,⟨Z3341,(R (R Z6839 u28 28) u68 68),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z342 7),Z5019,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1364 u28 28),(R (R Z5408 u90 90) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2390 126),Z6108,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3611,(R Z7074 u80 80),Z3611,Z3611⟩⟩,⟨⟨Z618,(R (R Z5110 u84 84) u93 93),Z618,Z618⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5525 u93 93) u100 100),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R Z2635 u52 52),Z6400,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3827,(R (R Z7401 u28 28) u80 80),Z3827,Z3827⟩⟩,⟨⟨Z864,(R Z5208 u93 93),Z864,Z864⟩,⟨Z1879,(R (R Z5649 u117 117) u127 127),Z1879,Z1879⟩,⟨(R u121 Z2951 121),(R (R Z6721 u28 28) u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4298 u90 90) u117 117),(R Z7741 u28 28),(R (R Z4298 u90 90) u117 117),(R (R Z4298 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4944 u90 90) u109 109),Z164,Z164⟩,⟨(R u71 Z1161 71),(R (R Z5358 u90 90) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2224,(R (R Z5847 u117 117) u120 120),Z2224,Z2224⟩,⟨Z3424,(R Z6866 u68 68),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z430 65),(R Z5047 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1389,(R (R Z5427 u93 93) u117 117),Z1389,Z1389⟩,⟨Z2423,(R Z6176 u80 80),Z2423,Z2423⟩,⟨Z3663,(R Z7118 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z683,(R (R Z5133 u84 84) u100 100),Z683,Z683⟩,⟨(R u65 Z1701 65),(R (R Z5547 u93 93) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120),Z6464,(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120)⟩,⟨Z3866,(R Z7470 u80 80),Z3866,Z3866⟩⟩,⟨⟨Z926,(R (R Z5232 u93 93) u120 120),Z926,Z926⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5680 u100 100) u109 109),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6745 u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4383 u93 93),Z7812,(R Z4383 u93 93),(R Z4383 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4478 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R Z5302 u127 127),Z1023,Z1023⟩,⟨(R u7 Z1997 7),(R Z5753 u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z6790 u68 68) u80 80),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z294,(R (R Z4967 u93 93) u100 100),Z294,Z294⟩,⟨Z1201,(R (R Z5378 u90 90) u117 117),Z1201,Z1201⟩,⟨Z2250,(R (R Z5992 u28 28) u68 68),Z2250,Z2250⟩,⟨Z3506,Z6900,Z3506,Z3506⟩⟩,⟨⟨Z519,(R (R (R Z5074 u84 84) u90 90) u93 93),Z519,Z519⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5468,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u57 Z2509 57),Z6260,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3739,Z7211,Z3739,Z3739⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1761 u100 100),(R (R Z5568 u93 93) u117 117),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2833,Z6572,Z2833,Z2833⟩,⟨(R Z4123 u84 84),(R Z7578 u28 28),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4904 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,(R (R (R Z5328 u90 90) u93 93) u100 100),Z1082,Z1082⟩,⟨Z2136,(R Z5790 u109 109),Z2136,Z2136⟩,⟨Z3319,(R (R Z6819 u28 28) u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z324 71),(R Z4987 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5394 u90 90) u109 109) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2280,(R Z6044 u80 80),Z2280,Z2280⟩,⟨Z3564,(R Z7043 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u12 Z559 12),(R Z5091 u84 84),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1584,(R (R Z5513 u93 93) u109 109),Z1584,Z1584⟩,⟨(R u116 Z2589 116),(R Z6336 u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3789,Z7275,Z3789,Z3789⟩⟩,⟨⟨(R u1 Z825 1),(R Z5195 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1820,(R Z5622 u120 120),Z1820,Z1820⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6660,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R (R Z4260 u90 90) u93 93),(R Z7688 u28 28),(R (R Z4260 u90 90) u93 93),(R (R Z4260 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4927,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,(R Z5346 u90 90),Z1129,Z1129⟩,⟨Z2186,(R (R Z5824 u109 109) u117 117),Z2186,Z2186⟩,⟨Z3372,(R (R Z6844 u28 28) u68 68),Z3372,Z3372⟩⟩,⟨⟨Z387,Z5023,Z387,Z387⟩,⟨Z1369,(R (R Z5413 u90 90) u117 117),Z1369,Z1369⟩,⟨Z2401,Z6128,Z2401,Z2401⟩,⟨Z3633,Z7082,Z3633,Z3633⟩⟩,⟨⟨Z625,(R (R (R Z5114 u84 84) u93 93) u127 127),Z625,Z625⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z5529 u93 93) u100 100) u120 120),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2643 116),(R Z6412 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3831,(R Z7422 u80 80),Z3831,Z3831⟩⟩,⟨⟨Z882,Z5216,Z882,Z882⟩,⟨Z1894,(R Z5663 u100 100),Z1894,Z1894⟩,⟨(R u121 Z2955 121),(R Z6728 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4303 u90 90) u120 120),(R Z7747 u28 28),(R (R Z4303 u90 90) u120 120),(R (R Z4303 u90 90) u120 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4948 u90 90) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5362 u90 90) u100 100) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2233,(R Z5856 u127 127),Z2233,Z2233⟩,⟨Z3433,(R Z6878 u68 68),Z3433,Z3433⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z5057 u84 84) u90 90),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1393,Z5433,Z1393,Z1393⟩,⟨Z2434,Z6192,Z2434,Z2434⟩,⟨Z3671,(R Z7131 u28 28),Z3671,Z3671⟩⟩,⟨⟨(R Z703 u94 94),(R Z5142 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1724,(R (R Z5551 u93 93) u109 109),Z1724,Z1724⟩,⟨Z2735,Z6484,Z2735,Z2735⟩,⟨Z3881,Z7497,Z3881,Z3881⟩⟩,⟨⟨Z943,Z5238,Z943,Z943⟩,⟨(R u104 Z1954 104),(R (R Z5689 u100 100) u117 117),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z3021 57),(R Z6751 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4391 u93 93) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4405 u93 93) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R Z5246 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z1963 104),(R (R Z5699 u100 100) u120 120),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u57 Z3032 57),(R Z6760 u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4954 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1177,(R Z5367 u90 90),Z1177,Z1177⟩,⟨Z2239,(R Z5962 u68 68),Z2239,Z2239⟩,⟨Z3447,Z6887,Z3447,Z3447⟩⟩,⟨⟨Z484,(R Z5063 u84 84),Z484,Z484⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5439 u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),Z6208,(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,⟨Z3708,Z7154,Z3708,Z3708⟩⟩,⟨⟨(R u7 Z713 7),(R Z5151 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1735,(R Z5557 u93 93),Z1735,Z1735⟩,⟨(R Z2745 u61 61),Z6508,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨(R Z4059 u90 90),(R Z7522 u28 28),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4590 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1047,(R (R Z5315 u90 90) u100 100),Z1047,Z1047⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),Z5759,(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨(R u116 Z3117 116),(R Z6798 u68 68),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4974 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1210,(R Z5383 u90 90),Z1210,Z1210⟩,⟨(R u12 Z2255 12),(R Z6004 u68 68),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3517,Z6918,Z3517,Z3517⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z5079 u84 84) u90 90),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1553,(R Z5480 u127 127),Z1553,Z1553⟩,⟨(R u121 Z2542 121),Z6284,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3760,Z7244,Z3760,Z3760⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5180 u84 84) u120 120),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1771,(R (R Z5577 u93 93) u117 117),Z1771,Z1771⟩,⟨Z2840,Z6600,Z2840,Z2840⟩,⟨(R Z4171 u84 84),(R Z7591 u28 28),(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4911 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1105,(R (R Z5334 u90 90) u93 93),Z1105,Z1105⟩,⟨(R (R Z2162 u46 46) u58 58),Z5797,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3325,(R (R Z6829 u28 28) u68 68),Z3325,Z3325⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z5010,(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5400 u90 90) u120 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6068,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3574,Z7054,Z3574,Z3574⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R Z5101 u84 84) u127 127),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5518 u93 93) u120 120),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u116 Z2602 116),Z6360,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3806,(R (R Z7297 u28 28) u80 80),Z3806,Z3806⟩⟩,⟨⟨(R u65 Z847 65),(R Z5201 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1842 u52 52),(R Z5637 u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u57 Z2941 57),Z6708,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4271 u90 90),Z7708,(R Z4271 u90 90),(R Z4271 u90 90)⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4935,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u7 Z1141 7),(R (R Z5351 u90 90) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2198,Z2198⟩,⟨Z3380,(R Z6856 u68 68),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5032 u109 109) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1376,(R Z5418 u93 93),Z1376,Z1376⟩,⟨Z2409,Z6144,Z2409,Z2409⟩,⟨Z3649,Z7092,Z3649,Z3649⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5122 u84 84),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u1 Z1674 1),(R (R Z5534 u93 93) u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2648 116),Z6428,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3854,(R (R Z7447 u28 28) u80 80),Z3854,Z3854⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5225 u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5670 u100 100),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2960 121),(R Z6735 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4315 u93 93),(R Z7763 u28 28),(R Z4315 u93 93),(R Z4315 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4411 u93 93) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z971,Z5279,Z971,Z971⟩,⟨Z1969,(R (R (R Z5706 u100 100) u120 120) u127 127),Z1969,Z1969⟩,⟨(R u121 Z3047 121),(R (R Z6779 u68 68) u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z269,Z4959,Z269,Z269⟩,⟨Z1193,(R Z5371 u90 90),Z1193,Z1193⟩,⟨Z2243,(R (R Z5972 u68 68) u80 80),Z2243,Z2243⟩,⟨Z3489,(R Z6891 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5067 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1461,(R Z5449 u100 100),Z1461,Z1461⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6232,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3715,(R (R Z7192 u28 28) u80 80),Z3715,Z3715⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5157 u84 84) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1746,(R (R Z5561 u93 93) u109 109),Z1746,Z1746⟩,⟨(R (R Z2821 u117 117) u120 120),Z6532,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z4071,(R Z7528 u28 28),Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4636 u109 109) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5320 u90 90),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u57 Z2093 57),Z5772,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3207 126),(R (R Z6808 u28 28) u68 68),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4978 u93 93) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5387 u90 90) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2259,(R Z6018 u68 68),Z2259,Z2259⟩,⟨Z3525,(R Z6933 u80 80),Z3525,Z3525⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z5083 u84 84) u90 90),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1566,(R Z5502 u127 127),Z1566,Z1566⟩,⟨Z2560,(R Z6304 u80 80),Z2560,Z2560⟩,⟨Z3776,(R Z7253 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z5184 u84 84) u120 120),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1790,(R (R Z5582 u93 93) u117 117),Z1790,Z1790⟩,⟨Z2851,Z6620,Z2851,Z2851⟩,⟨(R Z4199 u93 93),Z7605,(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4917 u84 84) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1118,(R (R Z5338 u90 90) u93 93),Z1118,Z1118⟩,⟨Z2171,Z5802,Z2171,Z2171⟩,⟨Z3335,(R Z6835 u68 68),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z337 7),Z5016,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1359,(R (R Z5405 u90 90) u120 120),Z1359,Z1359⟩,⟨(R (R Z2320 u46 46) u61 61),Z6092,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3608,(R Z7068 u80 80),Z3608,Z3608⟩⟩,⟨⟨Z606,(R (R Z5106 u84 84) u93 93),Z606,Z606⟩,⟨(R u30 Z1609 30),(R (R Z5522 u93 93) u100 100),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2632,Z6376,Z2632,Z2632⟩,⟨Z3824,(R Z7355 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5205 u90 90) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1873,(R Z5644 u120 120),Z1873,Z1873⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6717 u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R Z4283 u90 90) u109 109),(R Z7734 u28 28),(R (R Z4283 u90 90) u109 109),(R (R Z4283 u90 90) u109 109)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4940 u90 90) u100 100),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u7 Z1148 7),(R (R (R Z5355 u90 90) u100 100) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2219,(R Z5843 u117 117),Z2219,Z2219⟩,⟨Z3386,(R Z6862 u68 68),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z424 65),(R Z5041 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1384,(R (R Z5423 u93 93) u109 109),Z1384,Z1384⟩,⟨Z2415,Z6166,Z2415,Z2415⟩,⟨Z3656,Z7103,Z3656,Z3656⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z5127 u84 84) u100 100),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u65 Z1695 65),(R Z5542 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2665,Z6452,Z2665,Z2665⟩,⟨Z3861,(R Z7461 u80 80),Z3861,Z3861⟩⟩,⟨⟨(R Z915 u90 90),(R Z5229 u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z5676 u100 100) u117 117),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2964 121),(R Z6740 u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R Z4374 u93 93) u100 100),Z7800,(R (R Z4374 u93 93) u100 100),(R (R Z4374 u93 93) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4419 u93 93) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z994 u28 28) u52 52),Z5292,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1993 7),(R Z5717 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3060 121),(R (R Z6785 u68 68) u80 80),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z291,(R Z4963 u120 120),Z291,Z291⟩,⟨Z1198,(R Z5375 u90 90),Z1198,Z1198⟩,⟨Z2247,(R Z5984 u68 68),Z2247,Z2247⟩,⟨Z3501,Z6895,Z3501,Z3501⟩⟩,⟨⟨(R u12 Z499 12),(R Z5071 u84 84),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5463 u127 127),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u104 Z2485 104),Z6248,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3735,Z7203,Z3735,Z3735⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5162 u84 84) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1758,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1758,Z1758⟩,⟨Z2828,(R Z6556 u28 28),Z2828,Z2828⟩,⟨(R Z4092 u109 109),Z7563,(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨Z35,(R Z4707 u127 127),Z35,Z35⟩,⟨Z1077,(R (R Z5324 u90 90) u120 120),Z1077,Z1077⟩,⟨(R u121 Z2119 121),(R (R Z5783 u117 117) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6815 u68 68),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4983 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1239 57),(R (R Z5391 u90 90) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2269,Z6032,Z2269,Z2269⟩,⟨Z3546,(R Z6994 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u12 Z553 12),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1577,(R Z5510 u93 93),Z1577,Z1577⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6320 u80 80),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3784,Z7268,Z3784,Z3784⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5191 u84 84) u120 120) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5586 u93 93) u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R (R Z2876 u103 103) u120 120) u127 127),Z6642,(R (R (R Z2876 u103 103) u120 120) u127 127),(R (R (R Z2876 u103 103) u120 120) u127 127)⟩,⟨Z4231,Z7629,Z4231,Z4231⟩⟩⟩,⟨⟨⟨Z88,(R Z4923 u93 93),Z88,Z88⟩,⟨(R Z1126 u94 94),(R Z5343 u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2180,(R Z5816 u127 127),Z2180,Z2180⟩,⟨Z3351,(R (R Z6840 u28 28) u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z363 71),(R Z5020 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1365 u28 28),(R (R Z5409 u90 90) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2391 126),(R Z6112 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3613,(R Z7075 u80 80),Z3613,Z3613⟩⟩,⟨⟨Z620,(R (R (R Z5111 u84 84) u93 93) u117 117),Z620,Z620⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5526 u93 93) u100 100),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2638 u52 52),Z6404,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3828,(R Z7407 u80 80),Z3828,Z3828⟩⟩,⟨⟨Z875,Z5209,Z875,Z875⟩,⟨Z1885,(R (R Z5651 u120 120) u127 127),Z1885,Z1885⟩,⟨(R u121 Z2952 121),(R Z6723 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4299 u90 90) u117 117),(R Z7742 u28 28),(R (R Z4299 u90 90) u117 117),(R (R Z4299 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨Z194,(R Z4945 u90 90),Z194,Z194⟩,⟨(R u71 Z1163 71),(R (R (R Z5359 u90 90) u100 100) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2225,(R (R Z5849 u117 117) u127 127),Z2225,Z2225⟩,⟨Z3425,(R Z6868 u68 68),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5053 u117 117) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1390,(R (R Z5428 u93 93) u120 120),Z1390,Z1390⟩,⟨Z2425,Z6180,Z2425,Z2425⟩,⟨Z3665,Z7124,Z3665,Z3665⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R Z5134 u84 84) u100 100) u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1712,(R (R Z5548 u93 93) u120 120),Z1712,Z1712⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6468,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3868,(R Z7471 u80 80),Z3868,Z3868⟩⟩,⟨⟨Z938,(R Z5233 u93 93),Z938,Z938⟩,⟨(R u104 Z1951 104),(R (R (R Z5683 u100 100) u109 109) u117 117),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3018,(R Z6748 u68 68),Z3018,Z3018⟩,⟨(R Z4387 u93 93),Z7827,(R Z4387 u93 93),(R Z4387 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4486 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1032,(R Z5304 u120 120),Z1032,Z1032⟩,⟨(R u104 Z2071 104),Z5754,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6793 u68 68),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z295,(R Z4969 u93 93),Z295,Z295⟩,⟨Z1203,(R (R Z5379 u90 90) u120 120),Z1203,Z1203⟩,⟨(R u12 Z2251 12),(R Z5996 u68 68),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3508,Z6903,Z3508,Z3508⟩⟩,⟨⟨Z532,(R (R Z5075 u84 84) u90 90),Z532,Z532⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5470 u120 120),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u57 Z2512 57),Z6264,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3754,(R Z7217 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R u71 Z749 71),(R Z5172 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1762 u100 100),(R (R Z5569 u93 93) u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2834,Z6576,Z2834,Z2834⟩,⟨(R (R Z4127 u84 84) u90 90),Z7584,(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4905 u84 84) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u30 Z1087 30),(R (R Z5330 u90 90) u93 93),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5791 u109 109),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3320,(R Z6822 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z325 71),(R Z4990 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),(R (R Z5395 u90 90) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2289 u100 100),Z6048,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3568,Z7045,Z3568,Z3568⟩⟩,⟨⟨(R u12 Z561 12),(R Z5092 u84 84),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1585,(R Z5514 u93 93),Z1585,Z1585⟩,⟨(R u116 Z2590 116),(R Z6340 u80 80),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3792,Z7279,Z3792,Z3792⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5196 u90 90) u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1822,(R Z5624 u127 127),Z1822,Z1822⟩,⟨(R (R (R Z2903 u40 40) u52 52) u64 64),Z6664,(R (R (R Z2903 u40 40) u52 52) u64 64),(R (R (R Z2903 u40 40) u52 52) u64 64)⟩,⟨(R Z4261 u90 90),(R Z7689 u28 28),(R Z4261 u90 90),(R Z4261 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4928,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5347 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2187,(R (R Z5827 u109 109) u127 127),Z2187,Z2187⟩,⟨Z3373,(R (R Z6845 u28 28) u68 68),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z389 1),Z5024,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1370,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1370,Z1370⟩,⟨Z2402,(R Z6130 u28 28),Z2402,Z2402⟩,⟨Z3641,Z7083,Z3641,Z3641⟩⟩,⟨⟨(R Z646 u93 93),(R Z5118 u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1659,(R (R Z5530 u93 93) u100 100),Z1659,Z1659⟩,⟨(R u116 Z2644 116),Z6416,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3832,(R Z7440 u80 80),Z3832,Z3832⟩⟩,⟨⟨Z885,(R Z5219 u120 120),Z885,Z885⟩,⟨Z1895,(R Z5665 u100 100),Z1895,Z1895⟩,⟨(R u121 Z2956 121),(R Z6731 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4304 u90 90) u120 120),(R Z7748 u28 28),(R (R Z4304 u90 90) u120 120),(R (R Z4304 u90 90) u120 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4949 u90 90) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5363 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2234,(R (R Z5867 u120 120) u127 127),Z2234,Z2234⟩,⟨Z3437,(R Z6880 u68 68),Z3437,Z3437⟩⟩,⟨⟨(R u12 Z453 12),(R Z5058 u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1427,Z5434,Z1427,Z1427⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),(R Z6196 u28 28),(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3672,(R Z7133 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5143 u84 84),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1725,(R Z5552 u93 93),Z1725,Z1725⟩,⟨(R (R Z2740 u54 54) u61 61),Z6492,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3882,Z7508,Z3882,Z3882⟩⟩,⟨⟨Z956,(R Z5239 u109 109),Z956,Z956⟩,⟨Z1956,(R (R Z5690 u100 100) u120 120),Z1956,Z1956⟩,⟨(R u57 Z3022 57),(R Z6753 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4392 u93 93) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4406 u93 93) u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z967 u84 84),(R (R Z5254 u100 100) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z1965 104),(R (R Z5701 u100 100) u127 127),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z3033 57),(R Z6761 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z247,Z4956,Z247,Z247⟩,⟨Z1182,(R Z5368 u90 90),Z1182,Z1182⟩,⟨Z2240,(R Z5964 u68 68),Z2240,Z2240⟩,⟨Z3469,Z6888,Z3469,Z3469⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5064 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u30 Z1449 30),(R Z5440 u120 120),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2454,Z6212,Z2454,Z2454⟩,⟨Z3710,Z7155,Z3710,Z3710⟩⟩,⟨⟨(R u7 Z714 7),(R Z5152 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1736,(R (R Z5558 u93 93) u127 127),Z1736,Z1736⟩,⟨(R u126 Z2815 126),Z6512,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4060 u90 90),(R Z7523 u28 28),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4594,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1049,(R Z5317 u90 90),Z1049,Z1049⟩,⟨(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R Z5760 u127 127),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120)⟩,⟨(R Z3120 u128 128),(R Z6799 u68 68),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4975 u93 93) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1222,(R Z5384 u90 90),Z1222,Z1222⟩,⟨Z2256,(R Z6008 u68 68),Z2256,Z2256⟩,⟨Z3519,Z6919,Z3519,Z3519⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z5080 u84 84) u90 90) u109 109),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1554,(R (R Z5484 u109 109) u117 117),Z1554,Z1554⟩,⟨(R u121 Z2547 121),Z6292,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3762,(R Z7248 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R u12 Z771 12),(R Z5181 u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1773,(R (R Z5578 u93 93) u120 120),Z1773,Z1773⟩,⟨Z2842,Z6604,Z2842,Z2842⟩,⟨(R (R Z4176 u84 84) u117 117),(R Z7593 u28 28),(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4912 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,(R (R Z5335 u90 90) u93 93),Z1108,Z1108⟩,⟨Z2164,(R Z5798 u117 117),Z2164,Z2164⟩,⟨Z3326,(R Z6830 u68 68),Z3326,Z3326⟩⟩,⟨⟨Z334,Z5012,Z334,Z334⟩,⟨Z1341,(R Z5401 u90 90),Z1341,Z1341⟩,⟨Z2310,Z6072,Z2310,Z2310⟩,⟨Z3575,Z7055,Z3575,Z3575⟩⟩,⟨⟨Z599,(R (R Z5102 u84 84) u93 93),Z599,Z599⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5519 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2605,(R Z6364 u28 28),Z2605,Z2605⟩,⟨Z3808,(R Z7303 u80 80),Z3808,Z3808⟩⟩,⟨⟨(R u65 Z849 65),(R Z5202 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1843 u40 40) u52 52),Z5638,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u57 Z2945 57),(R Z6713 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4275 u90 90),Z7714,(R Z4275 u90 90),(R Z4275 u90 90)⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4937 u90 90),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u7 Z1143 7),(R (R Z5352 u90 90) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2200,(R (R (R Z5836 u109 109) u120 120) u127 127),Z2200,Z2200⟩,⟨Z3382,(R Z6857 u68 68),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5035 u109 109) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1377,(R (R Z5419 u93 93) u100 100),Z1377,Z1377⟩,⟨Z2411,Z6148,Z2411,Z2411⟩,⟨Z3651,Z7096,Z3651,Z3651⟩⟩,⟨⟨Z652,(R (R Z5123 u84 84) u117 117),Z652,Z652⟩,⟨(R u65 Z1689 65),(R Z5535 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2649 116),Z6436,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3858,(R (R Z7449 u28 28) u80 80),Z3858,Z3858⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5226 u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R Z5671 u100 100) u127 127),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R u121 Z2961 121),(R Z6737 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4316 u93 93),(R Z7765 u28 28),(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4412 u93 93) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z973,(R Z5282 u120 120),Z973,Z973⟩,⟨Z1975,(R Z5709 u109 109),Z1975,Z1975⟩,⟨(R u121 Z3048 121),(R (R Z6780 u68 68) u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z270,Z4960,Z270,Z270⟩,⟨Z1194,(R (R Z5372 u90 90) u127 127),Z1194,Z1194⟩,⟨Z2244,(R Z5976 u68 68),Z2244,Z2244⟩,⟨Z3491,Z6892,Z3491,Z3491⟩⟩,⟨⟨(R Z491 u90 90),(R Z5068 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5453 u100 100) u127 127),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z6236 u80 80),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3716,(R Z7194 u80 80),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z722 7),(R Z5158 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1755,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1755,Z1755⟩,⟨Z2825,(R Z6536 u28 28),Z2825,Z2825⟩,⟨Z4083,Z7548,Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4646 u109 109) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5321 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2095 57),(R Z5779 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6810 u68 68),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4979 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5388 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u12 Z2260 12),(R Z6020 u68 68),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3528,(R Z6942 u80 80),Z3528,Z3528⟩⟩,⟨⟨(R u12 Z548 12),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1571,(R (R Z5505 u117 117) u127 127),Z1571,Z1571⟩,⟨Z2570,(R Z6308 u80 80),Z2570,Z2570⟩,⟨Z3778,(R Z7254 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z782,(R (R Z5186 u84 84) u127 127),Z782,Z782⟩,⟨Z1791,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1791,Z1791⟩,⟨(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),Z6628,(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u103 103) u117 117) u120 120) u127 127)⟩,⟨(R Z4200 u93 93),Z7608,(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4920 u84 84) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1121,(R (R (R Z5339 u90 90) u93 93) u127 127),Z1121,Z1121⟩,⟨Z2173,(R Z5806 u127 127),Z2173,Z2173⟩,⟨Z3337,(R Z6836 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z339 7),(R Z5017 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1362 u28 28),(R Z5406 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u126 Z2386 126),Z6100,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3609,(R Z7069 u80 80),Z3609,Z3609⟩⟩,⟨⟨Z609,(R (R (R Z5107 u84 84) u93 93) u109 109),Z609,Z609⟩,⟨Z1614,(R (R Z5523 u93 93) u100 100),Z1614,Z1614⟩,⟨Z2633,Z6380,Z2633,Z2633⟩,⟨Z3825,(R Z7398 u80 80),Z3825,Z3825⟩⟩,⟨⟨(R u65 Z856 65),(R Z5206 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1876,(R Z5646 u127 127),Z1876,Z1876⟩,⟨(R u121 Z2949 121),(R Z6719 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4291 u90 90),(R Z7737 u28 28),(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩⟩,⟨⟨⟨Z160,(R Z4942 u90 90),Z160,Z160⟩,⟨(R u7 Z1149 7),(R (R Z5356 u90 90) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2220,(R Z5844 u120 120),Z2220,Z2220⟩,⟨Z3388,(R Z6863 u68 68),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z427 65),(R Z5044 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1386,(R Z5424 u93 93),Z1386,Z1386⟩,⟨Z2417,Z6168,Z2417,Z2417⟩,⟨Z3658,Z7104,Z3658,Z3658⟩⟩,⟨⟨Z657,(R (R Z5128 u84 84) u100 100),Z657,Z657⟩,⟨(R u65 Z1698 65),(R (R Z5543 u93 93) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2694 116),(R Z6456 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3862,(R Z7464 u80 80),Z3862,Z3862⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5230 u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5678 u100 100),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6741 u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4379 u93 93),Z7802,(R Z4379 u93 93),(R Z4379 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4420 u93 93) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5300 u120 120),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u7 Z1995 7),(R Z5725 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3071,(R (R Z6786 u68 68) u80 80),Z3071,Z3071⟩⟩,⟨⟨Z292,(R Z4965 u127 127),Z292,Z292⟩,⟨Z1199,(R Z5376 u90 90),Z1199,Z1199⟩,⟨Z2248,(R Z5988 u68 68),Z2248,Z2248⟩,⟨Z3503,Z6897,Z3503,Z3503⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z5072 u84 84) u127 127),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5464,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u104 Z2491 104),Z6252,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3737,Z7204,Z3737,Z3737⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5167 u84 84) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1759 u100 100),(R Z5566 u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2829,(R Z6560 u28 28),Z2829,Z2829⟩,⟨(R Z4105 u117 117),(R Z7568 u28 28),(R Z4105 u117 117),(R Z4105 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4717 u117 117) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u30 Z1078 30),(R (R Z5326 u90 90) u127 127),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 Z2123 121),(R (R Z5785 u117 117) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6817 u68 68),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4984,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1242 57),(R (R Z5392 u90 90) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2271,Z6036,Z2271,Z2271⟩,⟨Z3548,Z7012,Z3548,Z3548⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z5088 u84 84) u93 93),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1578,(R Z5511 u93 93),Z1578,Z1578⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6324 u80 80),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3786,Z7269,Z3786,Z3786⟩⟩,⟨⟨(R u1 Z821 1),(R Z5193 u90 90),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R Z1816 u100 100) u103 103),(R (R Z5597 u100 100) u127 127),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6644,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,⟨(R Z4239 u117 117),(R Z7645 u28 28),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4924,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z5344 u90 90) u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2183,(R Z5817 u109 109),Z2183,Z2183⟩,⟨Z3352,(R (R Z6841 u28 28) u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5021 u109 109),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1366 u28 28),(R (R Z5411 u90 90) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 Z2393 126),Z6120,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3620,(R Z7078 u80 80),Z3620,Z3620⟩⟩,⟨⟨Z621,(R (R (R Z5112 u84 84) u93 93) u120 120),Z621,Z621⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z5527 u93 93) u100 100),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2640 116),Z6408,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3829,(R Z7412 u80 80),Z3829,Z3829⟩⟩,⟨⟨Z877,Z5213,Z877,Z877⟩,⟨Z1888,(R (R Z5659 u100 100) u117 117),Z1888,Z1888⟩,⟨(R u121 Z2953 121),(R Z6724 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R (R Z4300 u90 90) u117 117),(R Z7744 u28 28),(R (R Z4300 u90 90) u117 117),(R (R Z4300 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4946 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5360 u90 90) u100 100) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2226,(R (R Z5851 u120 120) u127 127),Z2226,Z2226⟩,⟨Z3427,(R Z6870 u68 68),Z3427,Z3427⟩⟩,⟨⟨Z436,(R Z5054 u120 120),Z436,Z436⟩,⟨Z1391,(R (R Z5430 u93 93) u127 127),Z1391,Z1391⟩,⟨Z2426,Z6184,Z2426,Z2426⟩,⟨Z3666,(R Z7129 u28 28),Z3666,Z3666⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5138 u84 84),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1713,(R Z5549 u93 93),Z1713,Z1713⟩,⟨(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120),Z6472,(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120)⟩,⟨Z3875,(R Z7483 u80 80),Z3875,Z3875⟩⟩,⟨⟨Z940,(R (R Z5234 u93 93) u127 127),Z940,Z940⟩,⟨(R u104 Z1952 104),(R (R (R Z5686 u100 100) u109 109) u127 127),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u57 Z3019 57),(R (R Z6749 u68 68) u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4388 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4488 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1034,(R Z5306 u127 127),Z1034,Z1034⟩,⟨(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),Z5756,(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6794 u68 68),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z296,(R Z4970 u93 93),Z296,Z296⟩,⟨Z1205,(R Z5380 u90 90),Z1205,Z1205⟩,⟨(R u12 Z2252 12),(R Z5998 u68 68),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3509,Z6905,Z3509,Z3509⟩⟩,⟨⟨Z535,(R (R (R Z5076 u84 84) u90 90) u100 100),Z535,Z535⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5472 u127 127),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u57 Z2518 57),Z6268,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3756,Z7223,Z3756,Z3756⟩⟩,⟨⟨(R u71 Z751 71),(R Z5173 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1763,(R Z5570 u93 93),Z1763,Z1763⟩,⟨Z2836,Z6580,Z2836,Z2836⟩,⟨(R (R Z4133 u84 84) u93 93),(R Z7588 u28 28),(R (R Z4133 u84 84) u93 93),(R (R Z4133 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4906 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1088,(R (R Z5331 u90 90) u93 93),Z1088,Z1088⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5792 u109 109) u117 117),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3321,(R Z6825 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z327 71),(R Z4992 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R (R Z5396 u90 90) u109 109) u127 127),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6052,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3569,Z7046,Z3569,Z3569⟩⟩,⟨⟨(R u12 Z564 12),(R Z5096 u84 84),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1600 u93 93),(R Z5515 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2596,(R Z6348 u80 80),Z2596,Z2596⟩,⟨Z3801,Z7287,Z3801,Z3801⟩⟩,⟨⟨(R u65 Z840 65),(R Z5198 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1827,(R (R Z5631 u109 109) u127 127),Z1827,Z1827⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z6672,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,⟨(R Z4263 u90 90),(R Z7690 u28 28),(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4929 u109 109),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5348 u90 90) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2188,(R (R Z5828 u109 109) u117 117),Z2188,Z2188⟩,⟨Z3375,(R (R Z6847 u28 28) u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z392 1),Z5027,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1372,(R (R Z5415 u90 90) u120 120),Z1372,Z1372⟩,⟨Z2403,Z6134,Z2403,Z2403⟩,⟨Z3642,Z7084,Z3642,Z3642⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z5119 u84 84) u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u1 Z1663 1),(R (R (R Z5531 u93 93) u100 100) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2645 116),Z6420,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3833,(R (R Z7444 u28 28) u80 80),Z3833,Z3833⟩⟩,⟨⟨Z887,(R Z5221 u127 127),Z887,Z887⟩,⟨Z1897,(R Z5667 u100 100),Z1897,Z1897⟩,⟨(R u121 Z2957 121),(R Z6732 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4307 u90 90),(R Z7750 u28 28),(R Z4307 u90 90),(R Z4307 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4950 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),(R Z5364 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2236,(R Z5956 u68 68),Z2236,Z2236⟩,⟨Z3439,Z6884,Z3439,Z3439⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z5059 u84 84) u93 93),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5435 u109 109),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2449 u103 103) u109 109),Z6200,(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,⟨Z3675,(R Z7134 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z705,(R Z5148 u84 84),Z705,Z705⟩,⟨Z1726,(R Z5554 u93 93),Z1726,Z1726⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6496 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3883,Z7511,Z3883,Z3883⟩⟩,⟨⟨Z958,Z5241,Z958,Z958⟩,⟨Z1957,(R Z5691 u100 100),Z1957,Z1957⟩,⟨(R u57 Z3029 57),(R (R Z6754 u28 28) u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4399 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32869 ok32869)
