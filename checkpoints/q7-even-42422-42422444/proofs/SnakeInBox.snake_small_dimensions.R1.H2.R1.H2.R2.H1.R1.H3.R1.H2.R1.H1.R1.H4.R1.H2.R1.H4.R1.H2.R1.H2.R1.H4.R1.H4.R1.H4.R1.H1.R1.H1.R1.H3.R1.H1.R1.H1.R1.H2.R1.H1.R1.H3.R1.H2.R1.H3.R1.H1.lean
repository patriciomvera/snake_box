import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s39636 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162411) (lf 8781650069469870669862) (lf 57349)) (node (lf 4228128799) (lf 100066027552796) (lf 4228128799) (lf 4228128799)) (node (lf 11946770586) (lf 12885770304) (lf 11946770586) (lf 11946770586)) (node (lf 14832853205) (lf 134705073422430) (lf 14832853205) (lf 14832853205))) (node (node (lf 1188989884648439812) (lf 810742499986800684) (lf 909831583702794302) (lf 1188989884648439812)) (node (lf 15369412773) (lf 100067101294636) (lf 15369412773) (lf 15369412773)) (node (lf 97926681079912863791333380) (lf 13691076684) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 127008828350631) (lf 8781316788803793485836) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187857) (lf 900825487650652224) (lf 1187857) (lf 1187857)) (node (lf 130303739076749) (lf 8043645206227906461748) (lf 130303739076749) (lf 130303739076749)) (node (lf 110514207752328) (lf 1035953265735155812) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129789796400) (lf 6494019607249497178132) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 12282224791) (lf 14630871130) (lf 12282224791) (lf 12282224791)) (node (lf 12282388643) (lf 8043681236124437119030) (lf 12282388643) (lf 12282388643)) (node (lf 62127843418185) (lf 1103473178908606496) (lf 62127843418185) (lf 62127843418185)) (node (lf 7449862207) (lf 101165807829024) (lf 7449862207) (lf 7449862207)))) (node (node (node (lf 1204357) (lf 3227975) (lf 101166881570864) (lf 1204357)) (node (lf 14966579351) (lf 8412616103305648078876) (lf 14966579351) (lf 14966579351)) (node (lf 864796144030826654) (lf 1116998268758081600) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610177917086) (lf 675614716265152520) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 1400971) (lf 1116987273641295883) (lf 108858631127110) (lf 1400971)) (node (lf 12282355879) (lf 9150449846254446313516) (lf 12282355879) (lf 12282355879)) (node (lf 125907840311429) (lf 1117004865827848268) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500755017) (lf 6272631652368769122316) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11879587985) (lf 1080969473014235200) (lf 11879587985) (lf 11879587985)) (node (lf 7449600047) (lf 112162266251316) (lf 7449600047) (lf 7449600047)) (node (lf 120410282221763) (lf 1103478674856214536) (lf 120410282221763) (lf 120410282221763)) (node (lf 679987) (lf 972858890352525332) (lf 679987) (lf 679987))) (node (node (lf 14564139157) (lf 119853881704459) (lf 14564139157) (lf 14564139157)) (node (lf 34638307581975) (lf 8412670160794827784246) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569923) (lf 134702523793446) (lf 14698569923) (lf 14698569923)) (node (lf 3285391) (lf 972865487422292000) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 3211625) (lf 972881985465417790) (lf 1409359877)) (node (lf 864779649745649808) (lf 125354795368476) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 869299194036617376) (lf 9150539933640156676168) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7181459523) (lf 101164197412872) (lf 7181459523) (lf 7181459523))) (node (node (lf 112711552835717) (lf 1026919677798285319) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416589961) (lf 119858310889516) (lf 12416589961) (lf 12416589961)) (node (lf 927851487757353094) (lf 9150611997831264501844) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16175177933) (lf 792710507210866700) (lf 16175177933) (lf 16175177933))) (node (node (lf 7748434236364146507923) (lf 954875280248963148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695672337) (lf 126455917625396) (lf 62125695672337) (lf 62125695672337)) (node (lf 121509793849541) (lf 1103473177566429196) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007221) (lf 882787995705966614) (lf 2007221) (lf 2007221))) (node (node (lf 120407194837147) (lf 131950724382826) (lf 120407194837147) (lf 120407194837147)) (node (lf 7010591510958326464662) (lf 8486529194683838267446) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9002984002601856041108) (lf 134701986218032) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162383) (lf 101166076264484) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074183301) (lf 774704907143184412) (lf 972888582535184458) (lf 11074183301)) (node (lf 55528357404707) (lf 1116978477548781596) (lf 55528357404707) (lf 55528357404707)) (node (lf 14161600707) (lf 1035937872572366920) (lf 14161600707) (lf 14161600707)) (node (lf 125909316706469) (lf 5534689831825006821388) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81605370723245044590002182) (lf 864791193341919286) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 783720904639398026) (lf 9150666019036560490540) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 48933703852101) (lf 15435907174) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927727) (lf 972854491232206860) (lf 7449927727) (lf 7449927727))) (node (node (lf 117110136283283) (lf 981901273039798283) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607917) (lf 1080962874132480052) (lf 132504104607917) (lf 132504104607917)) (node (lf 5302214727) (lf 1103486372243030036) (lf 5302214727) (lf 5302214727)) (node (lf 8121139288) (lf 7305676349792728727578) (lf 8121139288) (lf 8121139288))) (node (node (lf 17594132365324) (lf 774704904928591900) (lf 17594132365324) (lf 17594132365324)) (node (lf 12953526453) (lf 112163071557696) (lf 12953526453) (lf 12953526453)) (node (lf 51683154083914) (lf 1103500669115629636) (lf 51683154083914) (lf 51683154083914)) (node (lf 3195163) (lf 828759099599880230) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548869) (lf 3178801) (lf 101166478917674) (lf 548869)) (node (lf 6375596059) (lf 819740901202378780) (lf 6375596059) (lf 6375596059)) (node (lf 4362592303) (lf 8486484164185122619456) (lf 4362592303) (lf 4362592303)) (node (lf 14832803997) (lf 6051162634893771505672) (lf 14832803997) (lf 14832803997))) (node (node (lf 13490004101) (lf 900814488306286603) (lf 8191246189211708604484) (lf 13490004101)) (node (lf 125905692565637) (lf 819749697295401004) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907571876035) (lf 8486484170782192386124) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805189808295) (lf 6272586616372495335436) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5435957261) (lf 12885426183) (lf 5435957261) (lf 5435957261)) (node (lf 1062944631225090188) (lf 8855301945472603127860) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1663051) (lf 1117018059967381604) (lf 1663051) (lf 1663051)) (node (lf 141303419363505) (lf 909828289731313684) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14563860629) (lf 15436177510) (lf 14563860629) (lf 14563860629)) (node (lf 1482805) (lf 8855337975369133785142) (lf 1482805) (lf 1482805)) (node (lf 7583965201) (lf 1103500666699710496) (lf 7583965201) (lf 7583965201)) (node (lf 7382745150) (lf 1071957877122252832) (lf 7382745150) (lf 7382745150)))) (node (node (node (lf 1204359) (lf 3162443) (lf 1071957878195994672) (lf 1204359)) (node (lf 35736342749213) (lf 112160655638556) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362584096) (lf 8043699260418551283784) (lf 4362584096) (lf 4362584096)) (node (lf 6376071201) (lf 720650712538939400) (lf 6376071201) (lf 6376071201))) (node (node (lf 42333143932933) (lf 864790093561856052) (lf 8781650087062056714310) (lf 42333143932933)) (node (lf 127005875298467) (lf 900814490588217388) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412634141899923931268) (lf 126458065109076) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642313) (lf 738667311682322444) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1812111379) (lf 954873081494143048) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 918833287144243252) (lf 16040468655) (lf 16040468655)) (node (lf 981897982156300426) (lf 1103490769484300296) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007251) (lf 7010456384819777716246) (lf 2007251) (lf 2007251))) (node (node (lf 14564139145) (lf 1117012562409111563) (lf 14564139145) (lf 14564139145)) (node (lf 105015777091763) (lf 9150539923744552026166) (lf 105015777091763) (lf 105015777091763)) (node (lf 46734814781461) (lf 1103503965637296166) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178761) (lf 828753601907441700) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 909834889216999492) (lf 2483134469)) (node (lf 2886000675) (lf 136349911810076) (lf 2886000675) (lf 2886000675)) (node (lf 1153027619828400288) (lf 13422641224) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15369789603) (lf 7969876220142187741192) (lf 15369789603) (lf 15369789603))) (node (node (lf 7527046280383705464964) (lf 1035926879402246196) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101166211170440) (lf 131952938975276) (lf 101166211170440) (lf 101166211170440)) (node (lf 1035941177349128326) (lf 1080980466318524500) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906480301) (lf 101164465848332) (lf 15906480301) (lf 15906480301))) (node (node (lf 46732801122323) (lf 1026932871938015243) (lf 46732801122323) (lf 46732801122323)) (node (lf 91882494649641645491191824) (lf 8412697181293080428596) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 130305886871693) (lf 1103489670241091596) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121147447) (lf 82470352060438) (lf 8121147447) (lf 8121147447))) (node (node (lf 10671579283) (lf 1117024657037197319) (lf 10671579283) (lf 10671579283)) (node (lf 9076653869361651826838) (lf 1035927976967716918) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385289) (lf 134703329247300) (lf 5973385289) (lf 5973385289)) (node (lf 3293455) (lf 8191210142822503530532) (lf 3293455) (lf 3293455)))) (node (node (node (lf 73735) (lf 900805696441352220) (lf 122058139484240) (lf 73735)) (node (lf 10773132750418740527108) (lf 7527082324569524437036) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8338874188302428700867) (lf 1117002666804592712) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099004218327990436) (lf 6124985642184786214924) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1433745) (lf 900819990360948790) (lf 1433745) (lf 1433745)) (node (lf 24741897609229) (lf 7822239241346715402292) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933166948361) (lf 16643981418) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957436235982) (lf 7453178241490100633620) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 12147925125) (lf 1035944471588290644) (lf 12147925125) (lf 12147925125)) (node (lf 16174686353) (lf 7527136373262611120182) (lf 16174686353) (lf 16174686353)) (node (lf 7449731143) (lf 1103500665894404116) (lf 7449731143) (lf 7449731143)) (node (lf 1153058410315284696) (lf 101165405175834) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 86322065875085) (lf 7527082315773431414812) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622837) (lf 918839884214009920) (lf 16711622837) (lf 16711622837)) (node (lf 122610379350219) (lf 134703462809670) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326235) (lf 909828290939273254) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 286731) (lf 3309887) (lf 7453367404769078444074) (lf 286731)) (node (lf 10805829787) (lf 105563585773596) (lf 10805829787) (lf 10805829787)) (node (lf 11732417495893667069982) (lf 8486529200181396406336) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 778331) (lf 828739306377019400) (lf 778331) (lf 778331))) (node (node (lf 1646729) (lf 1026915279751708683) (lf 999906875724660804) (lf 1646729)) (node (lf 56628540203047) (lf 7527136367765052981292) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111747322053) (lf 8486529206778466173004) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108012517094375590) (lf 7453178237092054122508) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 3288604689) (lf 981890277923356679) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 109963242962996) (lf 3288719399) (lf 3288719399)) (node (lf 58829040083011) (lf 1117024657037197418) (lf 58829040083011) (lf 58829040083011)) (node (lf 1153054011731837104) (lf 7969876226739257507860) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12416376969) (lf 16107233392) (lf 12416376969) (lf 12416376969)) (node (lf 3557064724) (lf 8043699250522946633782) (lf 3557064724) (lf 3557064724)) (node (lf 5704933443) (lf 1103478676735262756) (lf 5704933443) (lf 5704933443)) (node (lf 141303889133760) (lf 8191237162221244547104) (lf 141303889133760) (lf 141303889133760)))) (node (node (node (lf 1335435) (lf 3342667) (lf 972874282441506864) (lf 1335435)) (node (lf 10625612834976808796176) (lf 9150503880653881835548) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691389089) (lf 8855355999663247949896) (lf 106115691389089) (lf 106115691389089)) (node (lf 6308954144) (lf 828753600028393480) (lf 6308954144) (lf 6308954144))) (node (node (lf 81000834017446539126980612) (lf 918833285130780679) (lf 999917870841004112) (lf 81000834017446539126980612)) (node (lf 12416508069) (lf 918828889097732140) (lf 12416508069) (lf 12416508069)) (node (lf 1630279) (lf 8412697198885266473044) (lf 1630279) (lf 1630279)) (node (lf 61030076801099) (lf 7231889365801174908940) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 10403094675) (lf 1026930672914726923) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 8043735278220454035508) (lf 12819226791) (lf 12819226791)) (node (lf 44535388921925) (lf 1103503963624030216) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023603) (lf 7969732112650693017622) (lf 2023603) (lf 2023603))) (node (node (lf 972878684649324680) (lf 1080989263955099748) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105015777091735) (lf 12214681654) (lf 105015777091735) (lf 105015777091735)) (node (lf 46734747664404) (lf 1103489672254357546) (lf 46734747664404) (lf 46734747664404)) (node (lf 3293449) (lf 7453250307880231714852) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3187075) (lf 107764488405060) (lf 4630814725)) (node (lf 15235063971) (lf 9150566931048665137180) (lf 15235063971) (lf 15235063971)) (node (lf 5033746499) (lf 8486484168583169130568) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 8191246156226359771144) (lf 1876069) (lf 1876069))) (node (node (lf 253969) (lf 98965375500340) (lf 253969) (lf 253969)) (node (lf 58827026571307) (lf 8855419034664868462636) (lf 58827026571307) (lf 58827026571307)) (node (lf 57729259987013) (lf 126458467762266) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584211051) (lf 7453376395475658784780) (lf 7584211051) (lf 7584211051))) (node (node (lf 46732801122309) (lf 1080976070084001868) (lf 46732801122309) (lf 46732801122309)) (node (lf 132503030849709) (lf 9150566944242804670516) (lf 132503030849709) (lf 132503030849709)) (node (lf 1062970472097464460) (lf 1103503963892465676) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16712130791) (lf 7453205266386399789082) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286173) (lf 6715389547731715719196) (lf 1286173) (lf 1286173)) (node (lf 12416639157) (lf 7822320312737077985344) (lf 12416639157) (lf 12416639157)) (node (lf 136903762026697) (lf 134705074077790) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227925) (lf 891802891542118436) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122439) (lf 10469212171) (lf 118759604682840) (lf 1122439)) (node (lf 15369281699) (lf 8412526040109193527340) (lf 15369281699) (lf 15369281699)) (node (lf 55531042021443) (lf 8412670172889455689804) (lf 55531042021443) (lf 55531042021443)) (node (lf 61029942616135) (lf 7010429357724455305228) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695883) (lf 981884783385329718) (lf 1695883) (lf 1695883)) (node (lf 24741830492172) (lf 8486322028001467220020) (lf 24741830492172) (lf 24741830492172)) (node (lf 57729796874249) (lf 8855464095949909688410) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080995317645164718) (lf 7231844334202947633172) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 117108525670533) (lf 116555346771979) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691421747) (lf 8412580088802280210486) (lf 3691421747) (lf 3691421747)) (node (lf 16040714443) (lf 1103478675795738646) (lf 16040714443) (lf 16040714443)) (node (lf 1153058410180837560) (lf 891797395594592282) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 720662262378037388) (lf 8412526031313100505116) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 2039993) (lf 8043735284817523802176) (lf 2039993) (lf 2039993)) (node (lf 122610245066907) (lf 1103503968053215306) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227941) (lf 101166210678822) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548899) (lf 3227973) (lf 909820588586516522) (lf 548899)) (node (lf 10671579287) (lf 864776897476165660) (lf 10671579287) (lf 10671579287)) (node (lf 106115691372719) (lf 1035933474525855808) (lf 106115691372719) (lf 106115691372719)) (node (lf 6376087631) (lf 7305577260705321746440) (lf 6376087631) (lf 6376087631))) (node (node (lf 352267) (lf 94565113888779) (lf 972885278631592004) (lf 352267)) (node (lf 10847144912193109417990) (lf 8412580083304722071596) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117111478853765) (lf 1035940071595622476) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500755045) (lf 8781343810401557757964) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10805715085) (lf 1035933476472012864) (lf 10805715085) (lf 10805715085)) (node (lf 4228243499) (lf 900818888634728500) (lf 4228243499) (lf 4228243499)) (node (lf 99740291179273090748661770) (lf 1103469878763061256) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974931) (lf 972858889278717972) (lf 974931) (lf 974931))) (node (node (lf 12416458901) (lf 16644104312) (lf 12416458901) (lf 12416458901)) (node (lf 9002839869819446395028) (lf 8855355989767643299894) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12470404363979179180050) (lf 1103500666968145956) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3219847) (lf 999887084515360800) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597603) (lf 3342673) (lf 8781623053369664536624) (lf 1597603)) (node (lf 10805813393) (lf 954848890023739420) (lf 10805813393) (lf 10805813393)) (node (lf 141300197744801) (lf 8412670170690432434248) (lf 141300197744801) (lf 141300197744801)) (node (lf 6913040483) (lf 882806691161735176) (lf 6913040483) (lf 6913040483))) (node (node (lf 112710479126669) (lf 12080701492) (lf 1071978764487606352) (lf 112710479126669)) (node (lf 12416508041) (lf 8412670155297269645356) (lf 12416508041) (lf 12416508041)) (node (lf 12027736546106338197510) (lf 9150566961834990714964) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 60480320782378) (lf 765688909446594572) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 12013723795) (lf 109960223342664) (lf 12013723795) (lf 12013723795)) (node (lf 35737416622125) (lf 8855392017465150701620) (lf 35737416622125) (lf 35737416622125)) (node (lf 43985633099844) (lf 1103464381473275916) (lf 43985633099844) (lf 43985633099844)) (node (lf 1108019663920054450) (lf 972878684648833046) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10404098780955983101962) (lf 1117018059967332363) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 135802102669463) (lf 8486484158687564480566) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307415701) (lf 134701583761450) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244301) (lf 828759099465662500) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 98965106622475) (lf 999907981276201030) (lf 13221568645)) (node (lf 15235113123) (lf 9150611967044938924060) (lf 15235113123) (lf 15235113123)) (node (lf 13624713411) (lf 8486529204579442917448) (lf 13624713411) (lf 13624713411)) (node (lf 57181383442500) (lf 999873890375827464) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 647179) (lf 1080962875944468532) (lf 647179) (lf 647179)) (node (lf 10994736874783047434250) (lf 9150611975841031946284) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 44535120453641) (lf 126459138850916) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449960551) (lf 7969903243938975268876) (lf 7449960551) (lf 7449960551))) (node (node (lf 12147925139) (lf 1117004867103031372) (lf 12147925139) (lf 12147925139)) (node (lf 12953460909) (lf 9150611980239078457396) (lf 12953460909) (lf 12953460909)) (node (lf 5436465227) (lf 1103469879568367636) (lf 5436465227) (lf 5436465227)) (node (lf 2039929) (lf 7453223280784909303834) (lf 2039929) (lf 2039929))) (node (node (lf 18143888187405) (lf 7822194192156302082076) (lf 18143888187405) (lf 18143888187405)) (node (lf 136902151184567) (lf 8486403099391829803072) (lf 136902151184567) (lf 136902151184567)) (node (lf 136354006204616) (lf 1103500668712976446) (lf 136354006204616) (lf 136354006204616)) (node (lf 3277079) (lf 999889283538616356) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1122313) (lf 1080949681804935196) (lf 130854232637544) (lf 1122313)) (node (lf 12148121765) (lf 7084369473998944649260) (lf 12148121765) (lf 12148121765)) (node (lf 55531042086981) (lf 9150539935839179931724) (lf 55531042086981) (lf 55531042086981)) (node (lf 4353927054535982596166) (lf 666609716033650700) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 1433759) (lf 1035927976698888199) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 7379562419573154644020) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502125705) (lf 9150621008329054142554) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129856913457) (lf 7969714097152671875092) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1237015) (lf 1117009264881107028) (lf 1237015) (lf 1237015)) (node (lf 1482931) (lf 9150449851752004452406) (lf 1482931) (lf 1482931)) (node (lf 1071978770998051014) (lf 1103469879971020826) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007277) (lf 6272631663363885400096) (lf 2007277) (lf 2007277))) (node (node (lf 990879889489035404) (lf 9150395794262824747036) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12013887643) (lf 9150539929242110165056) (lf 12013887643) (lf 12013887643)) (node (lf 999920078253867162) (lf 16442523728) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227943) (lf 891803991053746214) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90117) (lf 3195179) (lf 828759099868315690) (lf 90117)) (node (lf 6375612447) (lf 8043600157037493141532) (lf 6375612447) (lf 6375612447)) (node (lf 104465551409306) (lf 131954281152576) (lf 104465551409306) (lf 104465551409306)) (node (lf 14832853197) (lf 1103512765488545886) (lf 14832853197) (lf 14832853197))) (node (node (lf 1188989885118226438) (lf 810742500255236140) (lf 8191327250706466537534) (lf 1188989885118226438)) (node (lf 15369281669) (lf 8043600165833586163756) (lf 15369281669) (lf 15369281669)) (node (lf 97926681115941660810297348) (lf 131955086458956) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805726941383) (lf 828744804203675660) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1140957193) (lf 900825487919087680) (lf 1140957193) (lf 1140957193)) (node (lf 792728653582860428) (lf 8412580087702768582708) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 972888033719779464) (lf 8855473108646722584676) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129789599792) (lf 7453277320681902964756) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 819742003734659206) (lf 15301959780) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12282388627) (lf 8412616117599299239990) (lf 12282388627) (lf 12282388627)) (node (lf 7583965261) (lf 1103478676466827296) (lf 7583965261) (lf 7583965261)) (node (lf 7919747166) (lf 972878685319921696) (lf 7919747166) (lf 7919747166)))) (node (node (node (lf 1335429) (lf 3260743) (lf 972878686393663536) (lf 1335429)) (node (lf 14966841503) (lf 8486403079600620503068) (lf 14966841503) (lf 14966841503)) (node (lf 1581121) (lf 9150666030031676768320) (lf 1581121) (lf 1581121)) (node (lf 14966964382) (lf 675614717875765256) (lf 14966964382) (lf 14966964382))) (node (node (lf 1663115) (lf 819754091852234759) (lf 8191327255104513048646) (lf 1663115)) (node (lf 15503581351) (lf 109962706092076) (lf 15503581351) (lf 15503581351)) (node (lf 125908377182341) (lf 9150666036628746534988) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642341) (lf 828752500785184780) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 792721505079361672) (lf 1116998269764829248) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11879702699) (lf 8043699249423435006004) (lf 11879702699) (lf 11879702699)) (node (lf 120410416439491) (lf 134702523547656) (lf 120410416439491) (lf 120410416439491)) (node (lf 64877763379250) (lf 8781650059574266019860) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 12416458889) (lf 1080983764853276683) (lf 12416458889) (lf 12416458889)) (node (lf 531458844581576742) (lf 8486457137089800208438) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 14698569875) (lf 1103490771497566246) (lf 14698569875) (lf 14698569875)) (node (lf 3293443) (lf 999887085186564128) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3228009) (lf 999903583229689918) (lf 2483101701)) (node (lf 1335331) (lf 126454307012636) (lf 1335331) (lf 1335331)) (node (lf 1153027620231119024) (lf 119860189937736) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7181459491) (lf 1071957875511640072) (lf 7181459491) (lf 7181459491))) (node (node (lf 112711552966797) (lf 1026919680147488820) (lf 112711552966797) (lf 112711552966797)) (node (lf 828759099600830600) (lf 125355869110316) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8486430125394151096454) (lf 1035944469642133588) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177901) (lf 909828289194442764) (lf 16175177901) (lf 16175177901))) (node (node (lf 1220629) (lf 954875280517398604) (lf 1220629) (lf 1220629)) (node (lf 62126769446929) (lf 12080463924) (lf 62126769446929) (lf 62126769446929)) (node (lf 130305886871749) (lf 1103475376589717516) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023543) (lf 891795194960723990) (lf 2023543) (lf 2023543))) (node (node (lf 10537361555) (lf 136347495776263) (lf 10537361555) (lf 10537361555)) (node (lf 9076653869361651925158) (lf 1026920777712959542) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002017000365523092) (lf 1103500667773452336) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211535) (lf 972878685588357156) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221666949) (lf 810733703893778460) (lf 999910180299456586) (lf 13221666949)) (node (lf 55528894275619) (lf 9150666010240467468316) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235342531) (lf 8855473093253559795784) (lf 15235342531) (lf 15235342531)) (node (lf 130307497435301) (lf 5682263784414951669772) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1187979) (lf 900819985864507399) (lf 1187979) (lf 1187979)) (node (lf 1417261) (lf 7084369478396991160372) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 131956831289446) (lf 57729796874309) (lf 57729796874309)) (node (lf 110620845065368920025317422) (lf 972854492306014220) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10537312389) (lf 1026937269984591879) (lf 10537312389) (lf 10537312389)) (node (lf 132503030833297) (lf 1116991671688314932) (lf 132503030833297) (lf 132503030833297)) (node (lf 6375989323) (lf 1103489670777962516) (lf 6375989323) (lf 6375989323)) (node (lf 8121024600) (lf 7453250302382673575962) (lf 8121024600) (lf 8121024600))) (node (node (lf 88521223397525) (lf 9150359765465805717532) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526453) (lf 8043699256020504772672) (lf 12953526453) (lf 12953526453)) (node (lf 51683154083866) (lf 134703328591940) (lf 51683154083866) (lf 51683154083866)) (node (lf 3244315) (lf 855785095410728998) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 155655) (lf 3211569) (lf 999900283755282474) (lf 155655)) (node (lf 4228112407) (lf 8855256896282189807644) (lf 4228112407) (lf 4228112407)) (node (lf 4362592287) (lf 981890278997311552) (lf 4362592287) (lf 4362592287)) (node (lf 14832738461) (lf 6124949611188743929864) (lf 14832738461) (lf 14832738461))) (node (node (lf 1187977) (lf 900814492802809900) (lf 891820485338775620) (lf 1187977)) (node (lf 125906229436549) (lf 8855256905078282829868) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289283) (lf 981896876067078220) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365720846534) (lf 828747003226963980) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 2214731785) (lf 12886007872) (lf 2214731785) (lf 2214731785)) (node (lf 1062946280693858444) (lf 9150449850652492824628) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 50033081294923) (lf 9150666049822886068324) (lf 50033081294923) (lf 50033081294923)) (node (lf 140753663541484) (lf 101165002522644) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10805764233) (lf 1106026) (lf 10805764233) (lf 10805764233)) (node (lf 3557179428) (lf 9150485880549023481910) (lf 3557179428) (lf 3557179428)) (node (lf 101553901283135817486237712) (lf 1103503965234642976) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17249018097) (lf 8191210140623480274976) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1335431) (lf 3195211) (lf 7305766433879904206896) (lf 1335431)) (node (lf 35736342732817) (lf 8412634117704157593628) (lf 35736342732817) (lf 35736342732817)) (node (lf 35738289045536) (lf 8412634141893413404744) (lf 35738289045536) (lf 35738289045536)) (node (lf 6376005665) (lf 720650714149552136) (lf 6376005665) (lf 6376005665))) (node (node (lf 42334217805837) (lf 864790093830291508) (lf 999910174259544138) (lf 42334217805837)) (node (lf 127005875364007) (lf 9150485875051465343020) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670170696942895236) (lf 14227947604) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282160193960349040712) (lf 828753600296828940) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5570207763) (lf 13422878792) (lf 5570207763) (lf 5570207763)) (node (lf 11745452199) (lf 8855355988668131672116) (lf 11745452199) (lf 11745452199)) (node (lf 981896882577490058) (lf 1103492968507588616) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007219) (lf 828750302432985110) (lf 2007219) (lf 2007219))) (node (node (lf 828750302433935496) (lf 1117012563684425818) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 101717107957927) (lf 119858981978166) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972254741) (lf 134701315325990) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211529) (lf 828755800930730020) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3309935) (lf 107764488208452) (lf 4630618117)) (node (lf 11208532131) (lf 8412697168098940895260) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 131954818023496) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 882780300735184904) (lf 15504007363) (lf 15504007363))) (node (node (lf 7527046286980976582794) (lf 1035926879670681652) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101166882275464) (lf 136350985551916) (lf 101166882275464) (lf 101166882275464)) (node (lf 1646665) (lf 1117009263874359380) (lf 1646665) (lf 1646665)) (node (lf 1080994217999302828) (lf 1071957875780075532) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 29139004465157) (lf 112157300195339) (lf 29139004465157) (lf 29139004465157)) (node (lf 11216124835161333678096) (lf 8486484157588052852788) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1062970472097464516) (lf 1103490769752735756) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 974951) (lf 972859989864153110) (lf 974951) (lf 974951))) (node (node (lf 14698143899) (lf 1117024657037197323) (lf 14698143899) (lf 14698143899)) (node (lf 9076653868811560468630) (lf 1080963973644107830) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901717) (lf 134703463465030) (lf 8120901717) (lf 8120901717)) (node (lf 3326223) (lf 7305793448880598712356) (lf 3326223) (lf 3326223)))) (node (node (node (lf 188423) (lf 900805696709787676) (lf 12348883024) (lf 188423)) (node (lf 10773348923200854310916) (lf 7822230229749414133804) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613893) (lf 9150666034429723279432) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 6272559594774731063308) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1695889) (lf 918834388870463542) (lf 1695889) (lf 1695889)) (node (lf 26941055082509) (lf 100067638165556) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729259970569) (lf 136355548954736) (lf 57729259970569) (lf 57729259970569)) (node (lf 131957436235950) (lf 6125039689778361270292) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 14295408773) (lf 1035944471856726100) (lf 14295408773) (lf 14295408773)) (node (lf 132504104607889) (lf 7822284278442500816950) (lf 132504104607889) (lf 132504104607889)) (node (lf 7449862223) (lf 1103503964429336596) (lf 7449862223) (lf 7449862223)) (node (lf 1153058410315284664) (lf 855768596964950042) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506572230797) (lf 7822230220953321111580) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581241) (lf 8855355995265201438784) (lf 1581241) (lf 1581241)) (node (lf 121510733439179) (lf 1103512763877933126) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244321) (lf 101166210482214) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548875) (lf 3350935) (lf 7453376411968333201450) (lf 548875)) (node (lf 10805829783) (lf 8043645193033766928412) (lf 10805829783) (lf 10805829783)) (node (lf 12953575607) (lf 1026926275271098432) (lf 12953575607) (lf 12953575607)) (node (lf 6376087583) (lf 7453115184498247565320) (lf 6376087583) (lf 6376087583))) (node (node (lf 1138699) (lf 1026915282369413164) (lf 107759119499332) (lf 1138699)) (node (lf 10846928735012479320070) (lf 7822284272944942678060) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125907840344261) (lf 1026932872340865100) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108016365720617126) (lf 693631313797922828) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 5436088337) (lf 1026926277217255488) (lf 5436088337) (lf 5436088337)) (node (lf 4228259887) (lf 8043681235024925491252) (lf 4228259887) (lf 4228259887)) (node (lf 58829979623499) (lf 1103458883646619656) (lf 58829979623499) (lf 58829979623499)) (node (lf 140753663541424) (lf 891794095449096212) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 14563860617) (lf 16107044875) (lf 14563860617) (lf 14563860617)) (node (lf 99517816152213) (lf 8412634131997808754742) (lf 99517816152213) (lf 99517816152213)) (node (lf 5704933395) (lf 1103489671851704356) (lf 5704933395) (lf 5704933395)) (node (lf 3162371) (lf 891800692518862880) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3178833) (lf 1071953475720052784) (lf 1597579)) (node (lf 10805829789) (lf 116558702215196) (lf 10805829789) (lf 10805829789)) (node (lf 141300197744825) (lf 9150503904843137646664) (lf 141300197744825) (lf 141300197744825)) (node (lf 6308888608) (lf 747672310303211528) (lf 6308888608) (lf 6308888608))) (node (node (lf 95117487743109) (lf 918833289090400308) (lf 118754235842640) (lf 95117487743109)) (node (lf 11208532105) (lf 9150503889449974857772) (lf 11208532105) (lf 11208532105)) (node (lf 12027628456416746422278) (lf 8486484175180238897236) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61030076604459) (lf 7305676342096147333132) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013707411) (lf 1026930675532202056) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 8412670159695316156468) (lf 16040452263) (lf 16040452263)) (node (lf 44535388921869) (lf 134699302060040) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859795) (lf 828753600967917590) (lf 1859795) (lf 1859795))) (node (node (lf 972878685320429704) (lf 1080989262411497483) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 135802505339063) (lf 131953610063926) (lf 135802505339063) (lf 135802505339063)) (node (lf 48384216432660) (lf 1103490771766001706) (lf 48384216432660) (lf 48384216432660)) (node (lf 3326217) (lf 765702101975515172) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3219847) (lf 1071964475802632260) (lf 9463472261)) (node (lf 11476983971) (lf 8486529180390187106332) (lf 11476983971) (lf 11476983971)) (node (lf 5570617411) (lf 981894677043822664) (lf 5570617411) (lf 5570617411)) (node (lf 57731139264549) (lf 891787499989942280) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 647185) (lf 1080962874132037639) (lf 647185) (lf 647185)) (node (lf 58826892337187) (lf 9150566939844758159404) (lf 58826892337187) (lf 58826892337187)) (node (lf 40136939708425) (lf 14630600794) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211047) (lf 891789697402585100) (lf 7584211047) (lf 7584211047))) (node (node (lf 10182836931262867980292) (lf 1117004865827602439) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953460911) (lf 8486529193584326639668) (lf 12953460911) (lf 12953460911)) (node (lf 8707854107422429315212) (lf 134699570495500) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712130743) (lf 8191075029336124031002) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236565) (lf 7084324429206577840156) (lf 18143888236565) (lf 18143888236565)) (node (lf 136901614297269) (lf 109964048269376) (lf 136901614297269) (lf 136901614297269)) (node (lf 14564368585) (lf 16443179112) (lf 14564368585) (lf 14564368585)) (node (lf 3162391) (lf 891802893152731172) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1237127) (lf 1026906486007955484) (lf 1071975470918910040) (lf 1237127)) (node (lf 99517413499043) (lf 8486313016404165951532) (lf 99517413499043) (lf 99517413499043)) (node (lf 46734412161093) (lf 8486457149184428113996) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616103) (lf 7231790286609372577804) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1302663) (lf 1026920777309929479) (lf 1302663) (lf 1302663)) (node (lf 26391299260428) (lf 819754095341912116) (lf 26391299260428) (lf 26391299260428)) (node (lf 57730333745161) (lf 9150612001129799385178) (lf 57730333745161) (lf 57730333745161)) (node (lf 131407076245678) (lf 7305631310497920057364) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 117110136348821) (lf 1080980467862077524) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557187619) (lf 8486367065097252634678) (lf 3557187619) (lf 3557187619)) (node (lf 14966972615) (lf 134702523662358) (lf 14966972615) (lf 14966972615)) (node (lf 2105589) (lf 909811792493494298) (lf 2105589) (lf 2105589))) (node (node (lf 990879889489084564) (lf 8486313007608072929308) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12819259563) (lf 8412670166292385923136) (lf 12819259563) (lf 12819259563)) (node (lf 122610245001371) (lf 134703731245130) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309861) (lf 1071957877524906022) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 8191264189316566958122) (lf 77978150488493595035746308)) (node (lf 12819095707) (lf 9150449837458353291292) (lf 12819095707) (lf 12819095707)) (node (lf 106115691372703) (lf 8855473088855513284672) (lf 106115691372703) (lf 106115691372703)) (node (lf 14967062734) (lf 666607517010395144) (lf 14967062734) (lf 14967062734))) (node (node (lf 614411) (lf 94567328989228) (lf 909835983359918150) (lf 614411)) (node (lf 88859811120685952352403462) (lf 8486367059599694495788) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907571875973) (lf 8855473095452583051340) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273498697) (lf 828750301761896460) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11879456909) (lf 1035933476740448320) (lf 11879456909) (lf 11879456909)) (node (lf 7449468971) (lf 8855337974269622157364) (lf 7449468971) (lf 7449468971)) (node (lf 99740291233317385788735498) (lf 1103472077786349576) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974899) (lf 999880487445594132) (lf 974899) (lf 974899))) (node (node (lf 14563942549) (lf 16643981323) (lf 14563942549) (lf 14563942549)) (node (lf 1098977826827436180) (lf 9150503894947532996662) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14698586323) (lf 1103503965503078436) (lf 14698586323) (lf 14698586323)) (node (lf 3227907) (lf 87967910199328) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7158066364012550996100) (lf 3342675) (lf 8781650074967428808752) (lf 7158066364012550996100)) (node (lf 12953329821) (lf 8855392004271011168284) (lf 12953329821) (lf 12953329821)) (node (lf 106115288670369) (lf 8486457146985404858440) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181475939) (lf 891813890416492552) (lf 7181475939) (lf 7181475939))) (node (node (lf 112711552868493) (lf 12080021515) (lf 999917871512141912) (lf 112711552868493)) (node (lf 12416589989) (lf 8486457131592242069548) (lf 12416589989) (lf 12416589989)) (node (lf 127007083520195) (lf 8486529211176512684116) (lf 127007083520195) (lf 127007083520195)) (node (lf 58830449360938) (lf 828759097855049740) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 14161207443) (lf 109960491778120) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446959) (lf 9150539922645040398388) (lf 62126769446959) (lf 62126769446959)) (node (lf 43985633099788) (lf 1103466580496564236) (lf 43985633099788) (lf 43985633099788)) (node (lf 2040053) (lf 999900282413105174) (lf 2040053) (lf 2040053))) (node (node (lf 85232590831888008332066826) (lf 126453166194790) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015642841239) (lf 981884781439172662) (lf 105015642841239) (lf 105015642841239)) (node (lf 121510330671253) (lf 134702523875376) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260685) (lf 7969786163542802956324) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10000375941) (lf 116557292929035) (lf 108864000032838) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 1035913683316555804) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161584323) (lf 1026930673317609544) (lf 14161584323) (lf 14161584323)) (node (lf 57181383442468) (lf 74773770665992) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 385055) (lf 1116991671687872519) (lf 385055) (lf 385055)) (node (lf 11745468587) (lf 9150620983040286703660) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745223) (lf 15301689444) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449960527) (lf 8191264172823892541452) (lf 7449960527) (lf 7449960527))) (node (node (lf 14295408787) (lf 14228185172) (lf 14295408787) (lf 14295408787)) (node (lf 11879686289) (lf 1035926877456089140) (lf 11879686289) (lf 11879686289)) (node (lf 5436465223) (lf 1103472078591655956) (lf 5436465223) (lf 5436465223)) (node (lf 66528440295513) (lf 7969732114849716273178) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 17594132414484) (lf 94568469331996) (lf 17594132414484) (lf 17594132414484)) (node (lf 1515703) (lf 900825485704495168) (lf 1515703) (lf 1515703)) (node (lf 1794139) (lf 1103503967247908926) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 8191327236412815376420) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1188959098322862084) (lf 1116978478555529244) (lf 882809985938522174) (lf 1188959098322862084)) (node (lf 11611185285) (lf 7379517379178834346028) (lf 11611185285) (lf 11611185285)) (node (lf 55530505150469) (lf 119860458373196) (lf 55530505150469) (lf 55530505150469)) (node (lf 4353927054535982596134) (lf 7969660049559096819724) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 1695903) (lf 1080963973643681803) (lf 1695903) (lf 1695903)) (node (lf 130303739125901) (lf 7527136372163099492404) (lf 130303739125901) (lf 130303739125901)) (node (lf 119310502109321) (lf 1080983764853407834) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856716849) (lf 8191075026037589147668) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10256632915856606773254) (lf 1117009263874179083) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12148170915) (lf 7527172402059630149686) (lf 12148170915) (lf 12148170915)) (node (lf 5436465229) (lf 1103492969715548186) (lf 5436465229) (lf 5436465229)) (node (lf 2007261) (lf 828753601639006240) (lf 2007261) (lf 2007261))) (node (node (lf 1302559) (lf 7379517370382741323804) (lf 1302559) (lf 1302559)) (node (lf 12752142506) (lf 119859653066816) (lf 12752142506) (lf 12752142506)) (node (lf 999920078253801626) (lf 134706147213392) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260711) (lf 8191246172719034187814) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 155653) (lf 3244331) (lf 7305703380186586021930) (lf 155653)) (node (lf 2080595991) (lf 8412535038512355262492) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 136352327729216) (lf 1564735) (lf 1564735)) (node (lf 14832853149) (lf 134706147213416) (lf 14832853149) (lf 14832853149))) (node (node (lf 1122437) (lf 864785690750451723) (lf 891820483728162884) (lf 1122437)) (node (lf 99517413499013) (lf 8412535047308448284716) (lf 99517413499013) (lf 99517413499013)) (node (lf 112713432342723) (lf 136353133035596) (lf 112713432342723) (lf 112713432342723)) (node (lf 135805726941351) (lf 7969669056758351577100) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 2214731789) (lf 918839886428602432) (lf 2214731789) (lf 2214731789)) (node (lf 1062946280693907620) (lf 8486367063997741006900) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 118760746303624) (lf 9150621013826612281444) (lf 118760746303624) (lf 118760746303624)) (node (lf 62129386946608) (lf 7969786154746709934100) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 10805764245) (lf 15436144742) (lf 10805764245) (lf 10805764245)) (node (lf 1466531) (lf 8486403093894271664182) (lf 1466531) (lf 1466531)) (node (lf 5436448785) (lf 134702523744288) (lf 5436448785) (lf 5436448785)) (node (lf 7919747134) (lf 999900283084193824) (lf 7919747134) (lf 7919747134)))) (node (node (node (lf 1597573) (lf 3293511) (lf 999900284157935664) (lf 1597573)) (node (lf 8191210140627843104918) (lf 900805694495195164) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356162593) (lf 7822338331533634011208) (lf 35738356162593) (lf 35738356162593)) (node (lf 122610177917086) (lf 6272586614173472079880) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 1155085) (lf 819754091852234763) (lf 972886378143219782) (lf 1155085)) (node (lf 15503646887) (lf 8043681230626878980140) (lf 15503646887) (lf 15503646887)) (node (lf 8412670172896167502018) (lf 119860995244116) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129454227529) (lf 7453223273088327909388) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1204243) (lf 918844284475113544) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 8412634130898297126964) (lf 11879702695) (lf 11879702695)) (node (lf 8043708269824413548682) (lf 1103486371437723656) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023669) (lf 5903651740395191353366) (lf 2023669) (lf 2023669))) (node (node (lf 14563942537) (lf 1117012562409111559) (lf 14563942537) (lf 14563942537)) (node (lf 531458844581576726) (lf 954863183674900534) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 981901281160872082) (lf 134701315129382) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3318163) (lf 8781650066171335786528) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 3309929) (lf 1071961177267748926) (lf 4630585349)) (node (lf 2617548835) (lf 10469851164) (lf 2617548835) (lf 2617548835)) (node (lf 1153027620231119008) (lf 125357748158536) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15504023779) (lf 7305793433487435923464) (lf 15504023779) (lf 15504023779))) (node (node (lf 6346382602072256233604) (lf 1026919677798285323) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101166882275492) (lf 126455380754476) (lf 101166882275492) (lf 101166882275492)) (node (lf 1035937878814244998) (lf 8855473099850629562452) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676941) (lf 101164465651724) (lf 15906676941) (lf 15906676941))) (node (node (lf 29139004465171) (lf 13691347020) (lf 29139004465171) (lf 29139004465171)) (node (lf 11215908654132681342992) (lf 131953475846196) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 112713566560397) (lf 1103478675124649996) (lf 112713566560397) (lf 112713566560397)) (node (lf 991351) (lf 891795196571336726) (lf 991351) (lf 991351))) (node (node (lf 120407060603027) (lf 136348502524010) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651925142) (lf 8855464076158700388406) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834291348) (lf 134701986414640) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3244303) (lf 101166076461092) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221798021) (lf 810733704162213916) (lf 111063023288394) (lf 13221798021)) (node (lf 55528894341157) (lf 6715425585324827770924) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161633475) (lf 9150620998433449492552) (lf 14161633475) (lf 14161633475)) (node (lf 1099008066820260036) (lf 5903624713299868942348) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1187975) (lf 900819990092513334) (lf 1187975) (lf 1187975)) (node (lf 26941055131685) (lf 7379517383576880857140) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120437257) (lf 136354877866086) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192058063) (lf 8781623033578455236620) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12147990677) (lf 1026937272333533268) (lf 12147990677) (lf 12147990677)) (node (lf 12953460881) (lf 9150666023434607001652) (lf 12953460881) (lf 12953460881)) (node (lf 7449731147) (lf 1103490770289606676) (lf 7449731147) (lf 7449731147)) (node (lf 141303956299993) (lf 765696604417376282) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 88521223397517) (lf 6715425576528734748700) (lf 88521223397517) (lf 88521223397517)) (node (lf 1515701) (lf 8412634137495366893632) (lf 1515701) (lf 1515701)) (node (lf 51683154018330) (lf 134703462613062) (lf 51683154018330) (lf 51683154018330)) (node (lf 3277083) (lf 882806693175001126) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548871) (lf 3244337) (lf 101166479114282) (lf 548871)) (node (lf 6375596055) (lf 9150404801462079504412) (lf 6375596055) (lf 6375596055)) (node (lf 4228309039) (lf 8855419045659984740416) (lf 4228309039) (lf 4228309039)) (node (lf 995415378645057692) (lf 6272523563778688778248) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 13490069641) (lf 954857684640038923) (lf 7969903274725300846660) (lf 13490069641)) (node (lf 8412526040113556504708) (lf 9150404810258172526636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311491) (lf 8855419052257054507084) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108016365720846502) (lf 7231817308207136849932) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 3288473609) (lf 12885426187) (lf 3288473609) (lf 3288473609)) (node (lf 1433647) (lf 7527172400960118521908) (lf 1433647) (lf 1433647)) (node (lf 58829174317131) (lf 1117019159479009382) (lf 58829174317131) (lf 58829174317131)) (node (lf 1153054011731837104) (lf 999900282278887444) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12416458903) (lf 868363) (lf 12416458903) (lf 12416458903)) (node (lf 3557179412) (lf 7822338321638029361206) (lf 3557179412) (lf 3557179412)) (node (lf 1728595) (lf 134700912672800) (lf 1728595) (lf 1728595)) (node (lf 17249018049) (lf 882793493264105504) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597575) (lf 3244363) (lf 882802289357127728) (lf 1597575)) (node (lf 4362346525) (lf 8486421093999130017820) (lf 4362346525) (lf 4362346525)) (node (lf 4362469408) (lf 8486421118188385828936) (lf 4362469408) (lf 4362469408)) (node (lf 5973352481) (lf 6272631650169745866760) (lf 5973352481) (lf 5973352481))) (node (node (lf 80999653353768227677749252) (lf 900818890580885556) (lf 972888577166475338) (lf 80999653353768227677749252)) (node (lf 8486322024707295297670) (lf 112161729380396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172895966150788) (lf 131955623329876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13282196222757368004680) (lf 7453232280287582666764) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1812127763) (lf 13422911560) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 9150503893848021368884) (lf 12819226795) (lf 12819226795)) (node (lf 981897982089117834) (lf 134699301863432) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023651) (lf 7010483406417541988374) (lf 2023651) (lf 2023651))) (node (node (lf 972865490509791368) (lf 1035953267949748324) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 101717107957911) (lf 125356540198966) (lf 101717107957911) (lf 101717107957911)) (node (lf 48384216547396) (lf 1103512761730449446) (lf 48384216547396) (lf 48384216547396)) (node (lf 3227913) (lf 7010528450110397169700) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483200005) (lf 3342703) (lf 972885284000301124) (lf 2483200005)) (node (lf 11476967587) (lf 981870487788011548) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 136352864600136) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 891787498379329544) (lf 15504007331) (lf 15504007331))) (node (node (lf 7527046286980775231620) (lf 98965107064884) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101166882259080) (lf 8486484153190006341676) (lf 101166882259080) (lf 101166882259080)) (node (lf 44535120453701) (lf 9150666041026793046100) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 7453340366678639755276) (lf 1957999) (lf 1957999))) (node (node (lf 46731190509573) (lf 112159515033676) (lf 46731190509573) (lf 46731190509573)) (node (lf 11879702701) (lf 981883681927544884) (lf 11879702701) (lf 11879702701)) (node (lf 990904631520952460) (lf 134699570298892) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974903) (lf 828750302701420570) (lf 974903) (lf 974903))) (node (node (lf 14698111123) (lf 1117024658312331376) (lf 14698111123) (lf 14698111123)) (node (lf 106115288719541) (lf 1116992771199942710) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526426865737) (lf 16443179088) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178773) (lf 882795692287361060) (lf 3178773) (lf 3178773)))) (node (node (node (lf 319495) (lf 918820095219302428) (lf 130854232637520) (lf 319495)) (node (lf 11611185315) (lf 98967589650476) (lf 11611185315) (lf 11611185315)) (node (lf 46734412128323) (lf 116561923440716) (lf 46734412128323) (lf 46734412128323)) (node (lf 1099008066820014244) (lf 6493920523659648335884) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1302667) (lf 954863182198259719) (lf 1302667) (lf 1302667)) (node (lf 26391299309604) (lf 8043600170231632674868) (lf 26391299309604) (lf 26391299309604)) (node (lf 57730333810761) (lf 8486529214475047567450) (lf 57730333810761) (lf 57730333810761)) (node (lf 1080995317645164718) (lf 6493974571253223391252) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 14295670933) (lf 116555346771975) (lf 14295670933) (lf 14295670933)) (node (lf 8855301943827497320592) (lf 105565330604086) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 13893198023) (lf 134700107366420) (lf 13893198023) (lf 13893198023)) (node (lf 9445854497302812229816) (lf 7969876230037792391194) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 88521223348365) (lf 98966515908636) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711688377) (lf 9150503900445091135552) (lf 16711688377) (lf 16711688377)) (node (lf 121510733373595) (lf 134703731048522) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277089) (lf 972878685722574886) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286739) (lf 3178821) (lf 891806190077001770) (lf 286739)) (node (lf 12819112095) (lf 8412580074508629049372) (lf 12819112095) (lf 12819112095)) (node (lf 12953575599) (lf 8855464081656258527296) (lf 12953575599) (lf 12953575599)) (node (lf 778319) (lf 630578719991365640) (lf 778319) (lf 778319))) (node (node (lf 106507) (lf 1035922479140667399) (lf 1071964470836330564) (lf 106507)) (node (lf 10847144907794593103878) (lf 105564659515436) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713432342661) (lf 8855464088253328293964) (lf 112713432342661) (lf 112713432342661)) (node (lf 9076870067985174806694) (lf 7969687071156861091852) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436219409) (lf 1026926274868150283) (lf 5436219409) (lf 5436219409)) (node (lf 7449485359) (lf 8412616116499787612212) (lf 7449485359) (lf 7449485359)) (node (lf 58829979607107) (lf 1103463281693196296) (lf 58829979607107) (lf 58829979607107)) (node (lf 140753663525040) (lf 891794097059708948) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 14564139159) (lf 16107266160) (lf 14564139159) (lf 14564139159)) (node (lf 1098979476296319140) (lf 8486421108292781178934) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6107586627) (lf 1103490771363348516) (lf 6107586627) (lf 6107586627)) (node (lf 3187075) (lf 8191246169420499304480) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3211601) (lf 8191327243009885143088) (lf 1335443)) (node (lf 106113677910173) (lf 8412670146501176623132) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691323553) (lf 116561655005256) (lf 106115691323553) (lf 106115691323553)) (node (lf 5906235424) (lf 6494019600652427411464) (lf 5906235424) (lf 5906235424))) (node (node (lf 112709673787525) (lf 918833289358835764) (lf 1071975465952673872) (lf 112709673787525)) (node (lf 12416589991) (lf 116559775957036) (lf 12416589991) (lf 12416589991)) (node (lf 98531217785703672605851654) (lf 981901274113589332) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 60480320979018) (lf 7453250294686092181516) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 14161191059) (lf 1035937874518523976) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 8486457135990288580660) (lf 16040583343) (lf 16040583343)) (node (lf 42336231399437) (lf 1103512759717183496) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 909828289865531414) (lf 1859763) (lf 1859763))) (node (node (lf 972878685320413320) (lf 1080989264223535204) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 101717107859607) (lf 136351656640566) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311307530437) (lf 134701583564842) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178765) (lf 8191120070829955956772) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000343173) (lf 85770966892555) (lf 108863999836230) (lf 10000343173)) (node (lf 12013854883) (lf 1026906484061798428) (lf 12013854883) (lf 12013854883)) (node (lf 3615931174303144902723) (lf 8855419050058031251528) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 55531981545509) (lf 909801896888844296) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 253963) (lf 1080962875676033076) (lf 253963) (lf 253963)) (node (lf 10994466657705893576714) (lf 8486529189186280128556) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 48933703852103) (lf 131956025983066) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584211023) (lf 891789699013197836) (lf 7584211023) (lf 7584211023))) (node (node (lf 10182981046450943836164) (lf 1117004866834595916) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16174686383) (lf 1026919678201331764) (lf 16174686383) (lf 16174686383)) (node (lf 1062970472097415308) (lf 1103512759985618956) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16577781943) (lf 6272631660065350516762) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888236557) (lf 7379472334386467536924) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526455) (lf 8043681241621995257920) (lf 12953526455) (lf 12953526455)) (node (lf 16711885013) (lf 134706147819630) (lf 16711885013) (lf 16711885013)) (node (lf 3211543) (lf 7969903257133114802212) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1368199) (lf 1035913685531148316) (lf 122058139566174) (lf 1368199)) (node (lf 125905692565667) (lf 810742498040643628) (lf 125905692565667) (lf 125905692565667)) (node (lf 55530505183301) (lf 954875278302806092) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273252903) (lf 7305577262904345001996) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1433735) (lf 1026920777309929483) (lf 1433735) (lf 1433735)) (node (lf 97318390292645) (lf 8855256909476329340980) (lf 97318390292645) (lf 97318390292645)) (node (lf 119310502125765) (lf 1035947768177016922) (lf 119310502125765) (lf 119310502125765)) (node (lf 1974385) (lf 7453205263087864905748) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283269) (lf 1080980468130512980) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557187603) (lf 864791191127326774) (lf 3557187603) (lf 3557187603)) (node (lf 16040714439) (lf 1103500666028621846) (lf 16040714439) (lf 16040714439)) (node (lf 2105581) (lf 972862187813601306) (lf 2105581) (lf 2105581))) (node (node (lf 990879889489084556) (lf 810733701947621404) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12819259547) (lf 8486457142587358347328) (lf 12819259547) (lf 12819259547)) (node (lf 120410684874907) (lf 134704670638160) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162407) (lf 882796791798988838) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 909820590197129258) (lf 1106053)) (node (lf 14966579355) (lf 7822320292945868685340) (lf 14966579355) (lf 14966579355)) (node (lf 12819292335) (lf 9150620994035402981440) (lf 12819292335) (lf 12819292335)) (node (lf 122610177917086) (lf 666607518621007880) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 1155211) (lf 1080958476085461003) (lf 972886377069412422) (lf 1155211)) (node (lf 12282290339) (lf 864785693569187884) (lf 12282290339) (lf 12282290339)) (node (lf 125908377247941) (lf 9150621000632472748108) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642343) (lf 7453205258689818394636) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10805715081) (lf 105562176831552) (lf 10805715081) (lf 10805715081)) (node (lf 4228243495) (lf 9150485879449511854132) (lf 4228243495) (lf 4228243495)) (node (lf 113813212455107) (lf 1103473177297993736) (lf 113813212455107) (lf 113813212455107)) (node (lf 811091) (lf 81370840432660) (lf 811091) (lf 811091))) (node (node (lf 12416360585) (lf 16644137080) (lf 12416360585) (lf 12416360585)) (node (lf 1098979476296204436) (lf 116560447045686) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14295916739) (lf 134701181108260) (lf 14295916739) (lf 14295916739)) (node (lf 3252619) (lf 1071944679627030560) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1089541) (lf 3318163) (lf 882809992917844030) (lf 1089541)) (node (lf 106113677893777) (lf 9150539909450900865052) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197695665) (lf 954873079279550536) (lf 141300197695665) (lf 141300197695665)) (node (lf 6778806339) (lf 101164197216264) (lf 6778806339) (lf 6778806339))) (node (node (lf 95118293049477) (lf 12080734260) (lf 1071975465952804952) (lf 95118293049477)) (node (lf 11879620745) (lf 954857686116761644) (lf 11879620745) (lf 11879620745)) (node (lf 127007486189767) (lf 1026937270387376212) (lf 127007486189767) (lf 127007486189767)) (node (lf 495454789460115498) (lf 7453277316283856453644) (lf 495454789460115498) (lf 495454789460115498))) (node (node (lf 12013756563) (lf 1080973871060746312) (lf 12013756563) (lf 12013756563)) (node (lf 35737416605713) (lf 119858847760436) (lf 35737416605713) (lf 35737416605713)) (node (lf 42336164282380) (lf 1103469879031496716) (lf 42336164282380) (lf 42336164282380)) (node (lf 2007269) (lf 101165136936982) (lf 2007269) (lf 2007269))) (node (node (lf 10404368998033136959498) (lf 1080990363735162982) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105015642742935) (lf 8855419040162426601526) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406084) (lf 1103490772168654896) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293453) (lf 792723701350400036) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074117765) (lf 125353386082315) (lf 1071965575314260038) (lf 11074117765)) (node (lf 1351717) (lf 9150620974244193681436) (lf 1351717) (lf 1351717)) (node (lf 15235326147) (lf 8855464086054305038408) (lf 15235326147) (lf 15235326147)) (node (lf 55531914428452) (lf 972852293282758664) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 647199) (lf 1116991672695062580) (lf 647199) (lf 647199)) (node (lf 11611234467) (lf 1080958476085968940) (lf 11611234467) (lf 11611234467)) (node (lf 48933166964745) (lf 131956697071716) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449960495) (lf 909804097522712588) (lf 7449960495) (lf 7449960495))) (node (node (lf 99516339626131) (lf 14227767307) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174686381) (lf 8855473082258443518004) (lf 16174686381) (lf 16174686381)) (node (lf 6376005711) (lf 1103473178103300116) (lf 6376005711) (lf 6376005711)) (node (lf 66528373178456) (lf 828753601236353050) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 17594132414476) (lf 8412490002516081475612) (lf 17594132414476) (lf 17594132414476)) (node (lf 16711622839) (lf 9150485886046581620800) (lf 16711622839) (lf 16711622839)) (node (lf 52232909840411) (lf 1103490773510832196) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 8781623046772594769956) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9740205138888510980100) (lf 1116978477548142603) (lf 7453376422963449479230) (lf 9740205138888510980100)) (node (lf 15369347237) (lf 7527091331768779194412) (lf 15369347237) (lf 15369347237)) (node (lf 55531042021381) (lf 125358016593996) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407143526599) (lf 8191020978444014092300) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695919) (lf 1116992771199516679) (lf 1695919) (lf 1695919)) (node (lf 97318390243469) (lf 7822284277342989189172) (lf 97318390243469) (lf 97318390243469)) (node (lf 118760746303684) (lf 1117012562409242714) (lf 118760746303684) (lf 118760746303684)) (node (lf 62129454063665) (lf 7969732111551181389844) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1252017190627065862) (lf 14630838362) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12148170899) (lf 7822320307239519846454) (lf 12148170899) (lf 12148170899)) (node (lf 5436465225) (lf 1103500666297057306) (lf 5436465225) (lf 5436465225)) (node (lf 1941725) (lf 7453250305681208459296) (lf 1941725) (lf 1941725))) (node (node (lf 2214846491) (lf 7527091322972686172188) (lf 2214846491) (lf 2214846491)) (node (lf 12752142490) (lf 125357211287616) (lf 12752142490) (lf 12752142490)) (node (lf 990912328639266970) (lf 1103503968992739416) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3309863) (lf 891803992664358950) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 792726999885283370) (lf 286725)) (node (lf 4228112411) (lf 8486322014807327686684) (lf 4228112411) (lf 4228112411)) (node (lf 4362592311) (lf 8412697187890150195264) (lf 4362592311) (lf 4362592311)) (node (lf 14832804045) (lf 5460866824533992112136) (lf 14832804045) (lf 14832804045))) (node (node (lf 13490004101) (lf 864785695783780396) (lf 7969885260326791331908) (lf 13490004101)) (node (lf 125906229502117) (lf 8486322023603420708908) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111478853827) (lf 8412697194487219961932) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407143297191) (lf 6125012663782550487052) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3288473613) (lf 954868683179196480) (lf 3288473613) (lf 3288473613)) (node (lf 1062946280693907596) (lf 864790091615698996) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 118760746287240) (lf 1080989262411546724) (lf 118760746287240) (lf 118760746287240)) (node (lf 132507192107185) (lf 8781442893991406600212) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10134659209) (lf 15435874315) (lf 10134659209) (lf 10134659209)) (node (lf 1466515) (lf 900819988146356278) (lf 1466515) (lf 1466515)) (node (lf 7583965257) (lf 134700912476192) (lf 7583965257) (lf 7583965257)) (node (lf 7919616062) (lf 101165808025632) (lf 7919616062) (lf 7919616062)))) (node (node (node (lf 1138823) (lf 3342663) (lf 101166881767472) (lf 1138823)) (node (lf 1318945) (lf 9150485866255372320796) (lf 1318945) (lf 1318945)) (node (lf 4362584112) (lf 112163608428616) (lf 4362584112) (lf 4362584112)) (node (lf 6376071249) (lf 7305631303900850290696) (lf 6376071249) (lf 6376071249))) (node (node (lf 42334217707533) (lf 864790088797028359) (lf 999907975907491910) (lf 42334217707533)) (node (lf 127005338427555) (lf 8486403088396713525292) (lf 127005338427555) (lf 127005338427555)) (node (lf 7822338331541218279556) (lf 125358553464916) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500738633) (lf 8191093036038052151308) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1543675923) (lf 954873081225707592) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 8486421107193269551156) (lf 12819243183) (lf 12819243183)) (node (lf 927853687049044106) (lf 1103489669972656136) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007267) (lf 828747003898052630) (lf 2007267) (lf 2007267))) (node (node (lf 14564139169) (lf 1117012563415990362) (lf 14564139169) (lf 14564139169)) (node (lf 531454995955236886) (lf 8855392018564662329398) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 1744981) (lf 1103500667102363686) (lf 1744981) (lf 1744981)) (node (lf 3326211) (lf 1071944679627227168) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3342697) (lf 891820490707484740) (lf 1409392645)) (node (lf 2885984291) (lf 131951865233436) (lf 2885984291) (lf 2885984291)) (node (lf 1153027620231053472) (lf 126457259802696) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15369789635) (lf 882780299124572168) (lf 15369789635) (lf 15369789635))) (node (node (lf 7526974222789667537028) (lf 1026919680415924276) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 96768164659336) (lf 11543593004) (lf 96768164659336) (lf 96768164659336)) (node (lf 1035941177416278150) (lf 9150621005030519259220) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15906676909) (lf 999900281742016524) (lf 15906676909) (lf 15906676909))) (node (node (lf 46731190509587) (lf 981896874993221643) (lf 46731190509587) (lf 46731190509587)) (node (lf 11216124826914795126800) (lf 136351522422836) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121509793849485) (lf 1103486371706159116) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121147495) (lf 972859988790345750) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698127515) (lf 136347495776267) (lf 14698127515) (lf 14698127515)) (node (lf 9076626847213796245654) (lf 9150611981338590085174) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 1103512762401538096) (lf 1777753) (lf 1777753)) (node (lf 3260687) (lf 1071957877390688292) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1105927) (lf 819740903148535836) (lf 118759604551760) (lf 1105927)) (node (lf 55528894275589) (lf 7084360466799689891884) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235375299) (lf 1080973869248757832) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820260004) (lf 6051198665889813790732) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1302673) (lf 900819985864507403) (lf 1302673) (lf 1302673)) (node (lf 26941055131661) (lf 7527091336166825705524) (lf 26941055131661) (lf 26941055131661)) (node (lf 57730333745221) (lf 16107044970) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507192058031) (lf 828747003763834900) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14295474325) (lf 1026937269984591883) (lf 14295474325) (lf 14295474325)) (node (lf 16174817457) (lf 7379562420672666271798) (lf 16174817457) (lf 16174817457)) (node (lf 6375989319) (lf 134700107169812) (lf 6375989319) (lf 6375989319)) (node (lf 141303956054201) (lf 882806692369694746) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 121506840682651) (lf 7379508363183486566428) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622837) (lf 8486421113790339317824) (lf 16711622837) (lf 16711622837)) (node (lf 50033282596890) (lf 1103503967784779846) (lf 50033282596890) (lf 50033282596890)) (node (lf 3293467) (lf 891813892429758502) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 155659) (lf 3309873) (lf 1071957877793341482) (lf 155659)) (node (lf 6375858207) (lf 7822284264148849655836) (lf 6375858207) (lf 6375858207)) (node (lf 4228309023) (lf 9150566950839874437184) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 6493884492663606050824) (lf 1826911) (lf 1826911))) (node (node (lf 13490069641) (lf 954857688331354156) (lf 972885277557784644) (lf 13490069641)) (node (lf 1368103) (lf 7379562415175108132908) (lf 1368103) (lf 1368103)) (node (lf 125908377182403) (lf 9150566957436944203852) (lf 125908377182403) (lf 125908377182403)) (node (lf 1071983720075411622) (lf 7305604284502109274124) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5435957257) (lf 12886040640) (lf 5435957257) (lf 5435957257)) (node (lf 3288719403) (lf 7822320306140008218676) (lf 3288719403) (lf 3288719403)) (node (lf 50032947060803) (lf 9150666050922397696102) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507124990128) (lf 1071957876316946452) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14563942551) (lf 1138794) (lf 14563942551) (lf 14563942551)) (node (lf 29140413874196) (lf 112162400469046) (lf 29140413874196) (lf 29140413874196)) (node (lf 6107603027) (lf 1103475378200330276) (lf 6107603027) (lf 6107603027)) (node (lf 17248952513) (lf 7969876233336327274528) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1204363) (lf 3260747) (lf 891809488611885104) (lf 1204363)) (node (lf 4362346513) (lf 918820093004709916) (lf 4362346513) (lf 4362346513)) (node (lf 106115691389105) (lf 918844282260521032) (lf 106115691389105) (lf 106115691389105)) (node (lf 6308954192) (lf 6493992579054663139336) (lf 6308954192) (lf 6308954192))) (node (node (lf 81000833945388945089052676) (lf 900818890849321012) (lf 8781650089261079969866) (lf 81000833945388945089052676)) (node (lf 11879637157) (lf 8486421102795223040044) (lf 11879637157) (lf 11879637157)) (node (lf 8412670172896167501956) (lf 136353669906516) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13282196226605860044872) (lf 828755799320117260) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 10134659219) (lf 1026930675263766600) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 116560312827956) (lf 16040452267) (lf 16040452267)) (node (lf 1679437) (lf 1103500665089097736) (lf 1679437) (lf 1679437)) (node (lf 2023635) (lf 8191075027137100775446) (lf 2023635) (lf 2023635))) (node (node (lf 972878685320429716) (lf 125351439925259) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 105015777091751) (lf 126456051843126) (lf 105015777091751) (lf 105015777091751)) (node (lf 48384216547348) (lf 1103478677137915946) (lf 48384216547348) (lf 48384216547348)) (node (lf 3260681) (lf 7231889378995314442276) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 999906881764573252) (lf 4630683653)) (node (lf 12013838499) (lf 8855419025868775440412) (lf 12013838499) (lf 12013838499)) (node (lf 5033730115) (lf 8412697192288196706376) (lf 5033730115) (lf 5033730115)) (node (lf 1035953273856082082) (lf 7969885227341442498568) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 139275) (lf 98963160465419) (lf 139275) (lf 139275)) (node (lf 1400875) (lf 981879283881033772) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 125358956118106) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856929895) (lf 7453367388276404027404) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 46732801187861) (lf 1080976068271767563) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783085) (lf 8855419039062914973748) (lf 106114751783085) (lf 106114751783085)) (node (lf 1062962225558880396) (lf 1103500665357533196) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986798647) (lf 7010483408616565243930) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043492070650799079562) (lf 6641602571436743295004) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12416639157) (lf 9150666024534118629430) (lf 12416639157) (lf 12416639157)) (node (lf 8120901705) (lf 134704671424600) (lf 8120901705) (lf 8120901705)) (node (lf 3195157) (lf 8781532974780047196196) (lf 3195157) (lf 3195157)))) (node (node (node (lf 581639) (lf 954848891969896476) (lf 999917876880851032) (lf 581639)) (node (lf 12148056227) (lf 8043591158634331406380) (lf 12148056227) (lf 12148056227)) (node (lf 55530505150531) (lf 8043735291414593568844) (lf 55530505150531) (lf 55530505150531)) (node (lf 1892455) (lf 828743704692031500) (lf 1892455) (lf 1892455))) (node (node (lf 1433739) (lf 954863182198259723) (lf 1433739) (lf 1433739)) (node (lf 26391299309580) (lf 8412535051706494795828) (lf 26391299309580) (lf 26391299309580)) (node (lf 48933703852041) (lf 1026940568922259546) (lf 48933703852041) (lf 48933703852041)) (node (lf 131957436039342) (lf 828750302298767380) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 99516339626117) (lf 116557293109332) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466419) (lf 8043645207327418089526) (lf 1466419) (lf 1466419)) (node (lf 14966972619) (lf 1103512760522489876) (lf 14966972619) (lf 14966972619)) (node (lf 1121531563521802424) (lf 891797393983979546) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 121506840682637) (lf 8043591149838238384156) (lf 121506840682637) (lf 121506840682637)) (node (lf 16711688377) (lf 116561118134336) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066955) (lf 1103500669518282826) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195173) (lf 999900283486847014) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548883) (lf 3195205) (lf 891806191687614506) (lf 548883)) (node (lf 14966595743) (lf 8486367050803601473564) (lf 14966595743) (lf 14966595743)) (node (lf 12953575583) (lf 9150611986836148224064) (lf 12953575583) (lf 12953575583)) (node (lf 778271) (lf 630578721601978376) (lf 778271) (lf 778271))) (node (node (lf 221195) (lf 1035922481624170540) (lf 8191327254005001420868) (lf 221195)) (node (lf 10847144912192639614982) (lf 8043645201829859950636) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125908377215173) (lf 9150611993433217990732) (lf 125908377215173) (lf 125908377215173)) (node (lf 62129454243941) (lf 693631315408535564) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9731940489) (lf 1026926277485690944) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 8486403092794760036404) (lf 3154468903) (lf 3154468903)) (node (lf 99739700883462732043010058) (lf 1103464381204840456) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974947) (lf 909808493958610964) (lf 974947) (lf 974947))) (node (node (lf 10805747849) (lf 16643981319) (lf 10805747849) (lf 10805747849)) (node (lf 1098979476296319124) (lf 918834386655871030) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6107586579) (lf 134701180911652) (lf 6107586579) (lf 6107586579)) (node (lf 3195139) (lf 891800694129475616) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3244369) (lf 972874283515314224) (lf 1597587)) (node (lf 12953329823) (lf 8486457122796149047324) (lf 12953329823) (lf 12953329823)) (node (lf 141300197744817) (lf 8043735289215570313288) (lf 141300197744817) (lf 141300197744817)) (node (lf 1859683) (lf 7453250292487068925960) (lf 1859683) (lf 1859683))) (node (node (lf 95118293082253) (lf 954862086109429812) (lf 122052770775120) (lf 95118293082253)) (node (lf 11879637129) (lf 8043735273822407524396) (lf 11879637129) (lf 11879637129)) (node (lf 12027736546106405347334) (lf 8855419056655101018196) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 60480320978986) (lf 765688907835981836) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 10403111059) (lf 1035937874786959432) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 954862084163272756) (lf 1450033) (lf 1450033)) (node (lf 44535388872717) (lf 1103463281961631756) (lf 44535388872717) (lf 44535388872717)) (node (lf 1728691) (lf 101165136740374) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 1117018060974129252) (lf 1269787) (lf 1269787)) (node (lf 135802102669479) (lf 8412697182392592056374) (lf 135802102669479) (lf 135802102669479)) (node (lf 117112149942421) (lf 1103500667370799146) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195149) (lf 765702103586127908) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074084997) (lf 94567328481287) (lf 972886383511928902) (lf 11074084997)) (node (lf 12013887651) (lf 8855464061865049227292) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 9150566955237920948296) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 972852292208951304) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 385035) (lf 1080962874132037643) (lf 385035) (lf 385035)) (node (lf 90068884478223274941366282) (lf 1026915280154820652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874311) (lf 136354072559706) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584210991) (lf 909804095912099852) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537312403) (lf 1117004865827602443) (lf 10537312403) (lf 10537312403)) (node (lf 132504104607919) (lf 8855464075059188760628) (lf 132504104607919) (lf 132504104607919)) (node (lf 1695823) (lf 1103464382010146836) (lf 1695823) (lf 1695823)) (node (lf 136356019617974) (lf 828752501724708890) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 15944730714125) (lf 7527046286976412385308) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526455) (lf 8412616123096857378880) (lf 12953526455) (lf 12953526455)) (node (lf 16711885001) (lf 134702925742142) (lf 16711885001) (lf 16711885001)) (node (lf 3227927) (lf 972867685371740196) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1630343) (lf 85770967531548) (lf 1071978769453793374) (lf 1630343)) (node (lf 125906229436579) (lf 9150395803058917769260) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042054213) (lf 8855392030659290234956) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808136231) (lf 7453151215494289850380) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695879) (lf 1026920779927552054) (lf 1695879) (lf 1695879)) (node (lf 97318390292621) (lf 9150404814656219037748) (lf 97318390292621) (lf 97318390292621)) (node (lf 110514274869385) (lf 8855473103149164445786) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856913489) (lf 720657309608706068) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7822230220957683957892) (lf 1117009263874179079) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282405043) (lf 8855301946572114755638) (lf 12282405043) (lf 12282405043)) (node (lf 16040845519) (lf 1103503964563554326) (lf 16040845519) (lf 16040845519)) (node (lf 2105565) (lf 972862188887408666) (lf 2105565) (lf 2105565))) (node (node (lf 990878240020267148) (lf 8855247889082935050268) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819194011) (lf 954868681233039424) (lf 12819194011) (lf 12819194011)) (node (lf 999920078253867210) (lf 134705073340496) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211559) (lf 8191237165519779430438) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 999892582073499690) (lf 1138821)) (node (lf 12819095703) (lf 109961632350236) (lf 12819095703) (lf 12819095703)) (node (lf 12819292319) (lf 1080969471202246720) (lf 12819292319) (lf 12819292319)) (node (lf 14967062686) (lf 7305586267904576503816) (lf 14967062686) (lf 14967062686))) (node (node (lf 1269899) (lf 1080958477897957420) (lf 999907975236288582) (lf 1269899)) (node (lf 15503515811) (lf 8855301941074556616748) (lf 15503515811) (lf 15503515811)) (node (lf 117111747289221) (lf 1080976068272013388) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129454243913) (lf 8191075021639542636556) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11879456905) (lf 1080969471201902603) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 7822338320538517733428) (lf 7449468967) (lf 7449468967)) (node (lf 120410416455883) (lf 1103475376321282056) (lf 120410416455883) (lf 120410416455883)) (node (lf 811059) (lf 1071938082557263892) (lf 811059) (lf 811059))) (node (node (lf 14563844233) (lf 1026940568519524363) (lf 14563844233) (lf 14563844233)) (node (lf 1499191) (lf 8043735279319965663286) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 1103478676869480486) (lf 14295916691) (lf 14295916691)) (node (lf 3260675) (lf 8191327234213792120864) (lf 3260675) (lf 3260675)))) (node (node (node (lf 872488965) (lf 3178857) (lf 104465953325118) (lf 872488965)) (node (lf 12953329809) (lf 119857237147676) (lf 12953329809) (lf 12953329809)) (node (lf 141300197630113) (lf 8855392028460266979400) (lf 141300197630113) (lf 141300197630113)) (node (lf 7181492323) (lf 999900281473581064) (lf 7181492323) (lf 7181492323))) (node (node (lf 112710479093893) (lf 981883683873701940) (lf 1071978764487688286) (lf 112710479093893)) (node (lf 12416491657) (lf 9150539918246993887276) (lf 12416491657) (lf 12416491657)) (node (lf 127007486173379) (lf 8855464092651374805076) (lf 127007486173379) (lf 127007486173379)) (node (lf 16175177957) (lf 7969786150348663422988) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161240211) (lf 1117002667811340360) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446957) (lf 125356405981236) (lf 62126769446957) (lf 62126769446957)) (node (lf 43985633050636) (lf 1103472078054785036) (lf 43985633050636) (lf 43985633050636)) (node (lf 2007253) (lf 1071957876451164182) (lf 2007253) (lf 2007253))) (node (node (lf 10671595675) (lf 131948912394251) (lf 10671595675) (lf 10671595675)) (node (lf 135802505322663) (lf 9150566945342316298294) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834406036) (lf 1103492971191943216) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3326221) (lf 909828290805055524) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221601413) (lf 9060565003) (lf 111063023091786) (lf 13221601413)) (node (lf 29140078338083) (lf 1080949679992946716) (lf 29140078338083) (lf 29140078338083)) (node (lf 13624729795) (lf 9150611991234194735176) (lf 13624729795) (lf 13624729795)) (node (lf 57181383196708) (lf 999873891047030792) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 647215) (lf 1116991671687872523) (lf 647215) (lf 647215)) (node (lf 11745452195) (lf 1116987273641803820) (lf 11745452195) (lf 11745452195)) (node (lf 57729259986953) (lf 136354743648356) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927759) (lf 8781559983183671934988) (lf 7449927759) (lf 7449927759))) (node (node (lf 117108525670547) (lf 14228217940) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751766673) (lf 9150620987438333214772) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449747535) (lf 1103478675661520916) (lf 7449747535) (lf 7449747535)) (node (lf 8121139304) (lf 7231889373497756303386) (lf 8121139304) (lf 8121139304))) (node (node (lf 15944663597068) (lf 8486276978811053899804) (lf 15944663597068) (lf 15944663597068)) (node (lf 16711622839) (lf 7822338327135587500096) (lf 16711622839) (lf 16711622839)) (node (lf 50033349713947) (lf 134703328395332) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162395) (lf 828755801064947750) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9740205138888510980100) (lf 810742494416699399) (lf 891817185193279550) (lf 9740205138888510980100)) (node (lf 12148056197) (lf 7822239236948668891180) (lf 12148056197) (lf 12148056197)) (node (lf 97926090784102505085681668) (lf 126457528238156) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143526567) (lf 666609717644263436) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7600842271574581133446) (lf 1116992771199516683) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130304007577741) (lf 105565196386356) (lf 130304007577741) (lf 130304007577741)) (node (lf 972888033719779464) (lf 9150666044325327929434) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129789796432) (lf 828753600833699860) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 12282159251) (lf 14630469643) (lf 12282159251) (lf 12282159251)) (node (lf 1499315) (lf 109963377180726) (lf 1499315) (lf 1499315)) (node (lf 5436448841) (lf 1103503964831989786) (lf 5436448841) (lf 5436448841)) (node (lf 140753864851676) (lf 828759099197227040) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 2214846487) (lf 7822239228152575868956) (lf 2214846487) (lf 2214846487)) (node (lf 12752076954) (lf 126456722931776) (lf 12752076954) (lf 12752076954)) (node (lf 999919527894007962) (lf 134704670769240) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326247) (lf 999890383721447462) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p39636 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d041ca476b8e761daa3b7c73b0edd1db639d876ca1ab027c86a41cf813e073a262c0770989131e03b84c6a4331d443b451018e82440287dc45f21f5431e03a90c6a42f191c234407ba36201ea90ac0970252074c0dc52138f221dfa908c6150f0545ee086917aa41f1b241824ef59dea07540e98e769deb3a740eb8ef490170c4c08884250689200e4058802a41b1b242a544c980ee13228dbc2170c45204641e88108ffb46dc3fe520b8eee110a418c813106148263da87df90a21f7a903c12702f5481601b84aca40704c401d5201842603fa8ffc039095947f60bf8140a3f71d343914809865e1bca070c0e10df620222efc5df0e4547e62b98694a3ef01b48b0429580da0a523e3c7c701c147d603683a122f945e68bc80b0a3e70d4c07f51f186aa03fa8f7c6fb0b1547b63fd87a8a3d71f8440f51e9800a479e034807aa3cb1b4467a517da2fa03828b1c31722c520ae429882aa3c7028419180fe8a53028c29447c1823603fa03fc06901c21f0442887a900fe001c8b251e186c603fa8e7c069239d45fe070917f02f9473e8e784b28a5b028c29651df80ea0c9407f51db840e025c8ed51dd874245c28edc12d0742306a8ecc7ad1009472e0868561239547562ac806908a247528ebc06923ab136425a51d39066162a8e8c11b0e29473e004807c8f971f2c07051cd80d205f228dc6b30a35472e26f879d80d21e728e4c7c101c12026404834aa2cb459414a5185874246128e1c0692385471e3d6880ca38b042c041c0690105470e021807aa38301a48ba51bf884a0d2a8c2c31d22e301a48c2883d0ffa0a4c00a800722e1461603487b10fb646128bed17d05311e6600d80e10f321e5a403c83d100d46f619486eea3770ca43794819909e20628dcc24d060d209e4098826a36f20f43f35179a2f203823e1c7c301c11e8607087a1037146d6194870aa367122487151b1a32608c28d7c069020602b403e91ad8f5a1ee28d5cced0a26324216ac09905a946a641c88130f7d1ef6403883d0f79469e3a29152a323027408d82fd23214696403801b107a1e8a8aec0e122ba01f23e4c7c901c1468e1ed83c2a343101c213519f87d6110a8cec44903db04640f647cf8f9e214c3d5519b8b1e1c8a8ccc7150ddd465e2bb86208feb045c3fa515b81ce03b48ad480190a220023fcc84f0ff1464e3f587ad909e1eb28bdc06d2325306e035917a983330643698c1aa32b200c4058346a327010403d47b790a61eda8afd15f068d464602e80c4a31f214c401517da2fa1fe28c4c06d231146360fe81d501c202bc8bcc7c110a21ed2410c10705d60d1a3fac09d00a603123d2c9df13e6099452947958fea1ff43ca87a50f5220948bc47c58f8a03823cec0e10f821f143ca879d0f5220848bcd17900fd462e4278820a313092414a518788a212e28c2c07b000a05ea1a4c34901c1460e056834523031edc405c853101545ee8bd80e08faf213c3eb4c1b983e1b6460d517f8fae45f642787c4a2f71f1c881817a86931f241a4880f8f4a203a8bcc009096907b604e81ed22b51f4e42887d2a2ef01ac021810b22eb01ec070915da2ba1ea23f2c8490fc945b68b687f4a2e708140bd482f90a21fd23f0c8530fc120762b786248ff7214440e47a18fc21e6642987c2801b06ec3f087e50f321e843e1882f01c2003428b47d98fb221243fd517182f601ec8b7c7d322db21443d4516b90a61f3a87cc0a321f145a63d287fca2cf18ec35a51658ffa03843d287c8a2c709241495161868a457e07088099012457642887c0a2b7016c06251598e961e12887c281221d455e3a2875ea2ab0d9c38a51538b9e1aa43ae51518e7e124430385bca243182c890514f8b0e18ba8a6c0910595452e0478500a29311ac2aa51478e8e1a843ae51458e8a1e1a8a0c7412281450e19b8426a2830ddc1cb513f8e761e2c3b547698e761e2c3b4513d8e760f7c3b7513ba1fa00ea89cc165226944de07e8622a26b1cec1bc83e9072d44ce11c816703e544c60bc81aca25f08b4214512d87ca449a895c74d0f0d44a60488504a24f1cfc1bc816d072d449609f813d0e71448e39d876886d70ff41ff838505c10d5e1b5835701fd448611e80b903e9447e19582e0a23b181c362849d0a95446e39e86650efa16f288cc74d080e0e8a88bc021006e129a127c24f049a100288ac3fd08020284126832d05c1444e2b990f2a1cb117c8725111814615b422f852ca21f1d041f08394a21b443488786970d463272887cca30d32326a886cc97192a1a74648510ba216395c26b8e4ea217441c72d84db1c9944262b982210c39441e27684d51ca5130603b84c08003002400280010ab61354259817d220b208c881c8490fb144061bc8394a1ff03c407b803aa1fb093c1288738a1f701dc2b684c0a1f315bc29650f78e161c5419490f58aee03fa879c2170c391dc63c68770a1e31d443b750ef8c2218ca876c0e501e60902875c73b0ee143a607c8240a1cf04841b650e5814615b4292461f8e820a04336461b8c3e03ec30d50e3851609dc01d50e18d921ca486fc60b0efd437628985e0a1b7144c35c50d98a26179a86bc687218d435609f81cea1a7172c65650d18e921d82867c59d0b3e00ea866c7610e360e2a865c5d31635432619f8704a18f094c19582aca18b173c5e950c38b9e2dfa860c33f05d9) (ReplayFast.packedGroup 6 0x4d9e37d91958d6646529b2c03f0a6602ba9b1c2e7015a1ef416a534d82121bec024934ca35b46b40565233809e48ca9b0c0a1065a03fa3e7c4e90b561f3c03e535f824e04b473147cf8f9e05529aec7970f5545fe035917ea3b3476416a535b84920b529acc06500754d5e12382e905a94d5632593538eaa1ce2401c30f068a200c16a53518cd61b1436380cc85af0c3c12382e505ad4d3e2b4867109694d3629982eb01624d2e8c08346a6931bec1a55347843204dc0c153178ada4c5a9a2c0ab0a7d4d0e35b9341880a4cfe16783faa67b1c5c3c1533b87ea493a17fc2ff0236032299cc41306fe0fea30cc6190db61e0a99bc60b018607e299ac6390cb54cce1ac8448a6630f9c1cb532f87da1dc2996c165072d4cae13c8394a6531e343bf53278da21e12992c5bd26471ccc3325321812e026c96c531f8b36454298ec32d08414c6e1f684430ed610143a18784a633166c2de46f18aee1bc298bc45f09854c563c5877ea627025404c931184ca0bc2987c71f0cb94c3635f8714895f026c04a853c894b129401284aea617017c2a2930988b2129a983c6010b3616fa982c37908014c0e2cd85c2a603030c2aa52ff8c06030c97ec1c703ed4bee24e85c2a5f31e3c1b3870ca5ef172c3b052f5892e1712979c74525854bc6140839ca5df0dc420383a4a5db1ccc333866500ca116c25352eb84e200ea974c49d0cd54b9e36886b8a5cb181497052e388d616f2970c1c70bf14b7e24b911aa5bb0dbc1c652db8c9200ea96cc6110bc94b5e0488506a5ab1d143b052d38f1e4b461b38448a59f1e3c3bf52cd8b5e1c643b052cb82e2170a964c6490c8e00ea963c59b0bed4b1604d80990d7147861a891e0a587171c3b052c18b8e4afe0b385bea57b0cfc17752bb829e077a95cc22703b94ade235853ca56b0a041ca52b38d9a1ae2958c3eb08914abe0d081f2a55b093417052ab8136025495252a98136026494e52a78e861d82952c5830a754a8e1138446a543025c04a929f845a077294ec63b0d754a6e2c785e6a53301b4412918b22d21f140088294a52f026c2b28828a52b027408c80fea527182c89080ff013a07d2948c6030bf94a3e22b84f509814a3602f80c6a5171edc40f528988a2137c9425287808e01ac0829287109e1f4c3da528783b202b2408c045021a13ac03e4411862610943e4881108214a1625a9283a3da01f2940cedf0cee3b4293fc053018d49f636485528be317c486a527b81d603a437752798dee19c437152778ee2090287ec73921fa00ec323828ca4eb0f6c0c1527384160e840bd519585ca091c8ca5271808601f2937c67d0d061ce2936c6090efd49ae193836ca4d3118c23087388f43026418c87a0a4cf137c33a808124cb45b414a5263a39a129a930c43f0efd497e1bb8394a4bb01cc10f80fea4b700fc272853700fa49668d680aea40301cc90052578c72197292ac31b0f89494e2ed81bca4a3181c3bf524f88420dfc200524d882e03fa87ac22321e9492e22684b2a49304bc0c1524780ca129a922d1cd095501ee01f81d500f5490e18886730df21b8a87ac33521e949062b984c6a47f115c91ec573098148ee29b80aea47319d476e523782fa1e7e881879e86030c043bf523588ae13028e9c82923a548ce2d58154a463088c30e522f88ae1322916c7bd015948ae87e828ca4531eb403e52278aea115c2615225889a12d2911c335244315d407f5195861e465416b521f8ff220da90ec0ad240f481c3dc521b8f5a020a903c7ad23cd476e22b84aaa3af476403e51cd88ba116c39c51cb866a10828e4c371071546fe3c590ea8fe309a43f88804a307041c02482eb23050f262c784730b590f061e087310791003604d800ca30702548c15179812a45e28b2c06d22c945f6036917ca31b04148c651af8136472a3cac06f0f2945de0ff9176a30f0c4c8df451b8136146a883c31d23b543162b1918690a702548d74851a18a3012427c1ff240d21360ff91cc9097156c8eb484989de441a040c069010101f6034807c8373025c0dc429380da0a4a058c09501610b5e04c82d68377025c0dd41bd812e06f225ac06f096902b604a80ac8a33026c28c44b380de12ca25cc06f097112de03784b6852f01b414b429b80da0a6a14cc06d053105f6035817c82f701ac0bd45178136145a057c095015d211e2c1853885b3026416c479b909e1e6a421c84f10851fc642787f08fa3213c3e8482990a247223c9c8510f25204e42888288b33204c2cc48459026213241ec813108d20e640988389037204c40d483b907a212a40bc83d10891fce41e87f28fdb21243f6479790a61e5a3f7c853102d1e9e42987ee8b3320ec2cc401b8f4e006a3d1c7a300351e7e3cf801a8f371e6c00d47978f2e006a3c9c793003501ee085806900f5458e0369162a2e704b40359172a2671824899521583fa485288fc0a1223d43c639d90f08ee31cec3b8452581461492066c09d0199032604e80c88ccf1cf433343998e820e621cdc7410735435e03a90d68a4f028c293452b814614aa156c07505590b8605082e08b7f1cfc2df44c380ee130a0c1c0730305031e04e80c6818b027406240cb813a032a332c73d0cc919b639e866c8cd31cf4334466b8e7a19aa2e2c73f0b89170639f85c08b7b1cfc2de45c38e7e170a1cbc741072d0e763a0839c872b)) (q (ReplayFast.packedGroup 6 0x1c442481a71c9d212603b807110923932904c04f2411526603880730359525e39985c2a92b181c24e9493a646170aa48c6750622044494c84b900260064a1b548f80ee01c4a48948f1c895246a388e4b099a396aa47ce4d09c6394aa38c4d728e1523617580b0a8e751cc842548b8d7e4fea845c077211552260d381f88cf31b4c33c54878da6101c8ac54858d4e1d8aa3cc3f10bb142fe0389485217e51e471e50bfa90a136485f548580e201dc71d9475a8ea4152a3fc22d0c6947a60868311105245fc3d491e8a8fb1ea48f34f139e26421c279908a9e2713a4789547789a6137c26e9098a21701dc038910b109251dc70d8e4ca8ef136c26e8e5aa217442ca3f8e1aa21701dc038910b1cb93866a3b8e1928f9520e1249164a90309941c8547f89be13648595189862e4622a3ed47d1c3701dc70d547d89b2137c26e90b2a8ef386403b80712216394c03b80712216397403b80712216135472d546b80ea51aaa34ce4f1c92134472e4f15805a007439f873d0955386670c94771e2a51a403881a11c8151ee0e39362a8d301c426b94689e2b51dc78a8e18a8ef386403b81a128ee4154a3cc4df20d551de03b84d928eb13c482d547389e2422a78ec02d003a12ac36284a69e2b01dc03881a11c753c4e272909c9c3b1c6c1c64e1b9c3613bc27890a49c37427427990a09c3301dc0388e1b1c323c4c2788f149c37386c26c84df1e39386e0388e1d1c3551c62688e46a8df1914333546d845e4592a35c071058d51a60d08e3ca31b025c8c646938d261cb43475467807e45d2a32c01309714bee30392faa8c71d143c154618be61882980c6c9260151561229436a89f03dc016935ca71708149c5544b8b1e16b2a24c2650cbd4d763608526a50b4d7403e50bf80ee01c471d84d71c81387603b80711c3a135c70c4e2b8032001c9424e2380ee01cc0388e2309ae387a4c2c07700e238ac26b8e26926b261449a9043a002515249ac935289e03dc07a80f307e2512421090bf28c224042038623208542fe2eb944e926b0fb43c6944f130a1dac3a8900128aa24d485f944aa8c3175c47250bf80ea42fc7f749358bae24d2a2fc6bf0cc95176022807d0902516e3f787aaa8b31ea43fd84b2a5174a2c05754578ea60f649e3545580ee01c472f90a709e2394272fc4d909ae397aa29c6c70efd513ea2783f1200241baa28d1c30f520a44414544f930a0fc4a27900112561354a25544f80ee01c4282543f8ea60f4ca1f4347a38e0d1aa26c7ef08fd26161f8944d2002261282cc74b0da61e0a4c2c07700ea41647f7876f0ea2261485fc67520e9400607b80f30c453ffe14d87d902f53fee8548fff1ff619c480050a9a17e429c33990a8a17f19d433b90bea89b171c317544b80ee4162a24c07500e61d4ca23c37f078d5116203912aa8870cdc16354418c0a1dfaa1fc07500e60ddc1e3543d8d8e19b2a1dc07700ea50e63228690a39f1ebc41184d9239d50de18891648f2b1e5414a536386fe0ff2904c1090412075c2ee923b24124d8aa1ac44d099e12caa19c31f052948a69148836905b1564298851708fe206441654318aea130aa17c0eb01d21bcaa16c5452857116429253638252075c0dd47e785ce1f9c0dc8005002a4d8a3f3c7e70fca201c3dd82d5000e02b2a14c5dd03794d8e1879362a84f119c39c54258be64392a11c3170535508619282f7283f094c170470f8e1e1dd4389541d8276060aa0dc5712833119c29354178a121ad2a0ac0ab03c1504e3a3875ca8231a8c8ab476d87ba1db2a07c5d122a1503638f838ea81718ec32c540987a24502a03c4750d4e1962a02c6a30cb61c5c3af5403842a4d82a00d3f30e3a1ad29ffc7450eb916a638e85a90cb94ff63be81f503e6016c06453fb8c8a19929fcc69b27ef18e432c53098cce19940329308a7eb0df40b0839aa7e718442f053f18c7e1ad29f7c6c901860c1a9f6c489093600ea9f5c3e5012206c2902c02124094fa62038428a7cf017c06653e59fbe3fa43598ff2a7c71d449e353e1807e45e29efc143071d0a1e04e80a10d8e0a1c18453dd84f20e729edc78d0baa1db29ecd26500f94f5e2e78760a7ab0244166474f8e9e18fc39153d385d63aba9e8c5810dfd4f3e051809f0c0a17ea03dc1fd00f54f363a8876aa79711443cc53c987d64f1e3c6876aa78b188c2ff53c3866e0bca9e0c60b0aa14efe04e809f0c1208ec0fa53bd8d9a1e129ddceef1dce075473753b982864eba9dbc7490ebd4ed61b8838c8a1f050c0fb450b8a16143c3cc53b3814602742a853b18c76196a9d7c5cb25994ea6051809f0c024ea29d6c14307194eae28986baa753166c2fe53a78d860c1a944c56125114e962c7861121b94e8e3a483a4a7430af4224539f8c22178a9cec5cb0b5d4e6e11d8444a733172c86853978b1e16ba9cad16f02f54e4e02f80c8a7231b648ac538f84ae096439c538d81320c3c3e4538b825a45fa9c4c31d041e1f129c3c16907393e3e7c786270c5a3e427c7d0970c563e3a9c2c1212707085407f538182424dfe10b80fea6fb15d4263537b8d36197a9bcc6a70d46318a9bbc69d0d421a6462e53758b1e178a9b9c6a30cbd4dc631d865ca6df4d8407f809f08013c1e29985311ce53c0e19f84269e033c0c78386b31e014a0e94184b2a6db046473c536b8ab613649b4d283096d) (q (ReplayFast.packedGroup 6 0x1a3ca5488cf0a5e032c04b809b012a02647d8901b1ec607947be8fb38c5614ea7d8c52f0192008c7b882e1064614bc064805300ba0b1a7bcc1c70bf512be46294a305fe1a3c467852f0efa3de407581170a52149c01c802508b2119422f85f92952224406681e90b86227446288cf0a5e033435f828d095d3de634788cf0a5e1df44d7939301960324011802500a6017444c852701fa15b417084af11393d563be8e37838e38962fc8737080112be467809701321afc2578e251eaa3ed47d981e50c563de2712c5011c4a24c423989669c4b0994a5249afa9521a3e04a80990d1d2266012805b260614aa448c0e901d60b8401c852685ff528c462809501320bfc347c9bf11321afc98889ae85ff2314a518095013252b4712868f05fe0974178889085ff025c04d80991ec6087404a8eb50d7e233ca54852f01263ec4932811b05fe407480c9393003a014c8088e3709ca195c498850106aa15cc07f52658132026c3ba92b30e251a3e71288c5294652b4a548f710d1e03a4170824d06d23b3e35f8775012e026c04a8ecf1d223a941fb8f5f910a04741634ecf822e0b1a347c8c5294652a47b88e25295a1afc00880d7013602547af8ead0d1e3af4a50824d051a0b8476e805700ca0cbc7098ecf1dbe204433992648d1f025c04a809b1d2208747b88ead0e0e0c8c76e8edf05c219cc0158259130e478c2b9868ea943025404d80971d22087404982c700e21c3c7b0c577065e03fa442c09b012a3b3475e8e9d088e1094a5088849ebf3dc4467852f0192008c029805d1d0f0b8419182c69c4b2314a5188cf295214bc06780130006036404b809b012a02642b785270a5200e4012845908ce117c2f98e871d123d7c7b080c9022e3d9471284cd00fa1ea43fd84b5295f18fc35d4e87812e02547b882e101d20cb419780c907fa3a647478e870e6219dc34a8986a95b233ca54852f113b2274365809b012a0264178853d0d76097423586370cd152ae2b9928e912352a444e86bf25522242a54c6c70d8626ce95489b2a94f059c2e14899937e1b0c44c54a588f22232a51c8c52556233aa50c2651229527e23c853ca93b050c1c85475838e40aa467c09b0132233c35f86c51293252c973894e919f233c4a486c1136626bc989c09b01324b9a467d31328ea1b24467548f86fe0f0aa3cc3f121d551d6954889891af089c19b8448919f4aa44a548c5a8ea235c35f88cf25522312a3ac09b01324b9c46754738ea250ce1f8876aa8471d449e453779c560a5a9adc10d0f2949fe1bc83fca49349240da523185ca202a3cace2b0f2948762bb9230a2f70924a11500da0ca41e4359900ca2ef11e49b84c99a66a196c31d8c98a23f1a9434f86a91a09442e08d82fd06d942fe26c8f42a1371b4c3688c60a117100417a9114a1132c5461c814f144141fe6638479193941f634b86a50d463192831cc5f26ee31627b7c03f1edd410e122831d052540be08b927ea057166c2fc50178212157c8bc50158e724734809c64d0075402e3c787109ff31e3c3774f97889e14c428b4f7184a6447a7b7c10324393d2602884e30cae120278ec56f28c10fa63c583e90ed51bae12582ac8dd31ba407e86ea9cab017c0624e4f8e8e1d7a4adc5cb12b538ce1b887229c4719dca194e218c1607e2424c1d91edd1f7603980710fba21247118e20909321243ee807309b2137c7a44e298c0e170a70cc1e5018d385e21787149c2b1fdc14a4985805a00742538f1d0aa11f764248e19217e442c7b88e150fba069c4c28e19109242fc8858f711c2a410c3eec1a7024e01d40388e551c6638a42b0845103fe05f43ee8827097219d472d4e1581ee00b4293910b1f2e3dc485f81a71c32049c038852f0a8a385470b8e2903fe076472787b71ff1385e7b8910b217e069c82189849c2b3dc442480711c2a135c70b50058be6073a7fec1ff022245fa7fcc7d502f93f4616a880727193e5e7b8948e9d5b025404d8eac9ee3212470c8041221642fc0d38f710216049c8f38f938f521f4c4264f7189b2137c7cd47f38fe609aa713d07720c61acc8054e1b841a05f2424c84900ee51d47138e1b1091389e0d38e269edf0bac0564f45867e10b27a1d47309ca13ac8504ed589d63772769c20b2309389e4248e2700ee3e4c03b84f11f2d389e8218e271092386403b905500e601dc7a1812702160104265910b23ce1eac8b581550b4e51e2713c8491c32042c072807700ea01cc00e81d103b2074c7138ff91e863b4c7b781ff018a0b8c76a919105ee3f4480a91c3048a0c5c8ec4ed580e601dc7a180751ff240bc802917b23ba1ea483f880107ee4d6c80a4e27909201dc03984f11e8a2124278807700ea3ff470c81d1109213c47b881d900ee389c76a4fd38c061542713c0f30052073c4248e1901ca007406380c52026464417b84f109ca01dc83e90890a8a40ac7e990170136389a844c4f109ca422a83ec0770aba156481585450be64222815c0772135404e0ff84f1021601dc802902b202645dc2ac909aa057039400e80c701e600a40e784e500ee15142f9862b2111404e04c809b20260fdc8ee907ca00b01dc188831d062e40ac1fb9004a2ef07fc085804100ce45d27b8c1d300ee3dc2713c31722ed212603880771c7621247138e4d208718ac821549b813209243cb4e4f808e0414057484980ee) (ReplayFast.packedGroup 6 0x25bc94e8964887b1dcc1fc85f50e720b740e686030aaa147c29080a30c9e4c0425086611ad600ec185807100e6039421e8d39293217643b381aa887b01c43c6843d087e17640da530181464bc6255801d00ca219c7c752e18b0e18d2959c14f250308b40ed46bd8b0e1c12327c77307f217d439c863705ba073430185550a420b3c051850909261254327803b00ea01dc34986cd0d7a262a93cc07700ea1e3c93c491d92264a7448e52799e361a4a932c5c9162147de197870c9ab3053c1168d58a333053c1168eee9df3053c1168ef89e2b0d648cf4d6b826205da6a3c5c90b9631326a0c14f0b6534e6108824092b70d7438a40678692180c28f8521059e028c17181cd07f20fdc16e877f00ce3e3c01d855500ca219e1ad830a90a735346a8862b1a79019e3928509003a01cc03a8177079601dc03a807300e2019c39d852f0aaa3c5426591991a723504429814f12f2256c96a485380ea01cc038885310ce349468e83a11a2d35066b58d671ac2357468a855d0212083c18e93e09a73351c6898d371a9635346a88d391a82083c0878567024e0c748bf51998e7a375a1a4c6030a3e14842a280c101760d227c7c2db039603fa1a4c2f906923e3a83dcb33253a2cda7c7c2cf014614240e682dd007625bc94e866d12c90d2617c866d014a3e3c1a44ff98b5e3fd6390838c9f1f06dc16780a30a120b6c0e580ff1f1e4aec94e88729f1f4aec43b4f8da5aa308278dc32f0ddd0d262fa81cd0691229e2e388a70c4e18b47c785ab1df5229e78d90910c523e321a4c2f7059e028c2848349114e1c3c7fa88cd25ce23527a0c5cb168d229e1fb82f705f20cbc453821104824a547a08ff908853d0603b8071034e1f7427f88ac914f0cbc05191990ee61bbc379878b28d600ec9c7868320f63d04453507b9f1e3d0649885d88ecb17242e58b1c869305dc17b82f9059e028c2848f4106921d9410882db01fe375e461929d11991d961fb82cf014614246eb87731e36229ca35803b271e1d0c3b2870f0ec22d949738b62a05b4ffc5854f1b8b563c6c3148ef69baf1dfc6eb8df70f0237ea1a4c0a31e820bdc17c82cf0a121b34197834904224a5435c88cc86930cbc1fb82e306921dcc45385c70dde1bcc3c5946b00764e3c34187550bb214040d4902d1f82195c835502d95de43445ac48a7914e3fd616e803a914f01c403b88c309fe11dc45643498efe111c6c38dd71b8237dc212820102220c4c37788a70dea18541a44f4187ee0bdc17190911bbe41ec816877f1e820844120878f05b61bbc3c090949e830fdc83d8313041e05dc7c684250c5204448478f41007649e412990951fea15ac8fb4f4180e201cc03a81ab1e8249947fa5279865e044401d80ff04a608647fa8f41209649968c281a91c8d1f9e18987e68f43081c3d04e4f8d32393a424c111109119e63a58678a39f043c8e7482d889e20b292dc47527f148ee08a9348a47301b49c45187821e4daa862c56924f14076024948ca03701b4a4d500589be51c2789d4771e253e5e36894009efb0824a144f798d324de27afc10924753c7619393849dbf1b0438a4edd8212496a768c111230d146e2b2851a9d9b01bc8624853807e214a75bc6051ef13ab630094749c2715647cb49b3843a3c724d7c21d2009233e3059300918b0fbc9ed489d8d2e4cd244cc223239522361f092f0909f01ac427488986f20fea442c165281117c610e85f08e27031c02f88988e0f1c1c04a809905e22232383c88d04ca259a347c6c30d8212bc34780eb019603247aa80250a551a3e36186c1095e14a42938f55004a0332257c8912032032217fc05d05190356a5188c5119e14bc34780d5113a1b1c4d940d5895e025c04a809b11123a4404c8eb505fe3b6c3618f711d5a03541fb8ecd0e0e1e0476f47078136025437285751dba261c33a8ed081ab12bc44482ff01aa025425780990136222475a86c31ee21afc04b8e91118a1dd407482e1049a0fdc75283691ebd035604d80951db6025404d8ed701aa3b4436180991d6a23143ba87071d4a0934170832f06461c4a383c077012a026404d8eb5012e3a443ba87071dbe1c4c8f1821b0f023b3206ac0950132026c75a86c31ee23ab435f88c5019e004c06c80d501ae12c44428ea5049a0b84146832f00ae4a047099299109522162588ead013602544d78e1300e21c1c9408693130d1c1e35f86c3012e025404d8e9101323ad43ba80930e0e0cbc1fb80ff042222124d7c0cf01b2035c04d809509b248e43ca4889918a528c34788cf0a5e26bc444889c9d6714a4293859b08b2170a750c5290a4e119497048899efa231425780950132233c2978eb7111200947508526911312bc04a80991d6e2314a5189af119e14bc4448ea18ae215b47598ea11c1a3abc758c2c10e1d3a86067800309b2406c03e4889812a026475b86bf118a149c01c845908be0a347588eb31d421334444893181221402444c93104ca222280dc01301b2516280cc023004a3ec617080fd0a4d3df646294a3135e3dc434788cf0a5e3ec407e832f0a4e117c7be4fb19ee2233c29782e10072149c2b8856d1efb026c04c8693295e261a767c6770f2912be46294a305fe1a3c467852f095e52a444e8fb10232046c34794a901360264767901b203218ac7be4ecf81d23dc4170824d1d9d404638e85e69f63)))) (q (q (ReplayFast.packedGroup 6 0x307e3c691110a121b5ca798c1f199232d451c8bf70c2208b47d28f990dee3e8a60fcc1f298e29340a78693054a530a60fc96d298e302c5268cef19ea08b436986971f4d25b6a638cfa8b133c7c2b8855701f603ac033873b1ab24444284852f0efe151c2a094ed270a0b3c2c486d7a9ca4de22c4c24105c6307c6648cb514722fdc4b68611045a3e647d28f911d3e162436b86fb009645e4205842a983f0904a5b8c1ea123053c778c58f0b61307e60f9091298e302c629822d0b924b8260fca5f183e341c6338ef119f553cea78907a90e70d6443953a3999232d461e93a3198553c6a638b4ca9db0b7416d945728460ab41ac83ed29da1dc40d28448a9df3e5c59c54e5a5ce4a74a638cf0a123293452a8a250c22161c23b9090a96b53946644f23883e0f1278fc0670a5a00dc012817708b2119c6ac8f1b22220b3c2848665296e53ac79194b51e3e32aaa76c2cb05ea0b22a75c7510d1552de2eb84fc9e4752dc94e937925ce33c46818a570c221b640a78f22a9cb1b4c66154e394be053c6644f7fa0423dfc3159024a9ab1b4436c8c62a9831b4436c8cc4a977184465254b596c22d6c5a68b1927471b4c85cc6110b0e42e26accefb1ab146661ae87109f1b173c61a4efb8ae23bce1ae870e9de3184411684771f2135661ae80670a5a1164233866500ce356417c94e29ab3019c29694e7297600b4a6d82cf0a120c2c05280bb1ab2089ca0193631dee3bcc77894d49de73e347798eed14893bdea728b429ab31424033911129b614b4016846508ce116401b802502ee52eca73830b01460b6c05d80ff03f60b3c2978ef7080a0fcc20f91991df6530494e8d5919622e84775c6112889356637a8d591dd6431c342870e9df73e3477d912f14713bee77d8a61296a282277dc14f045a3bec3088cd2a3334e8c8cc54b5914e43429d1c2cf29c9466659b8b4d13ea2c1c4538f8b8c223be611686309def0b3c1fe9363044a0dbc0bc8ef7296a530494e8ef9146a32c47c58ba09df305e44539199032a3be49d154c1a9d6229ca6054c78b1e4fcaa60d29d16e2434460b54b59f1a52d45d28cb51f1628e2a5ac17929de06440ca8501298d3e365fb8c210b963e3277bcef7296a4a74a764ef7969a27d45838f8b15e53bce5d2840729813bc694e8a411ddb053c0f04eeb914e3baca5f8a589dd7053c1168efb1de63bc47768eeb1dee157403784cd06224bc608a91d29ab31ce46ac92f10b1e292a7c2c22d0c223e128ccd199274729649d18a04a9df466453093a3141153b65ac8aef2747101c9d154bb86ba52eaa75d4e917ed52ee03394bb29c553a694e8bf2a9cf1e2c38a54e38a5a1164a714f8b8c2208b42038f8aa9cb4a7459f53158e764c52a71c5550eee1c52a5dc0670a5a06dc012845908ce536c1678509014a0be49a894df2976538694e94e129c64a7c51a54e3a5764a6c52554e1a5b2301aa5dc7150f165384a5d929f147152ee95d8a4d0b1e52eaa70d2d91815537e16794df20f64a74a6e8b48a9bf2cdc5a694dd8b1e4e7aa6dc78f29b30d8438a500b8ae2402a033c8b900cd4bfe2e585b2a49349240d950e186be0c2a485c73b265122e606186030a3e148405181c705ba4bfc0fa85f9028604d4113873721c20ff4202843929b222e4a14830b066e10ac48554d980763c74030830a80cf019c32754d7a5ce52bc6624973999625cc66454d5a53a329aa69c6d128c55346126866aa99f0d6418554cd8b964f6aa65d09b18cd3c7e5228ce719c231240a786d30b0e3c7aa63ca4526023be29d7c14f275d375e1268666932345242d6464f8c0617e42d187330e5216343bf864f1bad25cea088cbc8c9f0b74167864f0a42028c284899119564de4a59803b25ce25ca4c8c64f0c0614840518509298e5324a59803b25ce2642a64d29d25ce3372a63c98b00760304522814f092a16bca62c5c91891125624a8554a9874ed45d854c1947244bc5fb54bfa1a22812a5ec14f2769193e3c580a30a421424327803b296652f494e8ca725e3337c9788a40a97b32aca5dcce9148a4bc62e58927829e16ba327c07100ee1f7497889270c9e1402978d2f125aa2662a5ccb43296f4a7435c86d116ad52d694e8b029baf180c2fc82dd0b461ccc1678b430a42142494e8dd7167e52ce2509389851219aa6ebc0a30a1200ec03880771bae52949c454b18a8a19b2a56c5b32953053c52254a589261402a51c14f0d76528638f838ca9371c742d6548d88d63502a3bc6d322b151d610880fea8e30d84805546b89421552a14c25d07210d260a7838c80cf0d2421e8066a813199431b86baa803053c1c853f984fa19aa9f0c91d0b5d4f6e35193fea7131f74456538584fa19b29bcd29d25ce32fa9b5c5c90b96289a9a4c5c90b96317a980c5c90b9631a24d8d29d25ce26c2978c5cb133149e613e8666923b1c7435d490186b21102439c27d061510f630185550a3e148416780a3039a0b7421e864f26924c0221ec43d0e860b740e686030aaa06dc29080a310e6124c250803b123a1f7445688692566240248ec78d1a8e1e343ee8761127d21ce30185550a3e148405192f1087a0b741fb81cd0c0615540db851f0a420b3c0518509092a00ec93c891d1bae4acc439929d10ed49e693c878d00ea01cc1f583c10ead4d26250803b12cb1f74493464f8146142424984950076) (q (ReplayFast.packedGroup 6 0x12ca42cc57123311b5e21e86d700ce025c04a82cf0a12537ca7088559342531c4b846d7887a0b3c28494db0dae1e34a76485381ce54ea327c78d1e2910f616e8067012e025405185210c06193c0e688530e7a1dfc21e80c10076216442d92bb10a910f621e864e90a7193c0e686030a3e148416e8067059e028c284885d00763e3c060855500ca0c2c0908853087a1dfa429c09510a5217642e929d10bd239647282250c0e00b4aa082dd01864a9c48080a3219e529a953c0a3219e16f42df84591f0b057c01d4901814611642dc803b038607da112c8e505ba028c0169541219e181c112849d0b86056ca804225844a0b7405188e5005a550486782cf1f0a1424a644225a54e181c39f877f2a8e1e44aa39535254e240416e88e5005a550416d8225080a171c67493792a9318448a242258146433c30383fd070e00ec22c851d0b86066c0c481a1044a11041af80feaa8f1754a9ac2dd014623940169541219e181c2de95350b7d55163a9913ca54f0b7405188e5005a550486792a69f0b181c47282db1202536caa09315254e55140168f85006e0e1c29683fd01f61084aa1c15b23f93e1628482cf253a171c16e82db0c0e1cfc051803b08ce116428e85c3033606240cf81a12a8608941f987390e861d8452c8cf31f0a305aaa2c6070b7a1164a9ccefb0a594a9e47295410c0e4c54a6d890105ba00b405195390b8e3e2c953819b031e170c22c803b070e0502953c2db05ba536caa0802d01464a9c296803b01f60e1c0ad83fd028205fc21052a78b8e0b6c303873f0146119c22c851d0b8606240cf9543044a0fcc9538738aa8703fc8f080bb02455506303849f01821552a9fc0fb08413e2e5308c211f1633f2a9ec5710e1d54e60168607014616f42df849f2a6b11640ad803a92030b74472802d014649848678900aa5f19ac17c8554a407028c2de85bf08b2480a480c9012a5e54d4303873f24254de69bc8cfaaa6b239493082dd005a0b3ca9c9534aa77073c07580370a5954d6303931524c206dc01680a30a1254d494e953d026200ec22c953b0b7954f6284929d036e181c2df953b8b8e4b5496c8cf2aa730b7430380a3093a170c0989501aa0200eaa9ac1b70a124b64669526180420094678c1cf01f614b2480d52f07ee06dc30388e5059e1424a6d953501f6073c09895290b8612742a28901202233c2480c0fb039e04c42e1846b0e7e0fdc48092610616339c12e8cdb2a6e197a480c3eb120154de35186a518d154d6303852d006e11640e785bd0b8608440d0855505ee1102a97c60711ca54c429680fb2a5e073aa99c6a50cbd54c622c952c91cb181c2cd88e50bf14b2e303849f259554be09889b18baa16fa49fc5c725c524be35385cf27fd239628f85210c0e1cfc16780a30a120fdc3bf95210b3654a44d8807500e6181c497849d0b7a170c2e381a1078224fc3ee90d111c924fe3ee893e925f24e494e87dd125d24e63ee89389363181c3c589b1093a54b62ea85bc936326c44c5552b82864a02a94c5d322a154860e682dd0c0e3e3c01d80bb2a33127c2aa551781fa14b2a85c5cb0ec51626a858b6280cf1624033951727b753e4a9093db0186182c167850919e21aec38f9011036e5462a92c4050745548e1b8838eaa435484a91952529f232f2a93c7210bcd5496a088cc8aa4753e428494c72a4233bca088cfaa9f30b74a7c550188ce1992016c02d2a015486305850919a64e8c665890b17ee1844a2293f325b22e9438c81b726c6547e2028786aa2f019c2c482dd0a1253e4a8b8cb12746329ca8ec2cf253932c616e94f9059e1424a8e92f7253a32c2a8ec60b262a1424a8dd29d19e5545e033858901864f6c28495170c164b649f981b70e4254669d681f6aa2f182c98a8cb52a2b33f497bc74525ed544e1ae830aa7f314b423393f8aa231d34a87c4070f0954369cc8aeeaa174a745ac5509846603faa83c2a50d25541611c81f4a7b70b74a7c93daaa0706fc0fa54f98186233c24694f92a0303dc29654ff88ce14b2a7cc60b01461234250803b29ef070c0ab81f6a7b70b3c284907b0a120b3c9ed858f0186182c94d81b703ee050c2d894ef88d6233a9edcb4d253a2d22678d29d25ce33c29d1c509298d404680886baa3ef119c9ed5153864647da6ebc2591bad356659894ef166d16266ac858927460b3c28494f7195a53e4973874529fa330ca7a9153187953e69738ccaa9ef35642c493a3059e1424a7b94f925ce1d14a7f94f50ec2173462454ff99c253f634e9156a9f71a74a0954f98a12339ca7c94f525aa173462554f9a95e338aa7bc2cf0a1233ac9738ce8a9eb124c9fd54f3843204dc0e754e5880e2bcaa6bc7210b5d52e60a786bb0c6e1c7438f838f0b620974235866aa7b7116433253a38b12356403382cf0a121b5a9cbc5710ddd25ce20287848daf52e436b897312da4e5c53094cd14a94e5e0a792e10b964e5c9bcd3db19dd4b86a638cfc9f4f3e5c5a84f1fa53a1aec52c871725ed307e0db92808b1335640339111059e142478f80eb01f615c42c4878d0482307c7cccf911f32535c7c892e7298e52bc67b4f99a2223e747c88f9927453e7624993849f3344447c8878d0eee14247cc8555092625b4a638c0b149a33d4629822d0da6161c7ce4f998a8a4e127c8c64529d5307e3c68241059e307a74fc22d03c1) (ReplayFast.packedGroup 6 0x17ac4ad8fb12a9a406425782cf03a205dc96694992946053c284941515ae242c2f693512aee11e43b485b2aaef2ac4abb8b96a9470b3c28494a2aaef0994a9154b18ae203faa4cc5092aea3e3c28486b90d764a743668637296253ac5ac52cd9ee20b3c7c78509293255dc0a784af0a122b5c966847925fd4d461bf841307f94b363ac935125993ece3aa948e95af2b5c64980ab1cfa3ecc0f05577829e0b3cabb557d84ca45daabbc6bb273b1c749ce5499aaea1ae494e86cd0d2652c22f5c95b1f6255342578f71059e3e3c28494990bd64bdcabb8a611942342430281c703ee11e42fc81430b1a16c2abbd29d0d761ae452c86370c7e1b3430281c71a0a1a5439785f88bd7256ca4c8fb12a9a0b3c28495770bd6308494e8c168bd7256cabb94991f6240640e881772a9a0b3c7c785092afa17aca0a54998f164f84293803922a7454c170541595be3284abd8d08a7c31e2c4b745eb8a120b3c94e814f045a52643bd85eb282a55fca5793e10b8e48640f080ab15a955fe94e93b517261aec1bf87530c6e1ce2a0acad9282a325aa4cc22d0a120b3c94e814f03a212bc4488f71293234e498a8e6515b202ac64b54998a124a747c785f90e5e1ccc23294990a4e15c434a557d8b1255d494e86b90d7652c4366863729d555ee132957981560bc2abbc95b1f62553428482cf1d313ec601a80371f6155d653a8b55165211e4ab2c0ab0a79553680c91f70a4e375c87f4ef794ea2ca405581dc9d334ebc77b498d80ba031a4adc98d1d32256caa693150bda0ffc200837f2aea536eab294db084155d607380fb0a4e0094063885caadb0dc4aa3554d931a3a64aa68a332a9a256ca6d956d17de55ceaae836f0716097418283372ae308b4216556f845a4fa2ab6cafd045a55741bf93e915d155ae1ae8304aad31d1c3b05413a1a22bbc57886992825559e1528690aa9b256ca6d95612a99559607480fd06a2149c1838025018d558e12e866caac30d744b8555f8db22c12aaec22d08020fec0db8405253e10ac0528337060d556e23c9555829e4fe2aa6d54d12b6263474c850925ee556c52c95551461556eaad8c172aaa2fb2aadc22d2ab6053c94081e1036e02941ff8307080a5562aadcb59165a555623c853d2aaa4dc2aacc3370855555e366870aaaab09740528308aaa70d7412e8304aaa32c94593954f8db2459aaa4d2190b8e3fe293cd39915e525a6aa4930892b725a44ad50ed8a4e25be2b8870a92d3263416e90ed2a9e49e416787772a0254d44b48ccb12de330caa48c3d0b9e451a4b4c50912d252bc66349698a1252bc35d89690e2e55249eb8c3aaa9f1e2c4ad5279a4f2553697b8ce8aa971014213554981464fb4332866d08ce0a2401d554784ba0e2aa9dd2f716c554e6166902f061554d632286670cca0a2422c90ff0a4d49e693c90ecaa5f15c43885279859e142435d863724f154062d181cd0bf153e6284929ca9db4ed45cb54e1a76a2f0aa6fc78f0e29532604882c6a9632d54a578b52a7f33fd42d853518b963282876c2cf0a1243b4653929d195543b687682cf131a3a64284935127f2171c90c9499253a29143b4c5c7029e1da43a994c2a9333364a578cdaa7f30b3c9fc929d148a4a740a793a319014fe666d82cf1482053c9f05351a1da0b3c4c68e990a124d4494e93db0b9633a29edd29d26f2053c9668ca1274711e42d95379a5aa29829a8d0ed131a3a642848f1f99b63c7c2e58cde9e3f0b3c78f8cdf249f053c96650ed859e142477b500b8afe14e27ccc37f26a93e3e22f856d0a4d3a6630281c70bf238942d1846505ba149c87f80bd1d1f058c0fb498d8c06019c71b801c92e309f41824361a32219b200ec067003a151c42e4301839e493a00ed31500ce0074180850906c232c47478971131a101c5ce4e97880e2e7a4b8cbf112e2184420283ff036e1792749c611080e4512747c06706c23a4c00e80fb0a5a116401b802502ee14247474e93842208541ff4e8fa62a32c445394c71d1b335c8688baa99630dfc20f83fa93434344576436180ce0074180836107fe10041bf91cb08420d443874361803a0d840e7498d995e52ec8a2497197e255245fc4361806e54e2180c78f06c20c14183900b0a8e0c04296872b006e10041fd88b98436073a42ad1e10dae09d4182401d80ce536c00e885490bb0d74183401d8c06389400e8d6b262a43b403b8071293217641ae85010a8a0c1a42ac0a300ce147c3018e250396073429080ce8daf478401d843d81820c1a067d1e1060a0c1c060826d0075019e067843d29f2019c21e93db019d019e21e80cf00ce142436b8cb1274654744b346d793424e8c4b8443d9172033a06cc097012a4aea067c6d70e7a10f488882db00ce025c04a850901b23a3442e898d272e3a64747879110aa1dfc36880ce9d1f025404b8e991d1e3e444c386711d2d3a3636b8873131b1b5c17c94b081b31b5c06c85412709217e232813f21fe14b206cc85d0dae1cf43bf885f0f22217c21e88530dae036429680fb048215c439e877f10ba444416785091f31217e21e92610dae019c167850910be21cc17c854526a1217e3228987295e263242ec85d0eee216442e8541087a4fe436b485d8dae10f477d852d01b3119c22c952e819f033c00980d9012e025429785470a823a3c7498e8d099a162c41b885ba316))) (q (ReplayFast.packedGroup 6 0x1ca439585f903960d5c38686cd0d72569e9a08784ab3322c457795572a2156563c7878b2b2a2b8c9cc8b0aa3e30da48f855958a12565494e9167059e56140db959915ee29dc203887eab3356642e5822d0f0218c2accc87f14d905360a69598ab4b142445855998a1222c4acc55a38ea6567aaccc50908da2d4c3aa959916b2567e1ee876aab331d64aca5597854a468a0a6c78f0f16053497b8b0a829b1e2c1bf851f0a12565494e9167059e56141fd81b7080a053443f8a76829b0dfc16783fb083a1014658831b0a5e21fc0a648818d4e502a43fc22d253e0b9c215414d880a220443f936f0db6451494f92810202185c0a69178ab2b4bdc5ac541984ca0e2a876d59513ad385e36686b48bd747dc87641478bd638dc0a38e1713d628e47c7850908da28dca0c8a3523ee149c2b89582a833142451c846d146e3e3c8b386cd0d260a3c97c82a5141e567c4ff4e17828e3e3c4ad85091c2e2af463a80ab283247dc29385712b063a646618ccb0e8e14f42358761259a455c2738c3ca833256c0a38e17157a31d40558b371f1e142465e826505e614f419b846b08ea30f496694e719954b363a28ea18ec2171c27e4e17828e17ac7c7895b0a12385c8fb85270ae2560c966846d18e602ac97c896f17ea3a84ac252cd88da2aea8fdc46d1669385e0a385eb12b6385a066c05d0199385e2848f8f23f6566423692cd1c2e3ec67d891669c2f1e3c6608cbb12161d442f6876b1c2e0ffa966c50908da565cad1826522ce1b34a0c80ab259950667c78c7318f253ac9f09418ab473e3c6608cbb17e61cec9f0852708ca119c7cc94eb2b362e82acbc5091572565c55f55999666565c59d51fba3f61d1423695a318735694055853d2b3211ac3b0875f0b8e139c27e8c38ab4b31c4639826522ce0e2c36683710d260a945c655a388da2ae455d91670d9a1a4cad092f91525568614782a514fe567e1b89118ab3b02acaccc2652af7459c17986cd277b0cdc38751fb94d62c7c59980ab0c76459c36686d9166a14f4a03846b14572c3c4fec70f0d260adc28041478bd638dc0a38a450bd638dc0a38f8f0a1227f48fb85270ae2560c74c92f7142b11b452e49fd92b617ac71b814725ee4ef42849599142a4ce44fe92dd14b211b4a118a5293fb28acabd89fd0c7609942d48a2d86e247ea50acf8f0a1228b496e8a1514b211b439d93e114a6149c3a8846508ce3e643458a052b371b34a884a2d9f1e14245188a2b27c2459c23685270d9a28b423394eaab3314244ee89e32b2f1e2c4585595945627f4ac9c26523915646ac892dd1481564651582652b1f520496a85ab26e14ef67c78509139e27d49de958da3ee149c2b8958308da27ca9dec509277a27d2ac3c73127914ef64f489f125bb11e494e853d05d245da71bc6051c6d051e2f5895b028e4b749de91f70a4e15c474c93af19422b7c05592bb036e561438553bd92b6051c96e85092779509e2329426a77b053c56393bd015614f423c8cdaa77b520464952dd8a1229d49de9574828f17ac7c7895b028e4b748fb85270ae23a64ac18509275e5624ac3958aaa5f0d9ca97558b88da2b6aac4c46d1939561e05592bb036e25bcac2c7771c49560ea3795818d260abc387557f84ba51ba96ec1470bd6256c96e554d8b1a06dc2fc52dd829e4ebcaa685ed25ba1002aa6d54d029e1424abd80ab257614ec0f081b70bf2163431685aeaaf7142423694812aef325caa48c90aa9b053caa687772931553628488b115b211b4aa48ad4a9331e3c3c58e25183e2a82548c22d1521051e4ad8147277a29b29e1c7770e154ef62848b21015614f423586650cda506c12e92cda7861c3a236c63f0db21ad20a3c5eb1f1e14240a3846d0eee17b41ff8401080a1cd41bf88b116b22bbc9c8874d16a64ef4a7548b1aaae459a236c14712b63e3c284846d22ce1b3445884790a7a02ac53b8e998f161c2a458cb2d2aa21e2c3a886930ed60ad4386446da62a2d620a3c5eb1f1e14240a385ed07fe100420287310e6a11b446087f18fe24a72236c74527222d4c2368784828f17ac7c7895b0a123a64458878f0efe389439581b707f610140a387270e4a1fc44604fb18d9a4be2460d55122ce11b6366868a828f02645928a7111821d1416882d301561e1c0ee81df0a7a14ec3c28203022605340a3846d0abe1e62458c5091d323ec445887f188f2459c18d853d22ee02ac05482470fe24d5a458cfb10a123a6404c8a6915f60b448b386db11621bd471281b70b9608b431886350c2e4a7c9ff81090d4e474a7d8cb03164a29c40558e251d4306dc94f47699f6240642578f7101463a840e381f501fa03ec29190ff0bf207dc1b582570e5e06140cc823b0ed141ee394877e8ed30f1c21045eb92b63ec4aa685eb0ed232ac167850920f61e3c966929d146941ee1678509253a12bc0518a3517e6181475081c703ea03f41138429080a0daa3b4c5eb12b63ec4aa682cf20f652647b882cf1f1e14243b4507b8a12256c1678fb12a9a17ac83d5499957a31d4abd8cbc8ed34a74a5786b919761b3434945eb92b63ec4aa682cf1f1e14242f5878f0ed24b3497b949914c227d44f08a55121609942f693512947472450454998f1e4b34a4c929d0d761ae4a5786370d9a53ac5295499a53a2962a0ac3370e294b363028ad7838e1dfc39485f88ed3) (q (ReplayFast.packedGroup 6 0x2ac51e8a6928462d62534c74d0a7a11ac2398ea1162928f658195110d9a4a7c0db86931ee23892507c5d7265d230650792dd1181283e36086bf2aa1230635f846d16a50b463f881470d821afc28482d111822b9c96e8aee91831fc40a386c30d82256c2848a0f25ba1d543608f8f0d7e1424460941b0e0d283e3bc86c3289e1b043be9501143a1afc59289f10156283a50ec75501464d4499c85f520324e3c7cc803a941f1b0435f837f289e1b0c3be8b03253e06dc3838e2507fa15c4448841f26c10b4616887f1828e1b0c360895b028e1b0c28486bf0d82273c53887f114d1256e3be87691ea90b460a386c10d7e14244378509028e0b4436086bf0db221be59392dd16a51c1e3608f8f2a0d0b4628493f0829b4ed45e34147828e180ca80895b01460534168870721fa566450e886f157628f2437c86f0a3e148405195ab25b61e2c3018e990e2a26448c886f30aaa19143a884a10076092c94786908e0f0b440a681470c061424383878b15ae28e44588a348e0f14240a38603029a0b443838a0f14722fdc3c78ad6941f180c5078e3715ae0b3c3c794e8941f258c507470792b6053416881470c06147c0518a33038e38dc2fc873707fa101419682e1005602e407f841f084e0cdc38389078d9a1c3a383c7852a221d145d442d1829a051c30182d10e7a4b3c05195010a421424975870715fa2fdc48392db04ba3a64366838b0e3e1ad2975c1470c060b4439e92cf029a028c4ad950121fa4bac5fc8abb17a14bae0a3860305a2053405195010a421424a0a93d7199625e42368cc70c8a4baa9ebc95b028e180c051950121fa1d14ab393d71879559e051895b028e180ca8090fd12ca148496d825d2acd22de21688b705e54b6e336866709424b6aab3c50907161c7c1b786bb0d6a0b3c366955987f61c3ca9dc405228550560a3860305a20534051895b2a0243f459d8b0f15771d149eb42d1829a051c301850905a21cec3c592cf0e0e2fdc4588bf2916f07641c847c19572553c55d47078f1608b4a0a42d18a12256c0a3814d05a21c1c28488b70c0614243e08caaaa0b47245d24fb186ce110a3e0cfb104ca459c9b886cd08d61f043874fb197e6258e3c7953a916f2ae455e8fb115251c1e284895b028e053430182d10a3e028c45b8b371666541457e42d1965e32ac1688ab50b8e0744301870712c6330413293b126e211ac27395671881258e7c687450ebe11b437a84cb045a10a4216840908160cdc19e870f0d9a459ca3189630d561854421c8430f8949e623592d685a314bc37a82d125aa332a168d2790e0e4b54660897704ca4a748b3822d0c624ec49b882d10db618d430b878109c6474c19e842aa4f34b5455f51b58d9a18c43c095590e1d26468da8714829b49e40a689912afe56a2ad5c78b24323a648ddd1bb0e2955fe0a3895b2b3214244db8a4508da2804521957f239156a64ad8147029a56644c892f7149149e60a6899112b6051cacc89f50c06028ca8090fd13ce14242e495a90f1611b44f993fb08d616b438e9278ab53256c0a3959925ee27e2accc6030a3e071c71b85f90e661cdc88a83fd0cd60cb42a282e103ea02e40159402a1fb180c24990fd0cca19b40e395858e6a4452ab1c37f2a9b1d541e3526584ba199a4c8c95b028e180c0a6873d259e028ca8081d121fa4bdc4c8814f24ca1424aa686030e7a4b3c284814f136e2db41b88c01071e11b412e946f17fd55366108bdd0b9216bc2368721183a55fc1c7526593224bdc0a6814f12b6051c30180a32a02074487e8509276a558c932878b2a9a171c2e491230e621d4cad58b86aa9b180caa652659a8e08b49325563959626dc540554d845a053c932c1db2a9a16ba4c8c95b028e180c97b80a32a0205340e890fd24ca2d0c0e886030a3e14245a3878b1d321c5436683290d6a1bcc38e946f23222642a52c5af0b661c842359563071d43f624985550cca1fd439a94a500ee43f2975d46f0cca128497555678aaa1fd428355578eaa559a87ec73d09261554332866d0e661cb402e90fcaa0b1e3c967872922ce17e436695a8829b4bdc0a38603029a4c5467447c18aaa0cdc05282f2829b4bdc0a681470c06256c28495572a0a1424acc95ad04ca22c4301851f014614243c5887b253a459c16786cd2b0a47249b881cb141a11ac1bf83fb083a1c3c3e08554ab5b278c3c591670db251cc4ef559993f21e2c8b386d928e627caaabd31519bd54ee1b38edea7734ee40f95415a82a10b2a82d51d1c6d538635d82cf21a238dc4f25279aaae1ad21abc11b0e1d02e605c9504829b051c4ad814d06ae4ebc93c814f29c24a8c9da8a88a9331e3c3c58c20a5470994a00527999d226de3c595a286af256c0a3814d0a1249e44db8357029e14248a4d3b5178e11b4aa48bc086af14241ab89b7a53a0b3c458814f0c065614a4c81b704ca4aec9b880a522910d5e0a786030a3e028ca9d95992b5a4d442099315036e072c4db81db06ae4a8aad6d5a3182d5666a9d837f0a125664ad5c14f07220e3438f86bb059e0ba417292bb084e06dcad2c40508055666ad18ad8aa771e2c66f527992b6051c9d7814d8c060534a9d9279262a2d8aa9dd53b25ee568c5b15595844e10b2a9dc78b2a7505360a695952b4a5662ad4c1cb06ae1c42accc5092b32180c28f80a311862bbc581874d259e) (ReplayFast.packedGroup 6 0x4be45ad861108f21404854870f056e3fda437c0a9003a1b0429584670a5215c488882ef29d61b0c07e803905c21afc22c803701f614244378c871d42051c0e894c71df64b744604c87a96e321a5a5cb231696496c589486f88da21bc53942ef8152142491685090152007436186bf0d820bba534c7310d150bbea638a68803b02a400e92a30f161cec1778509149a437c7d252f996aa2ca45ad925b16314bae6778c8b19ea496c62952a3803a02a495152b18c925342951c509245b531ca8a51a5a61e0e2a526d4c7149922c62e49094803b007417780a91162292e8fb93e10a5922c63c5873b0a123e9486f88b1298e292a8a4c6111fb13e963c58fa49df7553c6444c87990e4e946278efb19d9321e6438c9121fb184478f509588ee16b27d9c9e3145229627d2c96f0a5128f603284aa803b02a400e911123ee14b42b895830a124bdc51e4f95836e0b3c2004f8b88da2d2a78fc6d90e961e0a77dc6d908e615fc84a4c3988e62a462e4944a94570a947d9401d803a02a42848a91298e28aa593c5a90e4528ae888850925ee2b4c515826522ce1b3436c8cf923921a4c1528bbe9523531c97b8b5094fb09948664a69a5ee2b4c51592dd191d019e1b783fa803b02a400e8efb0a51007600e8067114f0d749f742ef81520bbc45391f70a5a15c497c91f70a5a15c474c91112b0603ec07581d1048229a49d78ce894d32d345838b5b045a18447ca8fa30ce23e924b4c0fd00720b82453c2ef0152229c4b4814f0a122774a4089d7a98e2b3a4b4c50929e1229e0e880a9005a00742958039006e119c4b480a903a2007429580370a5203ec2b8947105de00940bb845901d6275c3068241262a229c7c549d78a1202a417781d1003a14a42b8947113ae14ac01b80fd01f6051c167875913ba172c9ed49dda98e33ba4ebcb4d16522d542c784790b624a6c3e0c1d70a790c061b394e685df0bbc0e880a90f8200744eb878f13ba0c043c78509116214240a78a2b07b2452251bc1b707fd27760a7850925f21b344ee49d78152444428489d7146e47dc296857127c2560c51ec46d298e33e251bc9d703a21f0400e82ef0152053c2848a37116244442848a2b27c214b4233846d147a1b34a5086b4947b53aca638cec946f053c3c58a2b253a0b3c51b8265071e0dbc20081b72536076c1168c0e946f531c5694a2ba98e33ca514c265276127769ce86b493af4ebc177495b8b8e141243fc37f080232c40e747c1815214a429580fd0ae200e401b87c105c24be407d80fd03a2051a3e0c0a90a5600dc294857101f603f417781d128e2051c16787c10e1614243c594b9253a325c9d28cf28f830744294857128e214ac01b80fb01fa051c167850929721d64167929d03a23c7a383c7250e4e1a2a177c50905de1e3c45880a905de1e3c59f8301a3ee25bc29642ef83a202a4888850906021c1c00e929d22ce1b3417788950f82531c58047c190fe1f0244ac7310e6a1a2a43fc2cf08020fec0db840510fd1f06a638a6e8e0f074428485290a5603f407d80370d1f4a741678147839e051a180c0a92222142459f91f70a5a15c4ac182ef88da531c5a542d1964a11b4ac18b26828f0c041ff40a98152051c36086bf0d861df43ba895b05a20bbc63a8a39157a02ac65e826505e20bcc16783371c4a06dc0ee8227253e4ac45fb42ef85a2051c36186c112b602a417786bf146a14248b3868f0db228da347c6bf146a1b0c4ec82650a12459c36691c90e0e27fa177c2ef05a2051c05486bf0eea142434787c104ca22543608c7904ca1b043ba95a323922e323e0c6c11f1e1afc3618509157e4a748b387c1059e1b34a7586930e0e1cd41478a7f07f60dc43a695248d1f3304236947319750bbe16880a9028e1b0435f86c305de1a3a44ac0ab2af50bbe1778f8f0a121d143af869918711a3e36186bf0d820bbc7c7850922ce1f0436686932b423a8454942ef9f1e142455c874508da30e2168c1470d861b044ad80a914d62c7c4f580ab0d7e2ccc59b86c1163e3e3c28491670d9a1b6429e8b3508d611d451540a9828e1b04361850912b602a452286c10d7e1b0c66d9575029e520456340a98a1202a444a92dd028e1afc36186c112b60bbc16880a90eea14242368a530d1e51cc52c468f8a125642177c89505a202a40a386c30d82256c34780d50efa02ac0a795010a124aec0db853b03c217e471281fd022611941678f712032149ca5782ef05e205dc2ab94551cd122560a386c30d82256c44a86c11451225616880a9028e1b0435f92a3029e142423693af2aed1fc6390838e81530b443f880a9112a1424460c47922ce4a7436e91770a7a14e41339357021248b244ac7f10152556c16840a98fe2051c36186c112b60b44054944f0efa1de44eb814f2a02142494e82cf1c4a06dc0ed8a91143a4ed453e47f1828e1b0c360895b05a202a435f89dd029e4ebcaa48ad88153035436185090fe22304054846d13bd02a623c86c30a12053c29e80a908f2459c94e86dd0db222548bb85b104c64d5c2c8859323490f661bf933908261d4c1ec8f710785230636086c32a9e2aba3f8c6bf0d8611b456a42d1828e1b0c360895b1f1e1afc3be85090fe20b444608a3d25ba1b044f48a690a123d568b386cd1d430d9c3874a698d821df42848afb253a101c1678e25036e21fa51ecb2513e2))))) (q (q (q (ReplayFast.packedGroup 6 0x180424e859b0b86050c60f85f89187192443dc2710ccd0b46054801d05a212742cd860125e616f242ac6bf0396548442a48639c3a1d82168c0a905a200742cd86012a021afc431801d1d5a3e3c35f85092b190b4600e86012a0202a416886bf0c02166c431d1f70a4e4b542e385bd260e128c0a190ff0722192493242d1803a166c30095010bf202a40db82d110c521a635f886890c71afc284886308da21a458242d19f1e1afc32885090b1247dc293929f0ae20b44ac180ab08da29ca434d46f04ea54d22c4c6bf2502050c2e18eb30946116487f80cf8c9209d433340a9803a3ab4067859b0c0217e405485890a1221a443d95291186278c51382651f66459c34d86cd14ba472450682a521f61a4a461cc050a1218042cd85f90a5e06dc3ded167253a0c6c94f92810286052c2df85c30b8e11aca3f9371021209949ab87bd016121ee434801d1d5a033c2cd86010bf202a42c4887b1462278c132937108d611d42de85d3144d21ee00e859b0c0221a406780a90a1221ec5f68aa1015614f423584750b7a174c5ee487b803a02a4284859b0c0217e40db941a90d302a466f4589836e142453b89f916b22c2c2c4822d03b607740a182e90b8611ac9b8475d81564a7a1d2c29f0d2502a6067801d015221a43ae83a48f4b1a9c51443a5803a3ab42cd86010bf214241d28a4125aa4a7472785c7059e16f4235849f26e2480c12e87a5070a0a7c326825a8ebb166ca94875d10f618042cd92f30b7a11aca05937111531a9c1328a8e90f72aec5eb475d8b3618042fc81b70eba4a02434c01d25e63e3c300859b0b7a4c1c22c8063225212a23aec14325e616fa054c01d0b36180475680a913e218ec3a288692a52279c353875d127e1962434c01d1d5a142423689f322ce1b3431d89e910d2501c4f348699f1e1a4c284870f054a0adc4ad94e08153033c00e859b0c0217e405488692a522be458186a70b9e40b2434c59b0c0217e40db95010e7e028c284822d2502050c2df85c30b8e127c24890d110d246d48b3486991862c54577914706fe4e745a940a9836e1424431822d253e4a0411781430152459a431cafb14ce1b5e05586b98a7a077c180c46b0286170a117cb25015629c2067c0cf045e147c29086c3003a18042cd85f90396540475680a30a12239418086d7182e248c35c46d78146142436b8a5910f61ae2180c6c311ba2c2c18089f8874b1f74a948868819f08bc28f85210d860074300859b0bf2072c0db95011d5a23941d28863019e028c28491670d9a1b64387836323c2477c03b86931231033e36180a31226033a431c59b1d5a1b5c96a85c70b9e454450f46d78d8655ca1d2c51f0a421b0c05183a51152033a1d2c51f0a421b0c05183a510c6033a35cd1e1120e459a1d2c509045a0e94916916727b646d21d2c6c306fe5572180c6d7070a5572117c6c3003a18042cd85f9036e5404756850906024ef41178c170c761aec8b382cf0db2554c60e93710d7211ac5bc85c306e24f7a117c6010b361424a0a941b141a296443e94450c2e0dc4203874d223218ec94e86150e460e341d28429062e04ac117917ea83708b494081430b7e171c3188cdf22ce1e0421454158e7e166c284837f282a0b3c35c955d14291ae61bf86010b361cfc3aa8f990e72149c32680eb0d7243faa0ad29d295e1aec682863726a54ef618093bd00394fc62e985bea7b7171ca959306a7af4ed49a790d0a77b1b0c3a286012a023ab42cd87610b8e16f498384590286018c293839121fe03ac12e82dd0e260c229cec75520294d3e0a185c70b7d0c0600e8ead0c02166c2fc81cb06024d3c5818f8f0d8614248b3929d0d9a557c16794db112a0fea9a7c1cb245a3e3c361850922ce4a7436686d9059e536c1fd87310e6a1a2c4f9956f15e148b64f8956f15dd0c06180837f003a3ab439f86c30c0254042cd80a30a1222a4236922d16091ae63898fa506110c061bf86c3003a18042cd85f9036e3ab428486b9060148b63aa8f990e72149c32680eb00761c4ca898fa58c02166c525c06500c2170a35cc37f1d5a4a74167955d13d90c0636189f1045a557494082cf02861ae4054c5bf0b8e46d200ec01d015232aa177c6bf23ed02a60548fa505de1b0452582ef1f4a48b43608300a45b0bbc7d2878b003a02a4a3986c127c214b423284672546142491686cd22ce2fcc65d8ba1080e4e42916c6c11d310bbe054922d05dd4c3e1f6836705894be635f8e9885df02a429480fd1f4a03ec295846508ce4a8c210803905de0b841fd873125631e2ca1942ef8f160bba951c73b06fe1d4c39c525ba5620b828aac78f22a948b629485711d413a9e29b8ea69fef1b0ca384fcda77a109a7d2c0a91f4a3f347fb90a98d7e444432295830cca15c4246852c9fef0074284846d19513f3635f91f70a553ebe21083fa9f4b00740548fa5195e3ebc2848fcc9f9f028c07e80fb0a3a00ec210838707f53f3631d86bb059e184496c9145036e3f2e20283fe9f5f444496a85c70b9e44a461b4fa5803a329a460d51d07f521be23a865890b31d1c67042ef8d86216200ec01d0d8602a4360852901fa14ac01c82e1004a1afc146845908ce112c2b891110a120bbca75886f11822774643847913ae3bee1328fcf1f963f347d7865f09ae0c6c9a790c510762092643d4c7191523065a68b551652) (q (ReplayFast.packedGroup 6 0x1b0424e89018c921992347c0a906ae00e429680fb01fa00d400e8923044a1424117868f167d0d5e00e80a90c0e1b0401680a306ae550486789fd01862404a5349fd803a028c054802d0d820d5caa090cf0c0e08944728aaf10ba16f42e185c710fe54a44fe4aaf8d82181c051802d2a82433c48c885d0b7a170c2e3887f21a22bba43fc37f10fe04c42004357803a248c11280a90c0e1b0401680a306ae279c54d8b1514e6433c95385c7155d29ce3038a72955f4b2c284863b13ce248c016929d059e3f3c2968459155e504a58acb4916063a4c5774aafa596181c360802d2222028c28485550b86057c0f4803b08ce385c534ca6914cd2a6e30386c1005a028c1bf8a67038629c48678a73817e5462538c60701464b2c01d84590aaa07a42e14a6788020ff4529c32d05c1279e49186070d8200b424e91f71452279c2aa852d06fe02fc7e749e78c0e1b0424e91f7145215542968401017e070c87f4357803a248c11280a9005a028c284822f167e459c94e86cd059e279c1ab8737219e49842004357803a248c0168357093e11647e7852c93fb4ffc35389f3a1a22b924f3c509003a248c11280a9045e2cfc94e82cf005a279c2cf887e93cf0dfc30392d50b8e16f424f920308010896054801d044a248c294852b08b211943c789e70efa54ba4f3c78f0b8616f40d0819b25a1248e39f86c10c0e4b3a1d2c73107f908960548225003a1e941d248dd8afe18ba3d2c52b08b2119430489de8b131c849f943a58a56116423285290ae2007446e83618d864f0c4ef422586c2007405486c1044a162449189e70c0e00b488889f3093e11642a28491120214b42b88e4f074a1e924f9c7450c764444284846d0d6a1b344f989fd17fd27ce42887608f4b2a6c3d28bd893cf18ec30386c1005a1cfc051850922ce4a7436682cf1c9e294c96589df08d611642a28491120219649b8852d0d4e097413280fd01f61ef41848aa693ab240416e88a693a70adc3874589803a181c360858911ca21744ef88b98e6e167c4f388b90801162631d801d0c0e14242c48a1313a627cc9f9826512b71c8418045898a124a7416791670d9a0074303802d25aa171c7e6840513ce0ffc1fd9261070a480a1b0c01d01520d842848589180e18448a2840525b24fcc0db871d115322a41ff45898c0e1b0424e874513a90d860548225003a1b041b0858912472394453458981520074491895b092216224add11112b5248e3a286070d82127451491f70a5a248c2b88a538e6e55624ead32312450d8600e86c1005a44440518a532a8223943a289d50c0e1b0424e855506c20c1413a90cf1245294e00e822f148128a68fb951724b5289e32687bd07f61cbc2108a1d85521a52480c901254d1ef601a8385202a0fec3aa8420844b02a428481d1044a18ec3de85290a5603f407d8037142b051c454c2cf0d751ef600e8225015214248b386cd1de614248b386cd0c7607443de89f306ae11ac2488659115219721abc6070d820d5c2aa49f38a1216349f98bfa86af170c02d835701891ef6284863b0d760b3c303852f03a244bc20289e7146e1ef24f3c7370b3a167c678840293bf16f42e185c70286218a112c0a922220894294852b13be074407d80fd006e051c22c89e712b527a638e90dc93cf0b3c36185092811277e11281d111bb14ac01c852901fa0b8401b80fb028d08960e89111003a1b0446e82251232275642e895b8e8a1d842e385cf09fa311249fc4ed09ce136c842485d8d82151442e49198d825582489c5550fea140246ec01d03a2444411785890d731244966458995763112117c6070d8212748fb85550a5a03f407580fb24b6031401081468153007439f85090b36180475685f9036e02a496786c30d8208bc2c489f9165a1b5c53b4589845e00742cd860101521cfc96786bf0d863ab4284858913c62964132863b253a0c041678371267228322c4c22f003a02a42848f550b110c061c783010cb916262cd86010e7e4b3c36086bf0d86142456c8c97015616242e992b70b79162664b850918be15fc29d422f803a166c30085f9039602a439f92cf0d823e3c35f944f1d5a028c2848589045e11b44f9895b13e221a435c89e6845f16240548509003a166c30085f9036e1cfc96786c30d7e1b047aa822e8d73171ca42422f845e1ae459245898152007439f8601259e1b047c786bf289e1b0c2cd85f90396540475680a30a12244c48c8589143a43b449f88dd12b73a842b886e70a4e03fc22c914a927f1cfc30092cf0d86513c36095010b363ab435f89190c761d14132865d08d6248e96185bc8b1311b44ef863b04ca4a7423682cf0cba4ce42358589140d24663a286010b361cfc284846d14a628744918a04922702a400e873f0c024b3c36086bf289e1b0c2cd85f9036e540428493d7122628747aa8a850dae2e4a489c73f259e4f5c23686c10d7e1b0c489929d059e4ce448c959d150d248e9da934f0ec124665ca9593155d244e64886d715a923764ea86a708ea502a434c6010b3616f4983845900c612a22c4c5c305a3050c9da40a9803a166c30085f9036e540475680a905a22374284891910d2285443485090b12244a48ccf8f0d7e14248fb85270ae2560cac4958b12261d7450a48dd803a0b44054849d29163ab4284891911ba285248cc49d2916244e2368c1c91bb) (ReplayFast.packedGroup 6 0x1e942f385290ae214ac22c846506c200723d2c5e70d7214ac01280390a5215c4054801d05de0a343d28ea10a5214ac2328467007203f417080eb004a032422c844b0ae203ec88880a30a1221649f094eb25461df421085bd06d617440db92d925d5216667e8adf1a1232841328efb0c223a9c7ec47a58d7202a42f3852b05de00e429480fd08ce00dc2b880fb2222007405187a5039e0dac534840510b233bc7278cf490b3216442ec6110f0d1ae6054801d0bce217435c8ce893cf171c2e7915118911ae688892d50d72279a2f5c1670b89179e00e85e70bd623962ea932e8bd7007439f86010bce1e2c472859b13d217e40db8ead015217ac4fe8b0713ea08b477b49fd8f1618042cd85f9036e1c4c52a89e104ca4724ad18a0893d3179c00e8601125f1b0498a4713925e18042cd8c130e262a74132838f0e3e19742ea92e2925f4a04389c1430baa4c1a2f3c01d0c02166c2fc81b71d5a02a439f85090bce1c4c96786c3125e27d459486d714e924be300859b0bf21cfc96786c3036e3ab4284892f1942298436b8ade925f180439f92cf0d7e1b0c756892f14aa27843a282650ec2171ca4e9306925f18042cd85f9036e142496a85c7260e16f40a1846b1902076c316853891cb1b0c3bf45eb8d7e17aa389c0a9003a3ab42f386010b3617e40db88e50d861c4c6508a6118424a040a193070b8e174ca3f857f18d11c4e300859b2a023ab496a85c7260e16f403184590a4e03ac87f871305ba0c1c19b8a452ae23002472c01d01523ab4300859b0bf206dc2f388e519422984610875d15bd239600e80a90b36180475685f9036e179c96a85c7260e050c522928103be2fa40558a9c918315fc9a2485593ce1d822f3c0a9003a166c3008ead0bf254a449c851f0a42540405185e710aa127c2a2803b070a23044728b5516c624bc58c48e588d6166c39f88e519d2279e2e78c4891cb23941ab92d51a122b7c4ead5931799239696a8d0915be31a4686826526f5230636081cb23c254841834855803a02a475686010b3617e42cd86010b861b042aa80a50b7a171c0a181b703be4de22f3c59b0c0254a449c86c1093a2154a4585c30aaa016c06280e902360c06379870e815302a43c5801d0bce2174294857106021df438543018bce0074054885d0a5214ac012846508b216f42e880390ae24be49f086c3051a03f4233911129d64a8c156930f0a5203f4295803905c2119407d80a30a1210841b583fb036e0dbc460830125b22d2a180c63b2a9e0c0496c82651599230623692d919d922e63088cce90bb1b0430393e10a5a1194a9845e7803a166c30080a90bce3e3ca9885270ae24be442e85d510d121763c585d121d63ac428245e7803a180439f80a90f161b043bf422587be523a0a6c26526e102a61128b4701520534295845908ca007434780a9029a14a42b885e71fee14ac01b80fb01fa08942848147059e217494e951b192e285430889e890bb02a40a685290ae2179c7fb80fb0a5600dc07e81470d8611642338465003a1424335825d05ea1c443bb85c30286503450a45e78152053400e85e70a56119422c868e90a70adc34947bd84ca0c022f3c0a9029a089429580370a5203ec0e782ef0072119c2b891110a1229a43de88532b12562cace90fd14b90536112814d168d08be2c693f2829b053411780c30d82007405495410c0e00b44ea88ce845f053400e89230d820894054802d0146142411787370b3a14b407e80fb14e6433c42e85e70842230243fcbbf080e303a2f3c59d0a5a15c439b858d2222142450e85e71f2a4a7242ec0a9003a167429685710e6e16344918225222221748548a1d10fd217600e80a9044a1b0428487bd093a28a420081b70bcf179c429422f9246181c284885d045e21fc31d88a70b120c041328aa11dd62a32453cbbf2b262b4a43fccf3182e3bac5e3422f93ce0e14117485d8c0e1cfc284837f153608bc1ab87bd0c764a74167958b080209940db83012a4e214e2368cf88f7b11b468243578eaa193439c422f8c0e1b0424e8a290b8615540f48400829b007430386c1044a02a4284814d045e239445c885d0b86050c43f88a70c224fcc96c8719036e3f2c3c3422f9246142494e82cf045e16742cf83570a5908be2848923253a0b3c016873f014608bc429846b093e11649b8852d04ca03f407d958b0f7a3f3a429c9230c0e1b0405185c30aaa016c8ad80c501d2214c48cc42106d5229e9da8bbe845f142494e82cf22ce1b34888822f08d64dc413295072b1508be303887f0b8505360548225003a1b0411788e51172217430385c3028621fc48c814c845f00744918225015208bc66f42258152089429485711d4202a411285290ae23bcc05482250a5611642328037007214a407e801d05c20d5c347c609294d0d5e07d80fd028d089600e892301520d5c01a80390a5a03f407d822505ba229c0a3422581520d5c01c852d0ae203ec07e83850046007449182250d8200b4888873f0146142434789fd155e12442368a27125e2c5a557c509070a00e4296857101f603f430391110aaa2c542c6872f0e662abc5924b499ee20fea592d3f31f152c561c285090b8607a4a8e840093fb00e429680fd014614243a289fd169218443c3840525b206dc1b54a27944e3dc43494aaf8d2a28747b88fae943b1ccc3978a1c93fb))) (q (ReplayFast.packedGroup 6 0x4b649f981b70e3a1c6435d8787144b0b3c7e548b79d5a444428488b7044a101420e93971f2211b42a08ce2916f22dc1bf86090e7a14243c8877f0d8a14a429580fd0072119423382e11f321ce41fd8743080a11b43c38a158c2233424b4d3ad0b8522de99c88b70a5225a429548c18e66285245bc49d0d8a28a499c48779f221a442b883330ddd17d62028540844b1d4c1bf83fb1ee208922f6c6c5093a4fea2f5c5d50bd5150636886b50e2e1e12117cac706c208bc2a08713116e17b42fa8cdb04ca21dca51814f071e0dc45d8487787b221dc0a788c1071e172ca6b4877a99a29822facd0729c609941c7872106e216bc5e585cb07b234422f6c361045e150438988b719b609946738a451802099419f91c921820bcc16780a50bda17d4a008a088beb0dfcaa584028bdb472497b889d036e17d467492b314124a8c31b865d08ee11e42fa92a308ce1d4c1bf873b039a17b40518877144a28bc52d835707ba00ec3b58775092929162849401149922de6648abd147232f413288b72a0a0f64a088cca916f2fdc19f88b693bb101451549d7814615b47c780b901fd143e1c782f1014a143a42cc143044e07ca389c22f1956275c522846525ca0d842a0822f0a121c4c42c89dd08f2321a4ebc60b13ae071c71b851f0bf21cdc1fe8a67065a00ac05c940326de07cc20f81432985275e2848361045e15046558ce710b2275c4ee826508ee2274a638cf52a2a314ca6391c917760f7c4b6c5d721e121662a0822f0a12275c888850913ba09948e4865d298e2eec52a86372aad16263a8860b038e38dc28f85f91ee23c6c399868c8a8329c442c846b045e0d84284854114e6339c2848589029e4bfc4b6454194e2216411786c50a82124c1b08a5d298a11aca564a5d99922af451c8c3d0b0e469c6658a5d045a0cfc21586330f021c0a538c85908b208bc1b08a450d8a566422c852d0ae2444439e86c521be124c284871314e22aa43c6930125c2531c9ff86a918a52aa622c852d0ae2444439e86c521be124c28487911f222d2c55489d69697302c5ed8c1921712aa62a2846b0a120cfc55481430b66531c2e48c52955356547104a71987a469c5384a458a5618143b48e3694330cfcab849e184ba19a242ccaa9045e0d84284885914e6339c97b896d8a122784522814f14320f64a76896d158d27867c7850913c2053c5a58a9d12da2fa25a5c22d03c22b1c0558c8094332b7c4b68ca093c3278450c8a61145e0cfc2c187030d9a1b4c7c88a5a94e7332455e8c75147225b62c180ab0a7521661b0822f155225b430186c510b229cc4858ce894e708bc554896d0c0632ac36294a9148a30041168a7303c12c963698add867e1c0a52ec90b17ed216636288590b962b7436293ff294a1a7452e814f29ea296a56ed4e32949216642c8cc895630974557c6450cd12aa64b68a5f8c0a38dc3b486c52b3125b61b0822f12da297c2948571222214243898a7125c23e4452a4a7199963e444ef4a5f8d8a14249fd871314ab277ca638cd293bf32d458a8cc292db08bc88892d50b8e172c2e784fd18792166362915725aa1a7452e85cb29ea330a389c96d19911b5e01d83852029150e2c1947e845f08bc75686010b3617e40db873f06c2142442c86d713be11ac2a186cb0b1229c4423871319411626517884714bd150e23586010e7e150c248858914aa1c4e994871294ab344456f8d092a6e51222c4c9e114be29542c48a2493bf08bc300859b0b7a170c0a186d710b21754460cadf2902342236bc361045e3ab428486d708d6127424b88c1108e320236bc22f1d5a18042cd85f910b206dc28485bd13be291455486d70baa2b7a554c5d51941277e117859b0c023ab42fc88590b36180436285c3028606dc4ef81df14e702942aa49e785d60e424efd52d14c121661b0822f1d5a18042cd85f9036e142453989df08d6279c5388847192621645584a71993e2b7436b8a5e93cf124453889e727fd29ce1b0822f1d5a18042cd85f9036e14245398aaf08d6125c4608aa9108e173c61748c1993e2b7452f88c118cd2abe11786010b36277a554d3ff0d5230bc55486d7144929ce300859b093a277a52ec6a90d3a19943228c60938712743628900845f0d8452e89c3045e14ac01c8025051a334c6738cdb158e29cc640422f845e1244235836114ba270c2848aaf19f62b3c677858918a52abe9f9871d19b62b1c132865c8b130994a99422f8c0e0d8452e89c3045e170c2de85890baa33f22c4c5c7028614242c4940f0c2218bc67385871891162656f8d0904ca16241c7422f8a1208bc66949c39386127422c852a938744442848aaf0a5214ac07e85570ae200e466982e119ce270c7c88ce1162b184482c49c395be270c65085830c224fcc96c853b203e1c642cb80a701561e843c34aaf99a6181c54d85c3028614247fa93f295371b149914a7194e21a8c3548c5a94e3341c3538c6694bb0d8452e8a7094e709942c1914894e3339c56389e919b529a62e385ea94bb27f4295846508ce1164332877d13bd27f6362849d13fa289e3328a158c0e12742e186c5005a1cd4324846714ce14b409880fb14e2073a4fec6c5093a4c8a4fac271219d27a6132940490b309949b947a5893a1ae6362866486c30d840548b4286c3179c35c85290ae202a43d286c306c23a6467443618d72) (q (ReplayFast.packedGroup 6 0x1d241d14f8b8e6a19245334a278e72400474c498587fa0ffc7c6838511651d963b28b1d0b922cea3b2c7650b9e2c3a0f4c5cf17a103de362860b03d2217c0e389010c4621ec250851f2522168c07b80f1091a00ec39b8a26920303b4526487b8a3e152a42fc6c52b323ada2f3c5e7149a23342f341e9845e217c24985d913c2240443d81e908663e2a0f4c4a10926123430586c5045e3e346eb83fb07fe3a640f4802d13093e2e11d8faf04763e2c04f80ed01de03c49494faf80e201cc0d94f8d813e009c7aa4d479a8e3e34657487b90be21ec48083eb0c1608bc2498fae9f4342cc7d0862b21753ebe2ec8fae94b700d42d28a5a9f673a641fd42df8056096c16f80fe9f5f08ec0f99347035d375e6eb88b391663bda480c87b045e217c2498fa7094212347d78fb312023bda7d9c09f01da03bc2108f549203055c24686c500620e144804faf8c161b1439e8e931d323bdc01a86490b4a1ce43ab827128dd3e2e250848d1dee1b1401a848d1d5b09c496d487b90be124c7d3887b06fe393c24686c502ae240648092da9c9f027c0188a66920312842469115013e23761388ef690f71284246860b1d263bdc32486c510f521de016854a90bf1b1442f86470cc9217e30586c50a961b143058555017e027401689011ded08be46e913910be127424b860911ba2fa4756822f0c3621dc4608f990c12059c2ea8f8b0c66089c0fc9393022e393c0da83df268d237642f84a3092e123c30488dd06f205cc749839b04ee3bdc7d3c7dd1255237642f88dd1d5b18242cd8ead038e17f42b78cbc9f33160c2c38b0c9f2318445a648dd90be1274117849711b93e2e304816722664e4c0fb4e1d836e29c65338a279bae100246ec9f511822c8446e8b1914d22c4a4facb110b9e2d1a46ac63f0d9e1ada42fc6091c3a217a466c56f0c452326348868b05461bba42fc5eb10bd21de46088c9119a1d448888876919b2cac5a78b611636144c64f48c996562d3c5b08c2f16b923063088b3c90bf059c42f48bf89761a4a459c0f505c1217e304885f144e170c3998c930b3e16742e285c71d2608bc33488c111662d945b18b51165a144c7d348b38b3a1ccc39793ff116650ec52a824b0506433a459c8bf050622ca45fd4fb0d522c5a459c8d513e9217e30d822f0c121afca45885f0cca19b439987350c92191c2e191150a56057c0b88173013e00ec87f80f5117e22cc46688c90de6184436c8513215d2306145912721c6069c07280c903f1217e35f860914e223041b092e906f209dc1458173222a217c2e14f5587fa0ffc0508e989df7027c05083fe9def3a6401d81c314cd3ace07593929d631dd43334ea78a26211a74cc385070e00ea749c09f013a07da727c23903f2045c0d64c1f86460b8254dc2830cd1289e30486c51536170c5138c1f0aa5289e3628a26845f18241178e1d8b364ea475681c70bfa15bc52686229c2f1b443a68782997b1274633c4590a4d29a62898a2894b71cf41c286490e7125a6289900a8bd718242f5485585621daa36bc60914d108be11784a3092e123c24e885512d2296c6338497197a33c436b849719aa1b4437f8c430b8e1a7c66b8cd107e243c236bccbd092e1b5c678c5830afe315236bccbd0946123c23586090e7a14fc31a80a5044e07d40fc809f038616dc2dc8cd50da242d43748cd70ea250ec36b4cbd893a31ea633c6111452144c678849d1905296e304873d0d7e2fa49678cd70c2228a478f8513193a25545f68a5b288a2e6a4b4c855045e125c24e846b12d2334c24b846b0c12184465e8c670a7e18cc052822703ea07e40db814319db3fd42f14c678b0615fc6334cbd893a32024b4c60917d2328467e8c690c2215fc29f8633014a089c0b381f890ab08bc24b849d10aa25a4554d2d50b9e310a52ec63f0db24d0c8ac49699452144c96a85cf184d21563a28854845f25a465e8a5d045e335466986d119ae31ec56085830e060cdc19f8bfb0f1a4c6a117c22f0d8a18242a9809d017e19944be8aa894bb182439e86bf29162fa49678cf919fa18fc36c9391080a297443f4969997a08bc6768611223a25a45148513190633c636887830f121c5c677c719080a1adc2f18a37859e28da4b4cce712d2160c64049698c2218244b485e3036e18cc31782270b8e07cc2de81430e6e0e341fe871b2a3d33b630886090e7a1afca458be914e21dfc6768a291e3e144c64e4ced8c22182468694990e9651143c38bcd080a0dfc1fe81b712d2178a65ec60914d24b5264fc57f2155324e30481670ba61712643c755054a19143464b5596aa178a4b4c58d0e4225a2617c51308d929c635f8a70983f07a45394be98d7e4c525edc7552b2d2d560db83fc96971cbc2da91229553182439986490c8e3e142e145418da2144c86d85410d6a0b3c202871d07fe06dc86c4a718c12154c53981e914e129ce33295850cd929c6362949294bb1adc1bf933e94b70dfc35f873d28de19143aa91150e72027c86782a914ab1a443468575098108be051822f0ade26cc3108a4d81f2088c1b5422f871208ba522d511173d27f636294f493c31cf436290de90ef191443b48b7880a0892117c361045e22dc75686090a1211b45148a450da227f435a852b0c6e1c7c23284590b86050c4f0838e948b2ef467b837113fa19141c5852b04ba11643344a298c22) (ReplayFast.packedGroup 6 0x2b343a586d90c7e1e1435b8405059e2f7c1ff4acd99ee2ee460489a18da254424beca290c22144c78f8be7288a2e5247fc22f06fe40b40db84af1286268452e8cf721722b32478c58315b912be514861129ba144c78f8c7281e72fdc4c288ff045e3ebc07981b7013e21dc4be848d038606fc36284af0e6a3a64333956d11e112be3628faf1bae0fec21080f5095d25f630894dd1e3e53045d1951117e923fe4c288ff01ed21de7d7860b0d8a21dc7ec48ff8d8a0dfc53881b71c9e3ebc1178ca1196623fc4be8fce91ff1d4c33292a308d6163447f85ac996729746594ca186fe393c30889351f9e178c2c692a297ef03dc11786bf17d21e2c3058bf70ea24864a45946f0ed6175c605c0650c8a129c22b82b10d212fde07b8be90c16261411789b720322f7e0db89df17562feca8886d919a12f2ea88944522324fa412f86dd0db6185ca3649df94525374308851317be51145c6498581ee08bc91689df162a1d443228bf7240606dc42c8cfb18162b3c8198bba90b3163c30889850eea1df489185c70b5e21643184b2581ee1d4432286c50c163ebc33293b31f952c5607b87510c8a08bc39e837f25462c5481681c3164a3ab43ba876b044a16941d792690d212c9632292a30ea208bc77b92ec962b0dfc72786450d8a3ebc65049dfa45a08bc67a90c913be2c9458a8bcb036e33ec6058acf1f1640ce19f9032979718445e550c9845e1b147d780f3036e027c93090c881e71b145398fcd091a03ca67ad22d045e496c81681b713be2c96a6e8c8b19f633d46058acf0b062c9292dc37f1c9e1b147d7925b24c3124c332898b1f9d496e1bf86c514e206dc11790c993be537467d8cf51816314c567869f219148b611789b7203206dc901cbf71dd753746694bf7996a2fdc7758ba4a3ef100498e83fca36b1d2c62350c9867e432438085872135306619f870097972f2c3a6944518321e0a5e5cbcb20b22f2258acbbb17962c545e4515b85d214f289ec1a7255d436635f958714e140ce1b891c9085a0e3412e82270286199c3be81f2a05b0dfc3a98a670072296a80ac33d06721f1a1e4cf8b0792405280ccf8b0d7e2616538866706de551a079c0f301ea10844c2485f90be183c49a8fcd8c161b1453984a127663f3277bc7752b3d3ab69fd84890b4932867e593fa91ff171c89e44af9d5a3bda07bc22f01ee029c816841111fe2cb459d8b650b063d0425748ff845e029c0e380f7205a10443028a5f0c1e23fc65088ff0b9618c248cc90127fa03ac31148ff966e534c59c441181ee08bc053902d038e24649a88a5f0c1e40640e38f8b0c0a33a48198e17082123f6284853a88232e6c47e8a8d11fe160c36886330f121e0c38182010e2e0d04208850d0d6940ce5e7912b1e3e1d342028d0f0f060ffc1fe86cd1ee21cdc39886951f1e17f2650c2272771246680c8918895f071c30286350c5e089c30781f51c4a12bc2fd491981ee08bc053902d14be183c48c8c2118461b443c4840521b1246639e86050f221dfc0e389010c1e40cc8ad8ca10b0618cc11393fd01c603a448c4ca19736101c650515ba88a2f3a819c1c71202183c1bf840107fa10141968ceb1942160c674862315961b440758577067e0db48194ca1994245463688788a1730cfc2c186d10e0540b60e386050d7e40b452f90b90e6e17f48a5c2ef226f15bc29350b988020ff419690b8a033029c07b8a5f0c1e406286cc1c712020ffc050913706d540660e38605228a10141ff83fd0e6e0dbc2fe9019071a050c8a3502d9f161afca2f8a710936122439b8385070e43fc29385fc94bf071c3028a5f0bf5405698492ed0bf9322616786b698d329a458f48438d7e0f265388a73070a0e1c9f640a781ee029c1e48cd68d5b210c3564b1d853e1a421e4c3c919d24e9464243c9845e32ba053c0a7079127ce123879b100a0b521e4d2f70791268652e8c08928729746444941849a307a1e4c22f1949029e07b80a725ee0f2248ec1b729b9237635f946e8d631afc33645df87d606d21e4c3c9045e29a465543c9845e250c4a08c750e8a18443c18f1f0da231cc63b948b0d7e126c24488dd28dd029e07b80a7045e1d942ef8b2d163a2cec1e48b508bbf029c07b822f205a1d942ef89a10d620f244f946b1a1a22b9a2efc0a7045e40b43b290d115d1029e81680f7014d14e628985390a7a189c174891d0bc1029e117901525ee177c62b8bbf19fa26944d48ad3191e1724239857f06e216b42d9853f0c5e14e438e85910b26054405385630c2e0e2c12f82e90f361adc36e87c48bbf53742ef8c39274a31a22efcca1173628a43a6861106e2177c3588782a02b405461b8abb1971405680a90d8a1b7163ca6e944b0b5e06dc23581431f164454533866b00461df48a3502d81ee40b411790db06fe43b48a4cf8b222a299c0118039094e19a28a3c1f303ee046406450ed836e537466b50db997243666658a6918f143062c790d8a173496c17090af804600e425350ab80b20b1a854c513202142165ea847317c540b61179000a03f1d8438c85aca0171cf48055015a5aa173c6128c3714d230f2805c64526a540066a392d49feb0a0c3364fd98cca3f3e32486471ded3f2e2468fca9f9b3e2c36286650cce12341278ef69f9750ec46e86669f5f182c36280bf28d533262e48b8a93bf277c6644f8d86e2)))) (q (q (ReplayFast.packedGroup 6 0x71c3b485fa916718140e392e50bfa2404466476d8e6e1cbc3ba876d10bd22462eb9545112122b60b180bf03ed2246302873b0bae224498a81c7110a1cbc39987371c9e10041fe91f71ee20cb407d8233149a1bbc0fa85fb0d1a15141a084fc912318140e3885f0e6e1cc439a929125ca028c29085491d1e289a42fc605038e393c8fb8233149a217a442c1c725224b9428f89010c45217e2fd854903e9210e31d86b68b4b124464944af80ee4882208c69b266903de5338401006a03da1a0d269099103de01c85a5271d00b601681c7082203dc42f8411005a071c3028a5f120212bc1a091f70e6e18de46685fc895f297c07b860512161e340e389010c4603c407e80eb0ade0dac9fe85fd08621cbc3b54411805a071c1bc8410886718140e38417086610c43bf93fd01d622443118eb6882344540b2839a874b0a041f2910084ef10141678888814f1d148698760805b00b43ac80a7045f0de4079c3e5265900b601683a501e608bc24989e11f5e1b1413b8637014d08be0168ce9074a03cc117898b095e2d0a117c3a501e61ab47c88b2916c2160c50780f316c229d45838add0da62d6ca228b1515e500b601683a501e608bc24989e11f5e1b1413b8885014d09de3c68276845f00b41d2822f014e323c56989a7082212bc67f441186f21b442c18add221e303a117c0f30d5a2cf2016c02d045e029c1bc910e845f00b450783a4805b0e94079822f0c16124c4f08faf0d8a09dc05387910a9600b4257427794e61994336809f038606fc3238fcf04ee230449a422f874a08bc42180a7082231e44bc85131f2e12bc66644119086029c30883a50b1e104445684af21ba2552208c843014e18447cb8513082122b62c790dd1945210e079822f0d5a31a42c7861121ba2c82356c3790d5912be1bc8e4f05163f3c35f884328be12bc33348778ade14a2356c3e7256912be0e191b287a70a0433443a5874a029c1bc910f095e0e941e980a7045e25943564637938a1ab2257c3a5014e0f4c31b8877095d22164d386ac90ef1f74356c3790d8a29c40e1828b1c9e3f3c3328667091a438a31bc6c506f23874a6e441197da51144428b9a87a708bc1d280a707a618dc208861118ea30f4665857f0b9e18ba31bccb9186e173c8688885173d10462088637157631e231bc6110afe351c317441194d230921e9c22f074a029c1e986bf08224c04669858f06f20a2c72785ad08d6199449c8fce88230e94053822f082212bc2e4837907a61afc976863720163a3231bc0a706f2297467c90d1110a2ee2257d2f718ad104611783a5014e0de448e914887a70de48a481b707a6537467e8c53234e33ea1e9c379229206dca6e83d319aa469c66b43d398522a945ea8c5519e218da1d2c3a508223ebc362860b17d24ecc43b848d07a603cc11784af14d62cdc5878b390d5a2bf2257c3a508223ebc362860b17d24ecc43b848d07a611ac07984af169a29bc5a78b1316021ab62c386378da22b72257ca9101e622b448e8fcc87a71b146eb83791112100410d81c304ee440496d83d3005612ba13bc2770c6e438a208c22f082203cc3569139163d1ab62088c7b08220e9407986ad0b9244e457d8611288a436c1bf8ae68d5b03cc89c8b0c882303cc1179139082118dea1f84af86f2393c01d88b301ea1084444428b82de0a2c1cd4411967a14bc2088c69166d104661c8a6916310e96079822f0f1a278489c9457074a2b9c5918b290c22104470b8b2a88232c7c48e90d8874b2cf41d28c39166e144c6ac891123f50e9658c85131f2e11b458d8911162d03ce1178389082203cc3c689e1074a071cac38a0f22910e961178389082203cc1d28a0f0f1a278425781b70d5912be7758caa874b0e941178389082203cc31b84af1f164f241f6932f0e62445453384010cd2094c27d82c8895f06dc2578ca510b3144c96c44af836e12ba31bc22f07121044079878d13c21ab41c4841101e618dc5f481e70e870fb49694637836e08bc1c4841101e60e94a2b84af11fe15044a18b9e895f43049e487310ea2297466843a5845e0e2420880f30f1a2784a2b84af18ea2e5c645874d06e218442c787230f0e18dc20294dd036e0e9442c44af8f1a278448c9457284612bc47881b70e862e344a1d4bb1c2d1d0e47886d118f63e2c30888590e861e0a48cc78d13c2436435f809f036e070c25793fb28de24443a88065091250ec52d803a92231afc3a8948b28de302c9e344af895e561c4a148ff94d232da478cc8d21fa326a381c5830afe30fa356cf8b22920dbc1c6838b0286097433386690efa451c1e4c05f03ed03ce07b822f01e618140e38a5f0c1e240449a8fcd068247dc39b87310bfa028c1e4877512321dac0d391228683071c07b860514be183c49a8fcd06fe1d4c5338a7100461dd448c914703321daa079c0f7045e26145fb80f30cde19143a88b15164a0d02206c77528650d063ac865111fe25f44ef86d1258a291426588f1152e2dbc5f189110e9a385c2c187850c2e185437f8703081a0d0435648f1aa222a0c4788b90948b1b445228a9717aa2f8c84285c90b0e14fc2d687030e3a0b9c35b4a45aa222a0c5c8833f19e21c0a4efcbbd15a2268c6068371179647224beccb717e21b4452248ff93be28a430881b70a26216463b8e17171903ce5fb898501ee03cc47f822f12fa) (q (ReplayFast.packedGroup 6 0x1cdca0c80f716c62bdc31d874d1166466c5a8425987d64b4a054c0a913aa08bc07b825905da33f430894dd036e4d441fe82df17990bb607b81d108e24ce4167847d12720bb223ed351036e53745a844718c7603dc0e8850f04ca24e417682cf12aa2efc1b8874d164e0e3a176c26526e211f423884770c764a7435b931105da1b4436d8107015e1ed43df87df102620e428b858b0c22537431992150721143e07b8b4685bf10148954259838e4d441fe840504b22d8c5e682650a1d09660e38401059e0ff42028605168e21ec94e871b0a1225e2054c0f7159602a407b89d5045e09641b7837f1362269ca6e81b70b1e18ec42f87230c1628a4442874d0d6621ec57b425981ee33a407b89d5045e02a452e893905be217c6478c9d110a53744aa87550d9a06dc7b8868d04b2299a16fc0f713aa02a487680f7045e02a416f493994d245dc1328b5090bf269c49c898a85bf100416783fd080a182c66b86110f0e1c6c43d8b46815302a405cc737116502a607b8ce9038e1004533802307fa101407b89d50c0a02a43b491470c1e050c64284790f0e1c642d840a981ee08bc72781c707fa10041678a67005609647b891150c0a02e4054841f05be147c9488eb721ea15cc4218a1d0db23392054ce4f0c0a071c07b91f710be29342fd8ad701521e424efc6c10aa9143e30281c70e9a0dc42878787059e183c71245e78f1e179a4eac0f7195d27161d18427051e510a3b1c5cb219a512c32b8762936327545b149a7914e2d424c5cb2d2b262e6a4c2d3b10e020b94421497d84fe0e6a4a1c30f1fa124be08a86fb118b0c548af48b7859e1b3435b4891a1a22bca2f5c3690e1d179e36090de89ff11e423b8c3087b30dfc5a4948e830b02fc71040f7805a03dc1ec8185128613fc45c897c830b03dc2f38943112217ac1ec878d116e18440c2892e916f2eecac98ace8bd70f6445b85eb118a29a45569593171d23165608ca52afa31ea45bc63b07b2231445b8cad1766163c51648c5958233541329423113a3342448c6091189179e07b91390bce23041ec889112fb1e343c38185880a06122f3c0f707b244e4448802d038e22cc39b8e4f07fa10045338405005625f42f3897892fb105c202873b0f1a18143bf81c70d9644849b0851f12f33adc4b2c60f0f0d250e07b88b30e5e4f2249ac38714cd2316462872f0ed924be8958bb08bd7182c497418587de4e6a07bc185005a03dc2f58ccf18fa29a466d45eb81ee24d42f5894312ca18445349445176226dc673496592861844a228b8f0ea6320c3c5959e92872f845348c008bd744e449a80f7030a2b0463d8cd50f16334c4a18ca50c1217ac5a5876c928745dc1328b3c9273144c96e493581ee061449a89431271255630883fb080210140db87870e32178a4a1c611116e511482c8c810b0618bc2e38bb119c20f7c8784939830a03dc49a8ac112721b44669493995ba160c63d493597f622dc60049198b0618d2442c611267a221245bc6110c761b443c48cef0f052216308878929ba1adc2028a368b130f9c3b7422587e21dba07bc60b125e00b407b8cdd01ee00b40c2860b125e2ff401688b919b61b44112888481ef03dc0db860b125e06142c488b705863354a6e85e3195a16343b648f188d6197245bc91911e22b1c36888b69233182c48c861129ba178c2c687190eda1e0c3688caa923344e43058919288a334c5d586d1044b0894202878892330cfc4608cd304ca1b44179937122ce029423585090a9916262c48bfb0bc653742c6876d17dd22dea228789116e2a02161c61119a903de161802d158600b40c2860b125e0b0c45c8bfd01ee13fc4428787115b101c5e140f78c1624bc5fe873b06fe1d4c20080f7059e059c0fb80a5257a3372442c8b909fe1e1c20387830da22f1227fc74d17590b0e0c2860b125e1cec16181850c3613fc305892f110a10141fe83ff06de0b3c456840710f62a2454589118da2210a456c58910f629e454f8e17153922160c2861b09fe182c497802d110a246413288ad122251145d84919830a23c43c3874d150123c63088ac0915b13fc305892f110a22b489c826511e20e1414689111f920fcc7da9445175628a43598788922318448e48baa91e3099430591f7046652740f948858b12300c442912b16e922162c4915089ff1cec27f837f0ea60f7c07b85d50edd13fe89c88c10c1624bc478840507fa0ffc1c282e106460cbc48894e5110a101c27f4911960e2b8c70b8b0891e344e444888c10f0d22463a68aea910b5114532487b84ca143a3b6c16713610b0e1bf875307be0894200911501ee10747b8816722660db41e381f303160b0a389c62b207d16263088bfa89ff2bd4368833f2075061627f8605038e22cc397873714ce10040118f71228e1da4480862323ee03ac1ef80c9078e06140fa44ff89fe18140e3802d110a1cbc39b859b0b42299c20080231ee212ac2c489010c4647dc43d83df0eda0f1c0c7818903e516260e388850e6e299c2cd8605227202e41fe8401059e00ac2c684ff005a17ec284801d0b12147ca0181f302861c4c48888f11122172462249118c0a071c47fd4f90bf523c62d7889188da32ea389c713168513fe4488605038e00b4459872f0e6e166c2d08a670802008c7b885d7228e12b43b4890123ee188c1ef8573078e061c27f47698c0a) (ReplayFast.packedGroup 6 0x31a604b938a93cf279c2164c5786ba09e4166435f86be0d3c07f4c5584fa51ba629c66511864fb261ec18306fa0e5a61cc329270130de8dd870a95370e0c1c087552876191423e93ed15362af2618c0b721c130a607c80fb0ddd03d635f80f5003a030c13e95128aa702740518552981b3c4ca344c0b82fe0f1a604c3550dce1c3a250c6bf09423fd25fbc6bf22a903d635f88c30e7a007413e835d2ac251bc33686670616028439a872d0c8e017c93180f500522bea5f8c64517d31d541528a548193045c0644be78c8e123c3324be38cda199c32384a697bf1afc2518ff497ab0f0415786670e6a1cb41e24bcd8fc21eaa5e5c0ed0c4528763a28a1c8d0b1a1439c4bc58342067c1654bb187b60b32586c7550d212bee74c8b0c8e272c8c3894a7995f629e2548c4a315212c3630490cf161a00ea5cfc03b03863d525cbc15723f92e469a381b0971f08548fb4b7586ee4d525b1c48f0b3a170a5b0c09f014210025aec6bf0ccd2d6e80193d31f552d5681e904f0f02414a5a7d42f0e1d2c9e0518b26969b088c1fe4b4b838605740fb4a5f838a297a5a4c6230bf52cde03286649657012c7af4b2986f20e5a47fccd711fe33a2593c45900752c96093817c9647184466b4afb8b9e2bea1e5c3c3032a0f2a590c3350de52c762b984c296371d349774b198a42152a389cf9f2106109481a43019efe109438940f5a1fe00ec07a830094db18145364b15a08241bc3c0907294db168c0e28a6d162744dc2fe4a6d8c0a29b42fc8527038a43fa587c0a919ad2c36545815f160f070c0a0818f03e52bee5be85cb17152be61e38af382761ce2571cabd07852b7e8538e5f216d2b5e26b84f11c752b4633387350c8e19241cd815d00752b3e1bd837d00752a462478a90957b0e0455e4aab9556172455f4acd844206ca55ec38300752aa62bb870e954b01b48f44a9182e62a4254fc1c50bf92a469fa839b06f600ea545c609219e00ec0af85be9513030c9e04a7999922ea20f4c1e917ba17245fc41e98b9607a253ad041204610947c14133826604d439c47698e8a1da2539c609291216fa538c2392a1129be305927c94db18142fb4a69816e07d252fc5a30bf1296e595857f1635293620a924c948b01740644a378ae61412516d2ad111128a634c86a316b9289e0e385fc943b1d2c67249f585c20cbc191870e93af03a407384209317115c26249858d36343a47fc513190922ce1f092d291230c9c21048858bce0e5236bc4790dad1ef6570826516c91da63a68bb48daf11dc61945398b1e2ad2054c58f195d00b634b86cf13090076054801d005a336a16fc63f0d6d02a616f88850c1202a400e802d199e18445148a6925aa534c2848c7d0b9e33744d38c4485bf02a400e802d25aa03de2e58ca68173050c2df40a985be007600e873701521824960801d017214e407b837f06de0e2c13288b281ef14e405c80f715be02a4304801d0e6e255229cc0b9003a0de407b853916c502a605c801d06fe0de405486d70b962cdc5d29593157914e61bf88908a1f1a9c57c40b98a72275c30480b90a1e18ec00e837f06de1cdc4c587bd11fe1da229cc01d06f2143c05c89d714da03dc59e853925a9275e4eb850f003a0dfc1b7941910f61da24ebc50f003a0de407b854925a927562e390d0817302e400e450f81ee2b2c28780a90c1218ec00e836f0e6e1ef2287c01d06f2143a4d8c64b2025269e36084910a9524e62028b549203099432d48c18c9a2c7236bd2d50151107624585c2803b24e400e86d7083a18444608ac6883b24e420e86d7003a184446088ff8b9e21ec55185a514d22ab2460c74504ca1e1c20283fd071606dc39085e2916743445444769a1a22a0236bc0f314da2d0c20e801d01e603dc3b485398c7627d436b85a508d62c8429c865c8ed3107407980f70a91107696a8938803b107449c80f3003a1824442876925aa171c56081672b2616fc5d5872f07aa104c1ec485f87aa10ca3b4c8c1169a518ca6986cd1d422d3a00ec41d1272007448092d488671e3c7d8401d927203cc0e39351222a0ff4533840100561da400e85cb10f6564c5ce401d91661ca400e81c726a243449ff86a308662a2a00ecf71059e105c20a840511661ccc397801c8ed3071c16787688a933d04597441d883a221456088ff04ca1074442893919a62aa442f9370883b24e43a288ff0a9210743b089018b96329220ec93901e6071c45983fd14ce10043978733080a107420f802b059e3dc400e92d510f7172c55a401d84ca18140e3874510f61e1c38f860f0cb61e142fd86990d461b3400e89d70d2a338a47fc0f3167a24e407981c708020b3c1fe8769880a18148a2860f11fe2d0a2a4c769134e1da4079854913151da60798769110a2cf23b4c0f3167a152607b81c70c0a22cc1fe840123ee1ca448082150bf61da40fa801d0a92484a4d3c88513172b04ac98baa92ab0994478c3910716050c38f88f10b8524e649c80a90c1203dc0798b470c222554167898b036e2b2c2f182650b1a1c744ad498b87fa10143c38acb0e3621ea4bcd1c9151924e605480f719ae22162cd88b290bf11ac64945e784de09fc01d447d8eaa0a9432584bb0d2110ce7b885e706ce10cc162447188420bb619a83310d2502a605482df81ee00b466f40a9815203dc56540a993aa08bc054837f06de))) (q (ReplayFast.packedGroup 6 0x3c401993fb099213f297cc607093a154a465c02711b21a8c354869d118e22bc4fe88ca90e71b1c43952eb803e00c49754917804e245c3518920a5df1a6435189bca5db009c3538699126d224e013889f0d46224a975c35d05192d2607880ed0146027c5a452e98ea208962eb8224a5c7053c73b52e18d92437a968c35d25a14b7612e8302a5b70cdcaa58efaa5a3027405093a6a59f0fac04e809f047607d43bb8449259b0d6400e52c181de03b4050809f258a10841ff4f4389be3d0a717c5612795383e050809f23d646ca706c6bf29bd38267068e2f1c120b947074e2f85ce0ba4717499daada199a013d2c5133a4b0400f809f01de03b49e48421004e00cc7aa52c586fe2d82960c73116c147ae39a8400979703c45e54ecd854a1a4439a83c28fcf07543f34e358142027c9824e2d9d9a47ac7be4e0d9c1a38b41758e34a57f1b1496d52bd8d864c5295bc607093a525c64e52b58476059c99b52afa54e0b747d952a7807607347aa52a38d8e128c9c452938612046c063528b8c9209d464e528386ea05141c64b539a662d4c6fc4d8d8dfa3632936d26d16752d5e26c84e516ad49f65a28587162148ee3b987790e292d5e91d8de896a713646f44a2994522d4c34e8b56a4db11e459650f38be643ca932c10f021a370214bc245052d498e22b84aca4c31c7c1c5525f810247b47af525b822a0d12926c35d1dbd48ee6f1806521ed05260a491eea45b13a42778ddea44302ec18552138a8a12b231ec1091ebe14cc94541518e7a1cec3a08b59029e29620a6c20b1649052639d80910996053439e8741242616ac2e58f41132e266c66f814902a2197c32c82630c7a1e5c3d580811a65484e0a6873b0e7e32bc6e983db276e2e72555c10f18e91d963a0873b0e7e1d9439e8aab04ca48469a48cc0a40701648ed50f78e7a1cfc8ed4cc581f61dcc3bc90f699771cf439d873f198233343528c4099571cf439d873f1982333434b8cc6938b0dc43a68407239209744e245df8476177a4ccc73d0e7e266434e86a31975266639e873f132332fc34c8cc4829b171c0a1873d0e761cfc3a0814d168e32bc4ce8cdf1332053c52491ef012232ac4c88ceb0d2e33949018a71097a1412901c73b0e822d1c39387250e560a8c34683350652468c163956d1769264639d8091195626644ce87730ef247ec4c88a70a3f71dcc3bc870b0aea14128f7c73b0e7e351a0a6c5cb029932ae89081b5035a0f6c9a3414d8b8e1cf43b9873f0ef21d046538b2f0d461a9c6568c3524f21c541ae8cab029a2ad2267c04f099d038608a80e088670f8421951e9866e33d28e7c73f24d917be23285ef0a59471e099803aa3770b7420051b384fa469e3638666a33f181c24e85bc987315dc61c4b4d843a2d32797c20503fa08247974e1f80d201ac0378e1ea30710941899182a3371df40fa5193807200c401580231f65420e84191c2a2bb166c1bf81cd2a85455639f86010efd0326308946280a7014c06450fd80c616f286dc6d10d6d31563638c549e9b43f47a690daa2a31b143364135826204d42fc51498c12170a899c3cf24bd44863bd81f2a1fb076486d50ed863a0a62767c5691d9d438e174853515594386081807c9af30f5415282c49a7b181c2e24d3b9a7a35e40ec8d3a9a7b075c0e98d3ca1b73a6c0e98e8a9e9b075c7a650d9866a1bba864c03f0159430619882c6a17304b40be50a78ade50aa70bc1ff1c2d42162ed81cea107471c1a24f2984023ca2839c4510ac212d2829c74916fd1986330901881c30c540704803848e0b94401481b81320c3c17291608f7f206c3df504f8d8e1992820ccbb0b96341281ec56d08be132281dd299096a40d6009801922c940ce22c9136a03701ac03683a69c2b406c70a479f874e3f64035879ea05b1b54908502b87aa0f0c1e382cb08320d9492e4347821a0d1c03e50238476096280ec5590b154066032828ca0271dd49fd50038dca1a32758c7310e6a3ac43b5445d87ca117230fcacf007605641cb445d8d7e0a04461861f0cce0e6422e806302b200ea233c7330bf217f423391369fb30e8c1d3820b02f93f4630293148a4b15bc2924b758e822dd27e7c1a505993f3611b841b08813f2e14782c49f930d9c3c7919e879b0f348a04fb5822a15748b04cf58c7633d432d4fb180ca2c9a7d3c6c3259d3e7e188935a9f2304548f74f8b80d245725e6c0410252074c08581bb179a01f27c1c5311e913dfe2ad94349ebf158422884b29e2704a40fe81ba9def04dc4d747cf80821f3a775c20d02f5133e22684cf0b5611fa75bc60120553ab67f683a120813a86086807c92570d6416347dd8fba4bcc4cc87dd0bae3e9a3eec7dd00ee01c4282892a9d1f1cdc1fe4e8d84ba0b1a727c1c707f9389630492be9c4318240b393f09c3b1b34a314e17821608c48c9807c9baf134c8494d59892e517a67dc60127ad33e624b850699ef1cd439683c699eb210c12e82cf060933c636394970cd533be35f8ce1892e4fea664d2cf113121260238848996f0c5491d4a6f818629ba513c605144d1db6304876c934f181c4d34cb38d9252ca650c6c72709327636292e8991b041c80e4a5f8c0a297a067c6c7019d322e30093188a9f01b4a28450b8136142a2a6c54f0efa1532640c1ff164931d6272804500f921368e784d92206213400b80052505) (q (ReplayFast.packedGroup 6 0x444447b8e7111d64d8473591890ffe20e47c8852f0a4d23de10782071cfa17cc73148eb866e0a3c4758e6303fa08147328e61023a063416548eb8be623a630b8e7c91c3000c00893d891b3026c2ac807e91a3085c2b98622918f14bc7c748bd8106381a41dd1dd1cc1209645e8cb70ce2135c18a86fb022a156c03788d1096a20948c5881710761aac35790c52552231c3e248d18df60c5408a867109ae156c0378013096e20948c588170f8a1abc463c40b0c2e451245ec67109ae156c406918b096d22d67368315022a13647678e69115722ac457c2b11cdd22ae73f86711cce010c8c344dd9cde06440ca8e0709ba39ea44fc55b1cf1226e44d818d1cc9226e0fe93471cc5225e7118e748113022428348939e9a4eea447c6eb0599222e0858230910f34842128d2491072fe450d814f161521e654985cb154121d643a8f170a6a39e243ac5370a6239da436c10f24522182435d07f1a09219602f873d0e7e21920bbc06302ed219622c921290c314c480e48578e7a1cfc01191fe900b4bac18447638ec619cc33a8dea8ec736b43388da28c4346a42c5453d80be43da28acb5309ae13c469444b3802e12ca27ec40104360fea22ac621169203fa0dcc78b28f104b609687b50fbe06e21d3c4d9099a392a076c4e3213903260118039095500ce72c84df213d007e00f92c0804f1b34064401f80662fdc0198027003e00c44c186a7074e03b422a888711160fac1b38091059a38d41464455803e00c41d3845507120a344c1826501da009c353869909fa246c48180910a2a0f6cac988e08a2b0b2415291c911c113f600f8031074e11541c4828d1306099401386a700660fac1b382cd012224cc6bc91c911d1115601389830d4e115471a88ae88ab03b41d38033003e00c40488e35051a22ac1f5837586ce0b32076c02713060e9c4c08e3506ea03b422a888f0ec6220a22ac37501da38d40138983117a4be453e4375803e00c41d38e35051a009c4c089830d4e1a6405180a11266222c457959304ca24ec474838b07224dc41ed82a506e60dd40278fa91f563efc18b85151c2903b600f8031074e38d414689810066260c05180910ba6269c27e80ed1106218455692831136144c94e916706361154051809d013e0e4475281d71eb111564c083a71306226c289863b10ae024c32b826304ce0b5440285050f3612c42ca845481db26040198983074e38d427e80a3134e007c018828d01da038c04e802f10d622d446888650156144c29e86571d4921ae2e98091084609941c8814310d513f601980a3134e0e9c00f809f0c12059c8a343a7a5a200ce71a8033136a4bbc01389950d46024477488c7074e245c1f584fd051e0a9447b8efb080a3e3227ec01f006213f21d3c033004e265435188c7136a4bbc0488ee901de038c00f8031084621b4449828d06da0cfc163828f054a23dc1b8874921a210b41c685c7044e050c89883a690db0274050886d04ba4b6c181486d8142027c1c5836f080121ae12085f5836a49d40d644fd85960b241ac828c806726040198e0f09fa17d44e08513113e25d4051809d005e007c71a801d11b205dc43c80ab25c517d64c084fd131e144c2fa8efa90c702442e6c2a5059513f601385cd1382253427e86a913fa24ea2e6c0a1013e218c4a885cd127a124c8f586b88b9b00cc4ba8981004e1a842e689bd2896191423586b890c700cc4c080270d521a7443188751c6a2d8443692cf0e6a1ae4249886b126d21d64318027013e4d4477d88eb080a1d249934863804e1aa470788630d3a03bc071836d120a0cfc71a887490c7009c34e86a910c6225a482c905123627f44814875928a009c4c0886d085a089c34e86a90066027404f88751197182c0fa487581e203bc051802f003e02840bb886b0dda25ac43a814f1e0121ae322886b13fa1ae4494846b212121b646588b490d721ac4fe886c90c72ab44fe888a89fb009c4e0869d137500ce5588863006613f44d6890289fb218c1f589ad277e24ec4c08ef5124a144c44584fd10d5218e0198ef51302009c354930112420fac43193bf10f1218e4e089510a26227c27ec0a3013a02ac76140339c6a3bd44c0802701460274019814302ce2ac427e86a911b225444e0889f10f2144c055886309da3b5a558c9ad260913f601981670286108c71a8ef5130203bc07180a3013a02841b684fd11b225444e0889f10f2144c0558ebd1d6a0b941c844fd804e260434e84fd1106222c44b8391092e2ac227ecef5067e13f4050809f071a3c0c1b795a489fb028c04e88d1116a219428980ab1d7900ce04e809f00664c1467c84fd03e2089c9768f4512794bb6976802689fb00cc982802709fa21e4354886aa60b009c980893d0d3a315449b5301804e1a843548c55137913f64c08033004e3bd467c84fd25db1aa44ca44fd927a0cfc27e40338ba600cc97a44fd924a24ec2168513044e13f267cc027113e1aa444589ad812233e2499c02725da24cc35089aca5ff0a941644e1d885a0cdc70e870ea5f3172c4af49b5804e1a9c35489b4a5df009c49e86a312653bb60558eec99f3174c67c4981930203c407680a3013e2d8439b93c49ea3125c5574ef58d8a4be2774c0271dd226d434e89ac9dd34bbc01344fd8146027404f8ef509fa3d440ec8e9089fb028c04e809f1dea3ba2019c77d092e) (ReplayFast.packedGroup 6 0xff240dc6850aea39d42b88e7708a215dc73e8e790afa037c0928037004200a40178d370cde39fc26b84b5103e1f8474c8f7d0cfe04fc7314685805e0c34014857d006e008469b8e9910361bcc33fc67f0d09206e01b857d061a049406b85a3027e14b47318e770de619bc3438e751c5a189473e457d861a00a4017803501ae39a418f8311062e3a047368e6b0afa0b848f086ee8afb39a418f8e810ae239dc2ba8e7508a215dc73e8e79062e39ac18e8e7101be04941fb8e631efa1f8c8c58a7d1381130e6d18e64864319cc46c402b806a035c4c1866f00560a7c734402b80560a44121803101ae0c7c1908099013639ac73b8323049a15b4733811f1c0e0a5441787a923850c8618f855f0522090c8b2402b806200ac10681ff041639f47328e710ae63c7214dc66f0d0e212c73a4221855e399a10fc55f06421f1210cc425103505f64928e7912d63af473240d783f6087c7348e790522035c0be8e7d0442088c10e8e611ce2398c9af831d0742025c2be8c1a82fb39e40be8e0712d618ac732417d81ae39e44a88e7501f613bc272909081af39e414880d70aba39f40be92231c0d05f673c80d70ab239dc4a88e7502fa39ec27c90fa82fb39e406b855d1cfa085c3168e6481af39e42618e6501ae39c4111910681af39e4148817d0986399406b92311cc1035e10f8e691cf20a4406b81fb063a47d206bce790522087c734809701ae398c10c821b1cc20a6c73844c39cf20a440be821f1cd207ec4b58211042a381c7318e71012e0c7403f4291821e044c84f417d8cde254473a8e7902fa381c4b58e65052213e475e429192a239d407d84c682fb19bc4a88e7503f603ec148817d09864c5c22b8e771ce6026c9254291843e39a418e82911ce248a4862417d8cde477473d8e7f02fa000c8ff51dd92a239d40fd84f51ce601147c5809b23b9492e0228f8aa487133492549519cf2254473082131cca48c611091078c5639f24a8ce79220e3994089855b043e39a403681fb246239c410d8e63012e490c4a887c5231629f425b4951843e39a41888e6d1cf2441c732855b022621344a85243843e26f473452319cf2441c732855b0226087c734831d137a0a6a883ce790ab6087c734896b042208547038e631ce2043c883495192a2381a914d16f010505f610f8e69244639f427980830f521eb43e9923902fa39c28ffc21f1cd201b40fd9175012e398c10c821b23fd488e10f8e6903f608841118e612427461473851ff907639c28f5d2530a59477681e8e76a2e713c48b9421f843e44c28a3c111021a427e732896b1c0d087e07c8e6f05720ac47038e6723ba1ec4407821f1ce2427c73082131cca48c44058e6b05c6507a84fce6f0572087c8a38e7d23d61f4c84f8e6504224d7c70d421fa3d61f4c0bec1fb043e086c730935f02f947ae3d491dd22d90d2e18a834aa3bb39fc89880fb021a20440418e7309e6137c8d4ce7b251e39d2862c21f04364314730518789e2043c8b9c55d1f15451e1118217228d45b67ac8e06a28f427c7325131a13a39b284fd09d213d43168b98e62a13f03e47368e071ce21094189810b115e399c84182e305ca507c735509d856a39ba1a5c6f90695424673d928f1ce521168b28829000e51f23ffc077003e03fc9b08331064e39ac7348e6d01320924422810d286e1ffc2788e7891b30c7c2b9856d1cfa39e473b84f1021e185c46c507f8d0e40762ba84c89fff087c0c14fab89be19d49bb4f9182424802376c3330aea1bb27c1c2b7129a39b27acc2b91cdd3d1637e88609e2f132c27584c308ae39ca780c44f1f05211600f86750ce639d49118e808dc70cac7358099064a39b41998e8100d60c3407e80f9022a157c37d87cb0f8621143f086e30d661e0473b8e7d0c4a176c2f98e6326be06f214dc20b00d60e8478087c518361fe400a829a9e03003c0088ffe9dd31bec9784ec39cc20ef47384ebd8c5a39ea579c3bd030604e45794ea58c4639f272cc42f11310b5618782e505a926ee10682031cc239940c589bb1c0d388e3fd893721ae431c73a866f096e383e26f8e7e9b5b39bc1588e66823f01c408f80fe9a0b026418c87c480e701cc0468d051b4706347374ae38ab6157473a88d11cf902360ca8e6e810f45b414c40739cf20644039855b0ab2157c73a8e771d02028c22f903d21f602343aa8687010e2b8a682c1b5076a39a4703839f01a6155c73d8d37036a0ee41d683b11ce239e42ad84ef1cea020c1a087a90cde20bc876408d8aae028c2ad855d0abe39d473e8e8108be130404690f499f339bc1da8e6897f347349ac4ab19cde0ed47304a7d89ae39fa529c1931cf5270625a89bd8cea39fa4ddc9451cda0454021807d0f521fec45a8e810ae23d7c73b49b5823a4db47038945132b010c4ba498f80864a224c1c1831cc1260600a829292eb043c03e496b834639ba4a8c2c11cdd25364128e7e928b136426a8e07034a39ea49ec3b51cdd24ee1a08e748bdf15bc2f74937875e39ba499c099290524a633b856923161fe425a80198032388a492c1a91cdd248608a831f09b23b3a48dc5f322211ffe33991890ffe211448d86b311d639da48dd243122f157c73c49058df219cc47b89038132025c73583f71cc523de188806d22ca457c121824905c6294c73548eb8ce603740fd8e79104a39d403b856d08be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x108203fc5651c0e034c3ed866f0afa00dc8a385e90aea130426588e100fd17a68a380d30032398408f83a11ce217a4740467d864e0cb47368e6b228e24ca2b2c11f0032398440185650fb6034c00c8e6112d639940ff8e79052219bc69b8e6f05820afc7368e671cfe515448280971d02398c341867d2249200e73883a10acb3d6473440d381a605f470340d38aca034c2ab80370f8d159603c8557023e0e7c00c8e610f5220bc73c855f0aba2b8c7408e7d0aca39a41d088031ce239bc72c812290071f6c337811f0032398401480d70742462473893611cd51f6e01b87db09911ffe022829110da162c73b852f28491ff61fb8e6a8fef15f48638e6b01323e2a3edc0191cc215f409285570ae615b473e8e771cf2083404d829122fd047e08f85731cfa00647308557041a39e414881250afa15b473b809b1835047e01b84c109961fdc88187af1006381c3ed8e69023e39b48a380828acb157c2b2411f823e245c2b247db9006381c3fb91030f5e1f6c8b484cb0afa1ffc3fe8e6d01a6047a401c96b09f2399475e8e788ffb132c2be87fd00f91ffe75087fd800e0a4a3fbc0191cc21fdc10687fd1cf912c62588e808ffb035c31147f780323984092817a8f9323848be411f80323984092811f06520c9419383231d0239a47388e6b1cfe19cc8bd91690fb649ca08fc0191cc215f40928029005e035c07f811f0202048473c8e071cca07fc0bd8c1b2206000c3d7807d0f3b13c473f4685a13a39a22b2c6851d01130e3c08e80827715cc2b68e7d0bba39da09bc3a10525006601b84c31d0204ec4c1801909863a041998e69065e39ac124857d026e26f414a41378032130c74083331cd201b409b8e63065239b48a3856501fa025c2be8125006e1fdc3fc87e11c5a1f1209dc01909863a041998e69065e39ac12483291cda451c19a8e7101fa04dc731813b027215f469b866f24de39d477587fd0529130e00c84c31cda0c8c1928e6b1cd21e743fb87c90cde46223e4c79d0fee00642618e6d064a39a41918e6b0492225c00c80fd006e13223cec1371cc600642618e6d064639ac1928e690492159407e857d024a00dc8c787e105b206f435989c08987130c73a879d1cd2006407e803705461322261c79d1cd21ffc7038069026e398c00c83311ce2451c2b280970afa15a43e4880f100610942614803a28e0d2c73f47ff80321e747348331065639ac738896b1cca10948a388030566399a3e3c083099613023cec91700da451c2b281371cc6025c2be87c9101e1e7473887c71c0e25ac7328ed10df239fa3e3c56500da04dc73180970afa1f1400c80fd006e1f1c73a84dd12511f1e26484c10cde132c03f479da28e17a64828e7e8acb006407e80e9026e398c2be8029005e034406e820903fa081c73e8e651ce243d44b583311d02381c73485651cea383c767456581ae12c63ff8e7e803300dc01784b11cd200642f48e810aca39dc6648e750f8e39947c88e6d0f3a130426588eb1cfd1e76017802901ae006407f87c71cca4db42f48e811f2239b437d855f02021e7473884b11cd204dc731809720fe23da3e3c5e91d02245c3e3507f999239d42b2903ba07639da3e3c1371cc607f43e3503b8cde40f23e3c4b11cd201b409b8e63012e15f4017802901ae006407f81010f8e1f942b28e77024a00dc8f54ea58bb614b2664c5e91d0200bc01480d7003203fc08084b11cd204dc731857d0cee15a46648e6503fa40ea664c10112d64db444dc9451d9e381a2b2c5e91d021594017802901ae006407f8101096239a409b8e630afa049444d8ea48bd300bc01480d7003203fc080879d1ce212c4734813b027204dc2be80371a6e2c84377866f24de1bd473a8e7f20fe39dc4c7852d0a4e4d742f4852f199239e41cf855b09ae162c90f8298a0ff00bc01480d7003203fc08084b11cd204dc731857d0ac240ec0fe8e6512d64db44a287951c0d40ee26e903a913701b404b889a94a70ec4737401992a2006244dc2090f8e1f947be40198f3a39c400c8e6f0762226a00cc557096239a403681371cc6025c2be87c70f921f143f29169231641fc74090910ada39d473c86770032155c25a884b09aa294c7035091826e398c04b857d0aae12c4734806d0f8e1f9483f8e810f8a462c0928e771efa39f42b98e750cee114426e84b4a0ff04942bb857111b13bae103857d024a00dc4998e2d837a15844e0c5db0a5a39da4c7c52d0a4e180c2fc4983a03a39d2492c55d1cf1214e3398e7e8f3b04dc202813907f912c649e813b027200d469b82ad096239d433fc6810d121ce2258cd37027604e401a82ad0cfe3a0409b8e630afa12c44928f591c0e25443ce82091cfa15bc73b8e7910a622d24a8c2911cf11e7669b867f1eb2381c74085690cde025c3ce49259a6e04ec09c8035055a19fc74089251c0e3e0c73c4925805e00a406b80ff020234dc09d8139006a0ab433f8e810ad219bc09b8e63012e15f4492879d9c1e1e72492c02f0052035c07f820903fa39f4732936d270222d2429ce75055a0abc33788531cce381c4c78e7e8d0b00dc83f457d8afa1a1474083152261236673e8f7d1ced206e492817a8d0b15f41868125006a1a142ba85770ae239e473a8e7d1cee206c156839f14fa23647308eeb124b44147af48d9806a15f4186881b055a0ef61c18137077a) (ReplayFast.packedGroup 6 0x48a003c0ef1cea04ec003857311d1001e0778e7502fa381c09d80071cc2082c73880d301ae0814731809f00ee083473e90f50961001e73c80d301de39d403b802b00fe39a4188817d1c0e006406b8183073e0a443d4882f22c60a4c14c8e6b000e19bc050903d245e03fc73b8e73065e087c74042919cf203bc73a817d1c0e00ac8a38aab010639cc2659234827739e406980ef1cea00ac03f8e69062205f47039147027639cc02284e51f16238404d903a82770aac73580a101a603bc73a8077005601fc734831102fa381c8a3806901ae115c09d87c5013639dc2b680ff065e3a04148866f11c20b6626590fa852301fc7348853130d04ee0778e750276130409d80ef1cea15b473b809b098a19bc14842ab9cf2034c0778e75005601fc734831102fa381c8a3806901320924499938d0f8a19bc40387ad155639cc22b813b262e50c473b8e810d660b6209dc17d1c0e00ac265813a8523034c015807f1cd20c440be8e07228e01a442240d39cf2249473e802b00fe39a4188914702fa381c14880d31ce203bc73a80770abe15647408e77014643d2148c01901ae01cc0c140ef9cf200ac03f8e69062205f4703914709b2156c4de879480ff00ac19b817d1c0e0a441998e811cf201fc45a8e7480ff03bc148802b1cf20cac735830d228e05f47038e7f09e20c841518e67262e01fa077c29106663a040158e790df6157c1958e6b01320cc4738830d01de01d48a3817d1c0e006406b84cb0642399c125894d1cea39fc2578e7d027e19bc15581831cc2082c37144af82fa381c0348019041e45cc414803d10661892190c04305ca091c8ec807c80ff092c015817d1c0e0a441958e6b06663a0418680fd01de01d400c8e770d6601fc4088e7300ca00ec22b8e7509be19c41518c60852339e403a802b066e05f470380d71cfe007c27880ff0522132473a88251d0215942bb8571055a39f473b839f09862ac440d8f5f000a209c3d98220852305f47038e7f0056451c00c80d7064239d434385730ada3a0473e8e77054a0a7c0c1829109710c86337817d1c0e13c40159147104a3a042b8868285230834730402b805639b2110c4d912e900ae0158e7e843f139443a886d089e25d436787a910261462015c6850056007c06b86730cea3a0473a8329095d00ae0be8e07005601d403b89511cd239d426f8e6f0576399c122804300fa1ea43fd882f052a037c25b402b8f863a0400f817d1c0e035c2b4802b1cd21a4c19091e301fe39ac4a883270132462473887f9105e1ea4041817d1c0e13ac2798e731cf652ac48b92391cf900ae2b487c31d02007c06b91df005639d473c82910cfa0882015c557003215cc2b684bf097a39e473e8e77043e00f487f82a90055087e04d817d1c0e39e427886f7052201a469b897510da1ec43d987ad1ce6205c41c86ab0c56162c3288e650c4e14bc2528e7b0b6a19fc0c78e61041a3e2c10f831b1ce20fcc73545698ad21a1233ec17d1c0e137c021855726d115a63e18e8102fa381c06b831f0642478c7358951231220bc3d4867d1cea15a43e3467d82fa381c78b867c86430c7c0be8e070aae25443e383211ce91f1e26f87948f87007c0be8e0701ae0ca473c80ff052213c42ba85711cea1a0e73b91d5104e1ecc33ec17d1179189601d845708be39cc73b84e310c117a618a87c48afb156c26692248acb0cdc74085711cee15dc73e8a7d08a2026c03782910aae092c1298e671cd60c3c4dd885b0f89132673686fd228e15d42b68e811cee132412582531cce465473544c98ada39dc2b98e7d0aea3a048a38019055a130c8b684b989e212e2261c20d041e3b0a25cc06901360c542ab8ee91f163c1c01e845721fd04fe84e85731cda132422b8e73008a117c73b813f1cf613bc436834b8dfa39fa09fd4ab0f3a39cc81e80451cee39fc84e8e6d0dfa21b209dd1472435034e730820b107501fe06b80750f62203c3d48069003e03fc8ef8333066239b47408e71228e4a5c205834a80534614734401980fe39d444f8e7912a212e4734807f1cea0064730857d005239940ff813e805301fc73a84b91cd22514017802902763a040698e7d187239b44b58e07137a3e7a09dce7900fe39d425c8e690cee254400c8e610afa04ec0ff8e6512d6226a25cc0d31cfa035c25c8e810aee188a25cce790972381c03f88ab1ce912e603f8f831ce910be2bb91b6827b15bc87940d3885e39a406991472261034e0698e63027a0fdc735809900323984106857d024a45fa09ec9511ce2049400c8e61097208342be8c1b027a130a25cc42f1cd20064730820d00fe39d42be839f213a39b4737914705720ac425c8e071cce010c03e87b30fee3e2c413866f28c912e615c8e7f09be381a217c951085d04f60698e63006e026c09e8e76885f0064730820d00fe39d42be813f937a04ea09ec571039a14b209dd299206a12e2069c0191cc2025c03f8e750afa254473c855b271501fe00c8e6100d6034c69b87db00fe39a408f8e63040a15f404b89510f861f840928037004200a401780d71d3219fc2d181bd0276444431288d8823f04f409f867e80ff159470387db0cde047c00c8e61006e0e8403f8e7101a208341028e7d1cc615cc1fb8e6b231220bc3d487c680ff0064730811f074239c42be87db0cde034c33e839f01ae39bc03f8e6d085e)) (q (ReplayFast.packedGroup 6 0x156c2c5404b809611fc3df80ae8c4b498432d45e988ee16ca06bc0d70d1915a630481f88973138c25c44ff89fe30fc23a8c768acb0d94224454f8ab6213228bc73507060e049f6945e89bb124c8a844c9814a0b9c5ad44c3a4d2130225cc5370cae30aa258c035007242bc95f84aa895f018c922448389062ab417582e71f59120e29b853521010f0e32b808128b6120a110c2210ab651621dcc1f500b607ca1dbc09b1c5d0ece4048b2107f50ec63619154875b04c40e743ab80b6031a1d4d26909890046008911f07521a9c3508d028753447c6858651223e26121cdd2c90cd10a162c186fe82df05bc14243998d8609eca89434b8b3a2fa2197cc5311864b249f68ff48657175c3a9876e864306041bf8f22863f1e3c36194d885ab2b3c1cd42ab8cd21cd41cd429b893e38a214cc37707a205a41cc427984f244ca142c28500090a5e5708583156501d60518075066652c214ac0a30ade4dfa00cc0191d823aa41728eb885271dd42214291892234f2129c4970b821ccca2f424b8d8e19aa10fc3e518ad05f63e8815482f7171c712413f88d61424537413ba5ca289c5a688cc8247088c31140ef8076433c245914881cb1b2400e40e38eee1dd42a540df8d922a2206ecb230f05035e39a872d0785034e2ae820f1051023619a938280e704442f4403d9e4e0754741402b83b2460a014c3a1109e1f6487640098aba042429985dd03761fa43f288310f76145c00480ae8033006480382e91f79006617582e71f6d004e3bb81f88023418c7bc907d18d5003e02f8b26800f042c4264003800639a484e817d001e0042001ce6f00060c74738831f1d0239e41888e6d001e39940038e59220d001e0018e7f02fa381c00381010026399c8e187a9105e0c7473880df01d634dc1cf83b307520a5c7d5866f1275004e0018311057639b2007c003000e048473683131ce20c3c73583151d020c4473480df02fa381c0078e230f51003e00381211cda003c73a8003062239a44da8dac801f000c1898e71061e39ac18a8e81062239a449b90d68007001c001800f15c64db2007c17d001e00460918006801f004400180dd00563984003810102fa381c48b8e791d0215740078e7d1cd239bc72c92128023000c06e802b1cc2001c080817d1c0e0e7c00891711cd1004673c800f913e39d40be8e070aba157c73e8e810d0e04fa002c3790735000e002808d0f5220040158e61040a398c00780031cd2240c0088e6d07ee39ac6d6824705a9001600780031cd2240c0088e6d00563984003810102fa381c0349175007a00140228043183639cc733839f01a5000e0be8e070032399c12280070202003c00187a9105e0a4c40080131cda0b5473582950056398448183f70a9e08147314019801e00ac7308007020205f470380690032108c00187a90f5e01cc3f68e6503fe222c414809703bd000e003810102fa381c8f3808d000600a2039c4311cdd00660098e6d001e00ac730800702fa381c4818029040a08340ff8e631cfa39949b6808d0f521ecc4178839003239d44908e8111320e7c8b187fc8033001c0158e6103fe39949b6820d1cfa081473180eb01ca038c0be8e07003201cc06b8e7306961ffa06bc06508ae00ec12182950cde48ba039c007005639840ff8e6526da083473e817d1c0e139427780731ce50236003802b1cc207fc732936d041a39f4080817d1c0e31d40418e73128a13bc73a8073a95639ea014c0131cda00ac730817d154a381a009c00f120600460158e61000e048473281ff1cf20404075817d1c0e01a441491750f52011404180731ce613648d4400f80563984003810102fa381c738820b005244c4003810102fa381c0158e611ce2082c014808d00563984738820b02fa381c03480070202003c41487a9002239cc009803d0086399c069c24b000e03a407280e302fa381c00c82ad0cde00ec59384571cee39d48d78e7e802700ac7308e71041605f47038069000e04040079174802305f470380450025003e738802b1cc2000c008800f1cce004c3d4882f026e22bc7344013800e04040be91e71c0d003e19b817d04ba0b1c0038e71011a034c732936d013239ac863817d1c0e004c007802b1cc2082c0038101238603bc3d487b10ff6203c14d8e81080e32da069c17d1c0e003c0158e61000e04047c991c2811b00ac7308e710416001c08080e502fa381c00c839f011a39a406980990136003c7358e7704a6035c7398fb11cce03be0bd916f2385035e069800f00060e7c0158e610416001c080817d1c0e39e4272939500f9034e0158e610416001c080817d1c0e01a441487a91cf2034c5558e7281a700ac730820b02fa381c003810101ca038c00c8d371cde0eac1db80d31cce010c3ce8f8a81a7092c5fc408d80563984738820b000e04040be91851c0d01ce27780828057006406b818319f200ac73a89bd011a39b4188817d1c0e00ac73a801901ae060c0398007020213743ca408d8032035c0c1808d14a639c2046c02b1cea006406b818300e60e7c0468e69137a001c080817d1c0e0c740908e65040239e426c87c8811b006406b893d030500ae0468e791cf6006406b818300e60e7c003810101d605f47038d3709de00ac73681211cca06d415a83b107720eb47348e7106820c74100866f0f9101fe2e58bee805705f400383371b46) (q (ReplayFast.packedGroup 6 0x69412a85d90ed61ddc0f9400d8076049455790f10272351c006904d20ce138c08381798dee1bf481c410798ba195c7e1400da13240dc7bb90b3217a42ec8568115062a1774104853100190386038809d00761a1c87d811f0d021a2402a84c10ae6155c07d82b300ee2abc81787f505c60b54364838707fa152c63b8af30eee181c3b58d470bb247dc21180e103aa041c81b8f4b1eee42cc85e806b040a2c62083c179020d07567b69097211a177444041798cae05e2070cf311faa3eec7eb8fdd1eb601ac102809b01c105e68448cdd09c629b2083cf111e323bf478286570dfa3372004c0090981041604f947480130a7c15b808505721a1c03b82b300e203c487f8009034a43c409c8105023e351c6e74105834a065c0c585730ada155c5578107020904e68678b74820f06948788d46820b153482681051dc23afc7718e851dca3b6474a86fd022a138c0358205062a026c29891d2820b04147bb8f5b09723dd2082c107020a3c8425c8efc820f02547a39031216642d47eb8a6d00d6081408382eb1189041683081d716561ee440c85372412113c85d8f491fb500f6394872b028100262b6829f010a43fc2b980fb054a0ae403b8009030e064ca0e9347027243c42e0867f1a8e35a46f78dfd1bc2353c6fa92091af9002603b856d0a9a0adc14f808521fe03ec07882a3054a0ae43408689056601c4004819f00aa24dc09890f119f2334c6a384211ee2370c6c48de11a9e36dc6be8bcd020a120a004c29f21fe04942b686870ae603c43448aaf035e368c12a8dad0ee6004c08f830b1ee234dc0ea854d1a1e3d34517803d1c0e05e40044e079ece12e47ab4a2fa012412c7e090e320bd0026004904909723efa004c5330012389c51741d580063b9c7858f0d1dde3c2479781d5001136b60d786890ed6176212ac73f04aa433c33f4da38eea1df43b58c910bb134de7e29079204e3b248359065062a4d32687cec51d8e18ac74d4d0d8bb2351c8384cf98ee6112266bcfa30c5a42da669c77905660adc1854cc989ee262a03bc4f700ee262a65bc2e51d4501de27b805921ee115c1598071196e48d4078829f219e01dc33f4cb78956129c362946e81db13440764caba132429426690b2993f428c85884d721751f9e04a809b1d21041608287e6993b026404a809b1d69324686785c296eb24dc2e0416981462dd40b44c778e7231d62d185a100752dd62328b74807b3cac7938f351d063cec01e81fd001105e60bc81ff1e5e08347a94c73842a090221ac121086a0db262bd0d319d5202e1d0880b0626222c4064c5381d6039c3114bcd979a08140ff820b1e9d2f365e681fd040e3cb25e6cf291e492c6604b88e095f301f448b804100052b8e08a84e31e892b6e0508f60956330b4639847719212a9629886b495131cfc9284a7d86c223aa539ca731f36189c7d0405580e201548e34a738c523e82537c55f1dd129b685a86f92061294e74c91f693e32b6c570869715b127061098182917b121445e49bd8082042c8f349bb81320c3c3e2494d8d8e253406793ec936b1cc439a868c9333154472a854a932b124496b4985870647f24c1c5d3052126062e9931e92eb10148974971814a4b72410cc8d2302208221dc109087525ae1ae930c92a30274181494d8cca4b24144866c928b0044838493d84da09ec01d493ba22e05da21dc5330ab245e2218c4730afe17242d9863503b214fa18cc9f1045a2c0a14dc31d06323f7a0d6c1391ffd01de1c282550e6e01dc49b8e990b824c1c1c3837f0e6e095471280630932019402c805f0b7e13043be80fd01d603ec0c181cf036206b4120843b08620c2c1b542558e6a1cc42e984c50536095452a429b8ba6175403b84c101e224dc26080f10e6e01dc14d90fb098215cc47592f311fe31346428b23193d0a6e14d8e98926f056c0b5803a9103310c6698cd71102333a1b5cefb06d51f0e3a587c2926707f45e64137863a04da1d3c4d7074d24be086808291b300d446c492989e226521d4c727075124963648f9c87631e3c1d8432b87be0caa376c55b2485198634386ec883b181c20e425184a21982490c9991955245e01f90e0920b15c478d490383a63c4a47bc3d71f9923ae30092c68603089c18048e987062be2470c55f125d23660108a6c919b059c53948bd8c062c621abc38106ad22d605a8494915f43ec2a8488f911e0b2a455c1192519227e08c8e189137018489d4897840a42e2445c7d70ff22604939487585ce4322436c05f08b215142544861886e1dfa42dc5f321f12156083934b01590ea639687350751214e36284930a95213693b9248908b1a64630483b8ba6446a419c6c3239d20c6970801c904b1b1424e8be728be1ccc324914925963e1221ec6c907f210f474c481b8ea251bc15894389023141c9178504900f0f7c51548038b363882400c5d703710aa62b9912884b70aa412d47ff890e16f23fec64519391fde3a8864528de215452a47ed8da61bfa3f4c6c90efd1f6e39e9452873709c41cd47d98d8e0d644b847c98f5e431c1fd47c7829e076a30fc61f1a1e1b64688461f8da21b4c68643d1812a01a4081946682d30f4430f816922811f0e31f86d90cf51efe05582f28f77181c2de47af86620ab23cec21b08411e5602981aa8dc7160c382423f847e1592342d14525aa1a0e31484288cfb) (ReplayFast.packedGroup 6 0x41c622872f0b3a12640488e95053a2a2a75cceb501ae0f6c02b86a111d631142e988030c3622e483740d79d6a0f6c8938ea311d6035c520822d1c3a183c53e88b89d4723ac7518bfc9d6b23ac02b80f72ad13ab6629899880af23ac02b8cd891d7035c02b8ea31d5a1a6496a8bff0b8e0dfc04885cb19521a144758405148651ec1fe8e2119a206dc2c6939e91d708b41ed8e1d085a183c308833719a20b2c1668c8b22ba23ac14e8e649d5b015c34c86a7188d3aa600f86c31b5a1c52751c0d710bf104c42f4e9b8ba644a2386c78f05261c32742c05f03f139fe2fb877b0e710f1e0d3818f078d05d616e830482c305d40b04e7b8c0e127c2df85bd091624da24fc6070b3a353c49b849f0b8927b632689ec9457188c10e85fc93db1ccc32589370b7d23de87e85be91371df43bb870c8b87226c2e1456980ca42aa287c50f1605015e06b80570ad110662e390cc80af0f541b385cd1af2015c1528755003e302c73f88f7011626c420c900301fd15a64f68a2b0ad22c443538b3e93db27b423e82a50eaa007c1ed8c0b012239ec74249ed88fa28ac06b8755054a007c1ed8c0b1cfe024420285cd05920cdc1ae85e7003a10ac11689ec94570e245158e8517fa1a9c5e94e8581ae39fc20283db0eaa0a9404885cd05920d7496a874500fe21745fd859b1d0928ae06b8e7f080a1d6451592d50b8e351c1a58e250b9e3a068978a1e945739fc20283db012228aa73fc3db054a1d5400f91a31d9a0f044da857503021b9c07f8e67011617322b4c3db054a1d54605801f0ad128ae8a185cc8beb088c07f45698e820ddc14c89b11d01035e51586990d46035c67142518aee0ca407f40d794561a8c3538c4b0ad21d5400f82a508fa0f6c0488c0b0b9a0b2406b85e7127a0944873836d01ce3a6c39f85d30bea4b5c2db889a84a311f400f875507b60a946058091059224f42f38e7f0e6a094481584bd0a013a6e51586a3195a4ebc5a2456994561a8c5238755054a0f6c605801f08fa0244164893d0b9a035c748910b21ce3a6c0b385689d3728ac3ac86a318ae4b5274cc09107b6007c60582c917f200ec934850282c3058401d4e95859654eca474e93890e24da06bc755064e0ca406b4c0b8706302a515ca2b19b93a1639f8fa5245539fe1eb80910b9a0d4c1528e7e945728ac34e8e8494570f6c515869d19b128ae3548c45145610141528bfd0eaa0dfc1e3817f003e11f404882c9127a3c0c5614e9188260f545154e8588260f545158cd89d0744bc5eb4e7f8eaa1a3473f8b0c9d032c349348be89cff12f43774e7d853a09bc164429984fe0a6273dc5e7059130963be85bc8e071c0c6124e798da20a1273bc46b1ceb160c9a24e6b86f20f849954bcd979a4edc7358c449ce7311473591569887184462148cb8186232a5e6cb83179a455a620c6d118812c5e58b9593154d39c62028fc89cdf08b4a3f86fd08590d6e1a6835b01fd39b607490e884e7043c94440ef8c12030c0fb81c31d2605bc002827301dd39ae3518c4a90d321a44754e69836a06c411981829cab353c14f8a5486971ccc1a54c9186ca39523eec7dd19212b6e3ee8ada820b1f740824c778fba31da63ac7dd18e905a63ee816896eb1f745ba489b8fba226a49ec7dd127924de3ee8936929b1f744a64a538fba294a412c7dd104910f63ee843c9ccf1f748f845178fba145a16ac7dd05a90a563ee829489631f7425849b18fba26c2007c7dd001d2fe63ee8bf89ccb1f747d8408d8fba0232077c7dd01dd398e3ee92ae9cc31f749534e598fba4b2222ac7dd08a933163ee8cc49cab1f748f94e538fba3eca1afc7dd06bd11763ee845c98731f7461c432f8fba0cba5cfc7dd173d29c63ee8a7095a31f745684afb8fba2bea593c7dd164d29363ee8a4c95171f745454acf8fba2b3a548c7dd15212af63ee8abc8bcf1f742f34e2f8fba3a62716c7dd1ea9389e3ee92be9c471f749f64e198fba500a707c7dd23c5381e3ee93809bdf1f749b04dd78fba3c726d6c7dd23c1368e3ee92949afb1f7487a40ff8fba03fa01dc7dd0075353e3ee90ce9a6f0de41f2932a98c731ac61986d718c5343e4db8b7e99f31b244854cd38e820ddc2614c638b06423a62fc2650c49317636480c3061131068f48700979b2e243518b8a96331cdc51346d798821b5c62f4af398c6211c6164aa582b222163ee888487371f741cd4a698fba38dc97282dd18e928be24587ba86a31f74061879506a20d8c305933703ee041406f856f000a0d824e9c44d08fd23162c287988c1b18343bf48818c024c0a3cac0c30d920c2a367c0d100f91a260b28b288d033ab479c41b3a5e606ca2e8c17322921cdc1cb44b98d9e1bfa11ec23d14d10f2603183c88907166c86a423f87d608fa12ac2551cb6375c85043a787c6449a12cc22704b1095685f83a71ca507569a3879482731b14a4a411f892e174489187750eee4c92083c6090b89038655286fe80e31cb439785d125bd01562e98252800f41d482d856720b63e1c8358f3d000e3902004c68713a60022006c7790ee61c2a004c2b90d0e01dc1598071010a0adc14f8009013a00ec87d84c10aae15cc02a87790e7e1cec3bd854b205e07442ec81c30019015626085730aae1a1c15b90fb00e2021414f8009013a00ec15282b90d021a2403b82b300aa047c07081d1001a)))) (q (q (ReplayFast.packedGroup 6 0x9e1b8874f0b1a4f5a00dcecd028e006c286801b05563b340a38057004e122c34c831f1441122e18f816086d3051c4228c5a82c32f6434192d480370aac62482ab0916127c1b88ecd06d21afc5f381610e8e169c868838d0e9e171c0a1812b0b1a406c8e493070b7e170412e804d0a561ddc23593e716ba19248a98c9d184e2a8c12f801b22b652ba00dc5130a22166400d449f80ae0aac5bf448b893e0da60b0869905563b3402b8c5b17060dc41b48c2b0e9e30bc2c68cfb189d0da64918a2082c30aac766814700ae2e146308aa714460dc40b086bf06d230b424585c7071a050c9838c511d82144c235956489170aac0a3805721a22e121b4c057028e0aac24f816085571a84354814719c60a9e76682a70c12051c00f82ab0d7e2f9c1b488250916171c4618a8a891718241b48be70d42015c00f88c30076057c46c87dd08d643445e48b9512d22ee2153cecd0916051c153850d8a1a0f5e361835d270a09f41eb830a8a1b1b0c24e93848917173c76682ab028e4344245449f8d7e3afc766448b8d7e2f9c3508057003e281c5e48a8717be230c01d815b1d7e2e542bf80ab268a14ec235851311022ee2155c147054f1a9c3508cd882f71b1c0bd41d59d860c120bdc795061602f45f14161970a2c5c62c4147828e34dc0b0414795763b340b0814703aa182400f817b04ba09b413d8d4f00ae0a9c9eb8b10854f2e0c4788ae482f72aec7668161028e075402b8e7306ba1b0c00f830506160b7405e8d4f20a605ec3b041d58c12007c36380cf06d22f9c57d414782c2315402b8ecd1576058401387490eb207540a387610b8e214447394450c1e21a20a3c0571d9a2aec0b0802703aa007c30390d10b8e27b4155872f0e6e16742cf859b093e295416e82a709fa051a155c607003e16f42df88f7091624dc71782dd07f613f4210847101fa13020eacabb02c20c7c73940279ce627ec0138b67045a3874307861114fa2e02013c3b11fee009c5c0416195763b342868e7302c20aac14081d485572aec02b8ecd02c218242868e730c8a414c58887610b8e430c9eb81670b3a041c25182aa82c3238c0b08abb0a1a1d6476680571ce617b43cd87490ec2171c428816d260e239e2038c432289075600f8a91155d058676681611576015c2868e730bda0fac0ea41619d9a2aec2868e7302c2238e47188e7157629ee12e8bd691cf2aec766850d1ce61914557946f0946123c3be8b1105564f5a471cecd1576015c2868e730bda1e6e5c38a7b171227ec5bd80ab0b064a949a285090a2611ac5c088810b3618042fe81430a1f06dc0ef450d8a1e23741408abb1d9a143c2f688dd04ba522c23580f5151e2f5c02b8b8714f6238c4738b6713f62b945bd8745268a5594abc87bf022a144428686b305a61e141c89283081634140a5879a951f143c07a8abb1d9a17b446e825d00ae2a3c5ebd1c916212a3e53d89fb16f61efc19b8e0c8a1f2aec766801d25aa393472a8a21225a143a510cbd7080e2882287cabb0a1e1a0ea2284070d05143e54795930a1d28867418a209cab015c8614e4d86ce1e3c00f8fc9047e2934544c6e50e1d22363648a888557007c3978e5482c3007c155888d221e123c1bd816083ab18240b3823b03f207540f94e459e86401472284e31c992b5e56b8e3d09be415274cc21d0c4532565b8912f14091fc60a787f1124d22264449115043611c2643c5b3029e2baa516c0f9082e28b2614c473192930960cd81a108892fc624686b89537017403081f887831914a1c845714a90ebe16683af058d0aae14082aa8697007c1e08e990b7905fe12e83c080af309402b89ad15361aa434e8c2500ae05fc2478bf1188d05fe02b817f184a2a6c34e86a9188e1cf400f87550c8a0a94643834b17d2446c332943924f630a41ab8025097e1df407f87dd065206840cf85cc9537309402b89ad15353a662ce859f0a2d34e604885d30a0d2a6e0bf8a9b0d42312a54dc17f19c630940bf80570c8a2a6c1a5874517d2123c961911a98e710149934c25a5ee3094639869d195131ce354817f00ae30d454dcc870eaa0a94a1c857521b2007c54d91a2984b05fc0534bb198ea17da55ec2812265170e1bf8a5c8a2f0a0c138803a878319a4336873318490aae00f86690556191c324816086d300842518c7317ce1cf400f86650e661cb42e141b381222ec20bfc1b300ae2af435f801f065e02441ed817f02ae4bcc0d841b3957a015c35f801f065e05fc1ed809117ee145c0d983690781145e55e80570d7e007c19780211186145c39e93fb0eaa0a94a1c84f51d312d3e24b8c928837125c2e98ec087af4a3408d8b4e87833ad4387418187ae106c0c083c0957b015c35f88c301ea007c1ed8bf71d9a2f9c5ef8d4f126e2af401d817f02824bcc0d781b1011634e2766c75920013b2689b83609d6b39b4a178eb50de53b0e4c683069d832f9c00f86650e6619245ba4c73803e19b433384a31cb12f5624e9323233d0da635f8bd506d231ca75fc01f17ce127409c86651d7b192449b4eb981d63ad607d82409d470d7436187149d2b30445f28c07185e304a749d3e700a6141a05cc7472ad21c8c1c685c70b1a02e2489d03d122538968d58d0091d747349348500853b172c65440d78ba64c1c7498c8a80af3ad402b86a111d6007c1ed8ea301ae059c75c85c71c4a) (q (ReplayFast.packedGroup 6 0x23c05992f3028f141428384bb095902ce059839880ff001400d807f06ba1c3c2ba92f3225101fe002801b00fe034e62a892507ad01fe00286c306ba034c0ea82cf063e015c0a386cd25aa01fc07b85cb108628e4ab78ba4828f3bcc00240d3800a0d74361801b003e1c3c0698b210de6202405c80f907fe0fec0e788bd0879034e002801b249a1ddc048821f0d86007c0a38c0901fe034c13d8e2f09fa2d3417c81c986c21542069c01b0e8a0244002835d0e1e0b1c34392c3225102e601b80211ca638b416d81c901fd009e1b085fa800b007400d8005004e1afc20d40278036034c197800505e6084c179801b01a6001405c92d505a60aac02b86990a060ccc5818e950c02009a155c01b01a6001405c92d505e60b4c3418c110036034c05c8b050556285a169c0d300ae0b4c34c8333140a2a145c98c9511ea23cc5778b7108da3c7c116875d08164a0c2b18f7d085a1f9480a42d3930e2f045788b73172a2f2454388f9140e1a1494180ab04ca1efc116840b08120bc40f09371067a3874169814b08de18543cc432fa85e17aa05cc6c10c0e124448989a6800b006c00f848b0d7e0cbc46180b9070e001205cc01b01a60bcc96a848b01721afc00f832f00ae127c03f8503880e544436c86731f1a2d0a24fc3870b9629745d240b98d7e007c19780570866024405c845d138a172c5fa448ba5aa0bcc02b80d30036122c34c83331e3e172c3148ba127d22fca199c333115a304a245c759208210cc048849f08ba0f94245449f8eb2564c4e28878800b0a0453381310009122e1bc81bd22020d5413787c9229911762e58b348867172c5d14339839a24d2199cc950d06304a179c0d30036015c04883eb054f0d9c16682cb0dd60ccc198870c84ef05cc2e883970932121c567425f82ce174c710859f1cd1051e24284bb0a01034e00e814701a6006c02b83e504bd084e1f2821284bf007c1bc9101165206f488a81310dce0a8c45f85e6842702440b685d3036a06c41098240837b0de488081bd0f3a44520dec37922024ab41fd414781a6006c45983e1086608541b3878f003e024411f82cb05462a2407f40d380ae006c0a389fd291611ac46e825d099619bc37a86510d5620fc420882b037a2d0c069825f0e9233bc3b085cb054d034e57389e5114a228c53280ab0e8a14fcab287bf2af2045428985110a360c3ca3180d30f0906f60a388dd04ba015c0de91c9140106f612f801b099619bc37a81470ca21aac40b88dd04ba522c23589fd19de472412e8057280229fc5c688ed037a2dac24587bf2af215ec2c2840b2719097e5fb8146837b29fc9a28b8c828f051c12f81bd0e921d843418afe84bf051c0de874906ce127a0dec05715d5051e0a38a41028e06f4ac989da837b051c02b8a00828f06f413b814705e60dc433786f50036132c15586ab108243441c685c7028605140a5838b260e0ce4122825f1f1a101c54c433986e21d2480d801b01222714609891517ca301c3cb85130c2216542f042abab262ab4ac98371003643441c685c702860e2c983865705562a7454b85130f824b62179c01b06ce06f41b8845d071506f628681470cde1bd400d84cb00ae0bcc3558b93150a2f0c47a88f316e2210441e8745250602ac3f0822d085a10a40ee8339067a102c0de86190f950bce02b8a8100ae006c0a382770a1a099486683910716171c3ad81430e3e0dbc32e846b0b8a0bcc19b889b0dce1b342e38785080a024428183fb0d0e4ab4a6442f385e61efc0ec842d16d114361b38745093f14347e44277828e4bdc13b8b3313d629ac5a18b1f00ae2ba424f82a725a9127e055805715d21d2431d878f06ce127c32b9579059e14341ff8447036e4ae2286c405120e1e1224fc78f2aca14242898b310e1e1c54366877d0d6e1e14a3182cf080a183c1fd87370bed09de97b805704ee27fc51a959313b1122e8978b6a84ef4bdc0a3866f0dea006c265805704ee1aac6388ab9174220f4055837125aa1ecc1c685c702963a4c0408091138a38441f58bf284ef4bdc0a3866f0036015c245849f23920aac13b449fa506132c53f8b8d16d62e9447788ed04ca02ac98882f3219a0ce419e9371059e0b4c19b85c708f611bc74992851c2a02447058e1105623822245d2f700360d9c22e91c900ae2e7222ec25d06d30fac9ea416187d60d9c9ea4147803605840a34277952609945f941618d82181c24889a70aaa1fd428089812221051e4b1814702c21d243b08277054d0aae04889c4854f1a0c57e4277828e058400d896321a202444e2807e82c3006c02b8a7f17422e9457482650c764b542e392790cb9051e0a3846b0b96407a0a3c147003605843fa89d50a0d051e02b814704ee27945028a092b1e274213bc14700ae09dc23593af16864dc457742778036015c0b087f50a0e171c9278aea828f015c0a38a8514ca274432b9554828f015c0a389e504ca28120a3c057028e172c64341618d8215342aa8603222224c20a3c0570cae4ebc577401b828e05843ac8011074a006a0b0c01b04ee007c0b04277854e051c00d8369188e18fc36c939104ee1ada0b0c28116ba1cd422e40b986fa117200dc2ab028e006c623869d1895006e00d82ab1621006e1558ecd0e7e051c00d8609091603d41b48fa7093e0dc40b0863f0171127e02b8b830d322e12245c01d0035) (ReplayFast.packedGroup 6 0x161c83342498afe328a003c3e30ee2508c374878d07c644d41bc91010336067c0c48c2508920cdc8459191055e0fdc0038599213641e479f8ff3201e3e247218ecb03fe092418b83d1007e499c2ab84c720b916662c387050d4a1a7c3568cd8800f312c35686e90b3243ec4d980068b33403466e869b19c516062c084732689001e56b80068b2f1af4352869f1a0116560cb93a08b0b11dc2a7d49b0cb114ee30287da80bb4adc77a849d0c0e1b145b1855500ba1f7494580c501d614b488e44938b36124c22c85fc8a3717647f6446f88de2312288c0a1013a0c22286c6c30142027440283068a07253407a44c98b2e4aa48b3929d063627ca1ebcc5507ad12c624e888082eb00e41ae893d0d8605d2249c59b16263ada22ed0f906c105c60b8815f1cb10a2e4678b2701bd0a1e14082870d8e199c39a828a864b0c94156428b85162b420bfc49d22a105ce1bc817e817300bc05c40ef82e603ba21ec3cf1cf910d69e78a688867040c43a434b80620d2a199c4cb06651076085854e88370f0c71344198c0a4bf2193c32708690b4607582d087a700dc46c43c38c8e2fc21ddc0970fcd06b61dd81ac876f167420e43018c1e0c021ccc04307850dee03783b686d30c54537412d840e04b2110c4d904410d3619b84c88697008c258433389e22d5a197cefb1cc10bce086908285a303c4662429d9df6394a13dd05120b6133483542778d9202ec433426d88d21cbc348421f85460d341624213a39a05e603184ac81ef0db416640d78e8212bc4be9244814f006c8ab408982f229b203fce6b0039006e02b801b00fe0cbc96a401b814e006c5a7841b04260222053c057014e1a8c5d6807f80fe006c06b8089192611ac10f85a51006029c3518cdb18fa3a9c66740d78e921d8403f801b02da260c10f80a70d46007c1f2827727ba035c520407f80fe434407b821f843e315413d801d0111087e00d827b0112087c24b860913aa0d2a10fc0a70d3a0a72109c5d302da1df497a40a780fe015c5d9826d043e029c3a4807f0036084c710858d168a0dc466e87230ca60e2a136c21f014e01fc00d801f07ca09dc136421f8036029c5a7821380fe10f2053c01b00ae02243a0821f014e174c0b683a701220f9410993eb036a039c090941d03060b2c894837d0cfd087e044801b00ae02441f2821f0ba605b41d38213036a03a4090888e843f087c03f93991321087e00f801b043e0222148c775060909ee00d801f043f0a0410f83e50729087e39a837b06fa388c1e9417f87ca2a9459440a780fe029a065c46b2aa9022600d821f135a02240bf86a3167d022610f801b135a022410f817f0d461a7403f801b00ae1d645e0829121a24ed488685c7028634e4983846b1c4a211a044c0890036087c24b86450cd20974670877d08320d2a044c0570036087c0bf86a305a205fc3518a410196006c0bf86a30112035e2e392d7158639dc63e40898196171c00d821f02fe1a8c044801f01ae4b5c66d8c7d199e11ac7534089843e05fc351801b003e3a6c04492d70976336c63e8bfd08d644bc42384050a26398c66740cb80ae006c10f817f0d4652fc179827b06b20d9406590d1150a2e4c05585830ba63b8213dc6a300fe006c02b90d11726160c2e98e9b01220fac53686610595087e0bf869d00ae09ec10f8af10e9211743b0421f82fe09ec351801b00ae087c4fe8332843f087c96a817f06d2006a199d50d166509ee0bf86a30d3a006c3ac8333073209ec3a487610b8e410424992d687330ccc00d89fd043d0cce0bf869d00ae087c1cc8333053b1d2414e876086672e8c503843306650e6610f817f003609ec868836998aa172c2e3887b146631b473b92d6865f172c5ce427b82fe087c34e839884db03dc868417f803609b413d849702fe01fc197801a82ff09b413d801b00fe015c0bf432f8996432c96b426d80fe2d14136807f065d09b600d821f0a06124469c801a81af0d6406b826d06d1140e10f85030a1a43442e383710e924ed48e4826704c6194c391814302564c1c1b887490cde01fc6738c83132633542898595253a459c3cf831b1c29143603f80571765140e03f8cdc893f1b145ea448b82862202168c291175905fe24b817f176509ee03f805704f60b4457a427b80fe015c13d843da1a643420bfd0d106e2171c0bf838a8733015c5ce8a010b960cce64387f108d609745578bae85a34e6459c427b84f62e9a148d0d10b8e0b44148432f99c61a6466e42f38d46015c3b0874916e239bc502427ba75e282a10fc07f25aa03de86986a301ed02ce24b86b080ff087c03f80050d86006c02b801f06ba1c54059877704f50bc610d91ca811312642e9808885a7174c4ca421f800a0d7438786c30e2a1ddc00d807f003e087c13dc27b04da353c0eac5d303aa16fa10fd4c90d0e3a6a0eac5d30ffe24da03fc1d5003601fc00288cf090a015c06f831f0c16007c1ae87952a7a09b410f893c8557070c01d421f806e00845cf89d7006e008405c81c3070e294c200821505f207d20eac0050036015c0ea835d0d86315413e80b283ab001403f808f00364b542e3912924c64b5a059d4c9218e0c12047c0bd073101fe00286c30036015c00f807f01d2039c0758ea9063e1ddc210808f116a02ec2aa8551090a398c296408f80fe03ac074800500360d8c38786f301a6))) (q (ReplayFast.packedGroup 6 0x440413783a7165115962b2859f10d6227466f45658aca325c52c957915b116962e886d68acb197438e86390b62331a1becc23182e0df460e45558aaa016c062854b01d653fa27fcead0bed13a602b875e88d30e5c21fc05722ad0fa631c867a87c31b4c60c43ad98424a0453043a794ce0eb41d2c0f905c213f21cbc3e500fd0df6610802d15410d561fd84fd08410ab607e82ac866b305c19f8ad884f74df438542738baa46fa136d427007508fe566924880ff1a2403f422189fe08820f4c0fd2a7d06f62eb91be83735304a5a41878d82152a0b9c5b30b5216b20a3c04304e503b6325826c81132d34311407f81da01fc71a81731a6e0014044803706f20f8430185a10bee09ec3114033806613c472f8e5081db01fc71a8173006e34dc1bc80050a420f84044c0f9037901fe71a817300722ca469b8379000a01fc044913f03721d440cf8146811338d40b983790e8203b40448461072d022603f80ed012238d40b980391a6e0de40028089028f1f241aa408980fe001469b814701121a4a076c07f1c6a05cc1bc8741047e0df471a817300720de403f823f0f920e9489384a5000a2ca48808d37074e067c15e8197030e1c3c36680ed066a29e4a8881e8866b10fc19a81bc81db351c0768caa874f38d40b9803906f201fc11f87c9000a34dc1aac2cb06aa06f21bec75724d108fe69b8005181206f20a3c6e7037901fe69b910104ba38d40b9803916520e948938379000a01fc3e481470bd608fc263827b81fa06f211fc5eb094a050c1d3819f0ede1cbc39684690a1208fc13d8c4506fa0fa492b8af287d313fc23c869718fd0df61be865e84f70fa42e48caa847f129411f827b07d324fc076c0ed211e135c84343a7894a17141658255047e0e9c426812124910e9e2e385b3184e11e4622437d874e227423c8ab0847f30ec61f8bd1290e2df20a3ce3502e60de403f9127220209741d280050e82051c048875711d5051e00881470bb2251453c8615276e48420a3c5a506f901fe00283a51a6e449c59481431c6a05cc01c83790c1a1d04325807f0bd61d4487884a50aca1ce493485c7033e09542c68c430b5e1c0c317407f9c6a05cc01c860d00fe12ec04883a5224e001469b8b2906f2051c11f83e908e2307c1fd423f978a022615181bc80ff38d40b98005074a34dc59481432202449c1bc8741094a17646a3807f0b4213a411f82bd056618649378089014e167a30cc64b06f209b43498905111113a625284e880ff449c1d280050f2234dc3a0807e8b13175c2c445dfa5260c122e8c5d10bbe330230ac65f276e1742306c27f270d17ae048896d0bae06e42e292491d722042192c2cd064a0b222efc47308ee325a2e8c47508ee31e22cac5870b29172e2fc85ff0efa25bc4c745c581f20fa444745a5979a2f742038b8a89d32f34631443f8d0229d45b343e981f2039c1b643e1839e47da1d3c65f266a11e464d407f8d961832002c00501220f8471a8d3702e600e403f85c1267101fe1d383a5000a283c03f8d3707c238d40b99101165228b401b8379222a073c21f8039028602441f484e90036167c2e083fb080a1da42d245c1983e3dc416545a5a64e33a22cfcc57199a342c9d18ca287d3001404883e107d20a9a274c0a700fe34dc1f080051c6a05cc8808b29145a00dc1bc9115039e10fc1d28a0f074e167c880825d09d1167e1f093e3014e0e941f0910104ba337c9d88ce889d3187c2cf84e9050a325a2cfcd112762342a21fc521087d166650e80dc89e7187c83b44e9a762197c64c933508f2330a21fc485087d0e761ce82c288c71da43c344438c6e17e221fc0e3088615321e6c777087e07d21ceca150d2e22e21cbc4bb08c61d5c39c437d9ce631aca3b8c64844330a465f41af95b21a94570403f807e08820d6c1ad047e13cc27384ed1c8d06b611f81ad09d2138472d41ad9c9613bc8494165806e12aa002c1ad0b8200142cf816507c206b400283cd073a0e5c15e837d047611047ff81ae835b00142cc878d035916662cc859f874e17622ccc00502ca177a11fc23f0b32138c2728e5c8b33395c27590b28b2b31ac2c18c32835b08ec0b281ac800b0e9c0024393872638c2221d19123390f8e3dd8ef51a9d0f46a6a94ca877f0efc339867520b90efe7f386711fe50e56087808287273f9c1bac4d91fd508fe84c908f09e2392206bc06309550186343937c800f0be42004005800e0f8c002859907c61e3c2ca8b28800b0f8c0038375000e0e540ac83e30f1e01841c9910f26563f244598367047e09bc11b819b059649dc6a383e907a20efc2cf844301ae00146068c4c87d33f241f1836705960cc445982370f1e08fc0ac8e350bce03fc25f86e52b010e561f1878f072e1cc41f481ad046e17641ca41ad87c606b42224599873a065c9694395a2821692003c007072a17042cc8ce88b830f8c3b893c7033e1cc49984395800e0e542cbc0a719d10e561f080070f1a4f1c9f194570d5a1cc41ca826f07a20cdc624859719cd169661e81b08b3f0f84838459987c6006c3ac8d0c8acb1d0471a837918ed001e053800685eb0bd44a0444386ee1d04669926921fd06b61cb81ad03550f4616587af088509567228254862f2b5c18b41ed83da15940624089811242f481b86fb21650c5e720906b09b2416a003c3e3000e313467585d91a8e) (q (ReplayFast.packedGroup 6 0x3fba022c5d3008a14bc1d540459fd616e47f286f30b4e067c718804515561eac3f789d308fe3f9c22790fb1fd11bce272819f1c610eae2dc8fe51fd6169c1d58fe7033e43ec7188fe909ca01145558531089e1bca1d5c5b91fca3fac2d3811d099a11340b3819f075638c47558045155614dc379d44d0f551bae6348f328dcf136c7f846e58536461a36bcdd705951b2e00f8ff08d7b0ca42b892008c43042431080ae8d6b138c7f846b1831e3cca2afc55f0aba3fcc61c8fee809714dc02546ad8c563faa355c5db1c251aa628390fa8d433fb43168fea8b5318b47bd41218abe16a208ecc531fd63fbc3158f7b023a0484165469d89ae3fc234cc1931e651a266b6877e827f18ec09f4685852a037a341cc75153e00ea1e1c3c30a2e106a340c27d083517ae34080c30c161b1c13e851129ee17aa340c48d0c8e413a1bcc97526c507863c0863282bb279c0f0400782de0de40e18b4b000e057205fc6c9017e0a2a0b8c17101e919fe506814f175114962f9852482831ccc39a814088fb11f45ac45b58b6a12aa33ec09924a9042e08591b1238916a637b858a8aa7029c5e7453b8bb6186a206cd470bb225121e5c55314ed0e8e3a683a2878f19f41e3840d17a60d9c1e58e0d18890f1e33f801d081a2f4c2d4878d0796311433f853b078e311c6258c4320b116a662585a9189919fe33f8c35078e311c625868129fa3132340c40d11ca2f4a33fca1f1896053c2068bd3078e311c9da8b7f29fa515c62645a9878e53f462343cb8b522a8c13283cb0cfd193e1538771034a1d0a2d4c40d17a631240538c4d0c9e10141e38c470db216a2206cc49078e311c36c91b5081a543c5bf440d878e170c62343cb878e311c0538c4d136e227462543c7881a0f1ca118bd2878f0f1c5bf959b079519f60028b10878f10343a8867d079624b43408405054a568c1ee95450eee558c86c81930aea44bc60582c90d220f1c50f4681900e1036206867d18963114a088c4c8cfb19f41e586cd28462f4ca888d0e881b10343aa86450e7a0a945f48b0d06fe49a2206cb7f0d02191433380a7189a1d442064681800a29ea33fd1c916fd0f2e1e5867d814e31321e5cc4928462f4c33e8c4b0da20f2c12e867f13422dfa33fc7512a8a0f7415282c90d1a064c67b43cba8462f4c3a88005162224b48e48b7f2b4655141ee82a50eee3f1c34689b50796302c1e384051d0119f63a892b08cf7136457c44af87e212ba144c28904ea00ea330c6bf0f1630da32dc06f013615843e24653982a08b452b464d814e2c8a325c24d000a0a322a6d0fb1316152a062c54d241a07cc06246378baa1db4397876e8c53133433e44b38fa61fec2b384b31c3518665c783fc82cb00840b246158eee1daa279c6e90c362c8c279460d8aee47e212dc2dd04b505c624b81710cc916f62de848f126d17ae067803b0512106a2f3c7332546353a2e8c60319f1173616788d487031a7c1c040558d7e356402a8be71d79171635f88c309420f0c01d45b1938616c2019c03315bd16c61e18937027116be2c3869f0fd9167e3a9876b0eea4feca3786450e760a94a1c88e90b2b115c28b4589964e15422b2c01f0da239e43808959066e1b2404e4553957e053c4f1413fa81604fc35a44ff8eea112223ecb650d2e2d7a0c0c091000a1d54152847d0b9a09bc0c08c91097a230480c8500878f1d5439a89b1078e2a6a124c595049231aa018c031007512c6303854a895f175487844958baa5512234c26508d10276050809d060d124e16e919288fb1d541528c0b08fa24f413741858142254206bc4ab01ae061205fc60b017e125217fc29f05fd11a6a06865a887b070c0ab81f287cf04540868e3c87cb18ac6e6427987d609e20e7c037039d0f8e3d5808087b3129482843d18c7224021e7c3eb06b24f521d6c3671af105d624e83e2806300c40ba439b80460e6a1ccc3a10731096e326825a84e70fc4139411f8b3a28ba038c071023d0e6e018839a874f183c5394399863a222a1cbc4eb07310b561fb919a82bb00dc0ae82d481c31b4407043818da64f421bec09f014617ea1bbcb27176109fe6a385d904fd0a660b18e84850318040e6849284ff0f6c8384279847611220b8c73302e24522137c09125fd096e1c0825a84db1cf43bf4255893612245cf41b59c5e18245458d4f007616e458341b18c12092c0b88cf082db174c5ba4169836a27040d84159876604c66d6870e825f02ac55f405d89620172079cacb01563212076ca59045a305a002c741000a38d41bc8397079e1d54152954d228244cc097826f17f222140b4926901d901fe3528584800b00141f386ad00fe1d041cb83770ea603cc0b682990b120564ad1876f0eee067c257843d04a903ce89a8005872e09e400e8397079e09e4002807f0d8244cc13f826f22820de471a83a7222a180c63a8131110a148427f400586f203cc2348397157a09e489983cf2282050c1bc8005222a06dc1be9281149109563ba80e30aa609b2117c023018901fe117807e842728dc408407f87ca01fc594814322020de49958469000a44540db8213136e0eb452e8ce4842744b41f2910106f24cac88a8b291c6a167c0e685e700fe050c140825d08d21d042b287530b12084c1ec9269080a1dbc0cf825507a216a68da87848acb187c2b28a1d2b4d167e1f283792656) (ReplayFast.packedGroup 6 0x3fbc52f83bf0d2628520bec54518cd04962b891bc802b3fac08e85452726017c0638459094e21b432885a7008a3bfc0be8e310082074406882091fce0b8c05184d9021e01f43d5916b0f4e05540928015051209ac7d4417d80be04742a280c72726034422c80a309f6129c43685d50d8e05c405382491fd5034635580451dfe066c7558fed01a214bc2a28feb1fca05f47188aab0f561fbc26786a91fcd05f6068819b1d563fb42a28fe51fd6138404883c681a30344012913681a340cc7f2856f008a3bfc0be8f5d0252066c7558fed023a031c0e892330f9a1f7c3508f7b0a52176c0dd80d1040a1f3c799818b1c6105f60578fef040e07440be42079fd63fb40cd8eab015e3fbc2b785f3285a3f940228eff040e3ccc09392330f9a1fec7bf891b1fcd081e0cd8eab015e3fbc77b81e50b6d066e0228eff033604cc7bd413d827a3fba0cdcfed008a3bfc7f5800b03ae3d7409e85b882fb17cc4d7803721f104ce0ec800a825b15cc22f852c815f3fb43138fea802f0bac18a86f910a9002e10382cb040e38c47f5819b040e04b41718e31002e0b6403280451dfe02bc0948f5d013e049c799800b024a05f47f58109008e047409989170a5e14cc3d68fe908b22c9c292824d1fde3f7c2ae862b1ef61af41938ff31fc6083c33e42d98592081e0228eff015e049c7998feb03263fb40c585a8825b3dbc71840af802e3fac0228eff008e04b47f6820708b20b640578e310266245c29787ab22d605542d384910592019428284a68923011477f80471fd604b47f6820705b202bc71888c7026502be00b82070dce3fac00b812d1fda081c057852f206616e2057cfeb1fce156c0968fed040e0b6408480451dfe011c08e80af0c421ee48c5862d0c4e3dec7f784b7052a3fc437e83bf06523f8216cc4d505b23f9a103c12d1fda3fac08480451dfe011c7f48533015e1ee43e881550922005c0228eff008e3fac7f68fe90a66081c71880590b4e02943138fef0c7a3f9c22b84f7163a12ac25390f10d8a4f049b5420789de04ca096cfeb0212011477f8047025a38c41038fe9240e4d92103c12d1c62171c00b8feb0212011477f8047014a08247f383930cf61ea43d587df22d6055410382091fce171c2dd8630840f3fac0228eff002e11ac3158fef1366512c4818f5c825b005c7f580451dfe13ec0d28f7b03263ccc0258fe70ab6081c7f480a31fd604243158fef0ade26cc7ae812d04c715fc1e3412d80d6011477f8047023a02bc8c6812d061a17d47f142078212011c29980af0f721f5c640404b802e06947bd8feb29561bca00bcfeb1fca1ad47f58fe516561ee43e88edd1c62011477f8047002e3fb40258153040e3f9c27c83c6840f2cac3dc881923161ed429b809500de12a4226857d09021e4c0cbc2631139012e0228eff024e1a6200bcb2b0f721f4408485ab2466005c025417d9fd604240228eff008e081c7f681971fca13842d58b2b00961ee400b817c832f081c7f686f51fd6011477f8047032e3fa42998559092218820cbc2071fda3fac2dc82071fda3fac0cb85a88dcf13dc87d41978dce0b6422b811d052a065c71884f718124c5a0cbc0a3008a3bfc0238917026614bc87285250bb6065c7ae46e7840e3fb437a8feb008a3bfc0238fe709aa156c310852f0a663fa422c91370d573fac2dc8fec8953156c3554207840e3fac08480451dfe011c2548fe709f243ec7f48533015e1ed440986e7034a52ac7bd86f38c563fba373c4f921f63fa47f58fe51c26176c30d8fef0c561b2e0d28f7a89531bd47f580451dfe011c2ad84a91fca1aae29b84cd0c4112a67f5855b0dea011477f804709523fa4299869d0c4112a610381a51ef613ec02c8feb0d3a11647f5855b0dea011477f80470c4218ac2978fef229612a2103cfeb008a3bfc0238e311dba3f94103891702661ea429785330fbe3fa405182091fce16ec7f789b3214e3d742ed8903032e3dea2ddc62b09661ac47bd420989ea43ea103cfeb033638c20cbc0451dfe075c09487a90f561f7c3db81bb008a3bfc0eb811d0412081c7f78fe30ade38646eb81968b2b1e2c9e644338dce3fb220ec491078d066e2788ff0832f3f7c2198fe08267245c0819258808b04cc7f6819b008a3fac3168f7b032e14120cdcfeb02663fb43168f7b033623447f7419b9fd604cc3138fec82673fac022819b033e06247bd8e311e6604cc7f384f51fca2aac3d488130c563fbc28d841d1eb9146e2b989b3043a3fa4355861c883b2aac1abc7a90fa6225a099c19b1ef60624799819f026638c211fd21b1c61011611f80451fca3fac37983c6847f3fb40228fe51fd6055e27083c6808b055c7f680451fce3fac0bbc4d5078d055e0cf8e3103363dec0c48f33008a3f9c099c41d1fd5011603180451b42476c0ab81771316191409987511a8e146a0bbc00502ed055e3658157008a018c8ed8457007616541a5404586ae3f9c2dd84571fd601147f6823f0c4e48f47f745bb9fd601147f683571fce322c1d545b79fda16a47f5449189da3fc21abc0451fda3fac26a83c7047f0114894804525ae059c7f884cb008a3fac08e84910b6e16ec243928d09ee3aac7188109122e1ecc41c823f207a40747f48ff30a66048211fc01f03aa3fb46d084bd06ae08fc2dcc6271fdd08fe8db823e875718b43138f7b2226))))) (q (q (q (ReplayFast.packedGroup 6 0x4a408e412d8e821dfa094c5f30efe1d041b0411d804202ec30186c10a4204742f7915304ae2d34221411da0f6172a05dc6c10176180c3bf40bb8d823f4c3948a270042180c36091d1133100860108603169204b408e81290186030405d85f1018904a61ae8aa9023902ee9488737237631d2010c11d0d82180c2f9851f004202ec09e877e81771cac1ae8b4d07fa10046f780bb025104f61ae80210a42028c360893d02670c2c14880c105ba00ea010c11d0a42147c01a802102460cba08ec11d0c0654041be85f70b4204b40608030825b1b047e941298d820c1c18589df05ba399208ec00506c1043658c840082131b4409f40d1800a2bd2057c7f505960bfc166408d979e1a5c5e3407d85b610541ff404f836e10149b1404b807200941464045945211f200ac10d05ae010c8eb400b874e335c7d04001823a011477f80151fd2002c7bd8001009e38c402080d10996012c7f284571fd63fc4087801f00fa1eac8b581090a5e14cc7559393115607440f7805f113e3d7409481550b4e12b404680cf1fde1a0c096408d811a02ba096c00b1ef60424297804b1fca00047f580151fd214cc755805f009e38c4087889f1eba3fc400f8559023a085c2b980ff22120c343754109809e38c406884cb008a3bfc0208feb021e01f43d98839002a3fa42ac8ff1011a3fb40058f7b0b16189c7f782170211012e06884cb008a3bfc0278e3100820f8c0228eff011a3fb42d5804f1c6200547f4844f01a201042658ff1072e3ea40058f7b023a1fbc8b5847f0a5e14d4755898d03a207940259232811b034426580451dfe013c71880410002002c7bd80151fd2026c08e84f51fd63fc47f2810f155614c400f844f28ba1ea43d98657102620e47d48e1315c604842ed8fe11fe60bd48898575011a3fbc7f186130dc903467f58ff1009e38c4037c4f1078d013e0008feb00de3fb402784f70839013e0378fed1fd6000400a8fe9008a3bfc7f2804f09c216ac41685db075501be00586ca8003002c7bd800103163f9c7188375008a3bfc02080151fd2497c7f3400180de000479980151fd23f9c0688f5f00163dec0d2843281a3011477f8127002a3fa42288561023a207c411882b2206146470d8897029a3fbc7ae8fe3013e35f41fb93e480df3ccc7f380151fd2011477f8e3100820e4c0378f5e80033ccc0008fea80df208c41391030f661b3c59240018a5e011477f8127002a3fa47f3845100de002c7bd809b023a14cc2988eab1fca017c4559393113e07447ae820501a2043c08a8e311fc2069417b82fd1fda3f7c7d48001048e48da068c205008a3bfc0938fe700163dec00a8fe901a21f543eb87e10cb606ec18685dd1fde085c6d185771fe60c5418d8fe105ee3f7a068c205008a2c9477f400b8d5a002a025c1291eb9002e3508fef00963f9c005869d1fd5002e7f783c70016132c00a8fe900963f9c228856100de011477f811d09f63fac7188ff10226010403e801f047e1ea43f187fb096a0efc6be8fe3040234147ef8adb043a0342005c04b1fca00547f48feb0a62044c2658fe71fe214040058f5d043a04243148837106a462c415857d1c260efc2ed91968213007c08e86fd0dee3f841288ff28017007c00a8fe91fd614c408980451dfe013c228856100de026c08e812903a6002c755812d15c604840848fe11fe63ea41948d7d1e023f8c40a87a10f263f7c12182f705c104b641b918b1ebd042600a8fe915c60af47f0404b844e011477f94ab1fca3fac02584f91c622aac3d487df1026146c068d2151eb9012e2b984c108c2490400a804b01a20316515861a809703142b984c108c2009408e80452956176444091492212187406381ab043a3aac449804a81a31ddc9e640c5a48215cc260811d008a52ac00a83b70bb21d4430a85730982009474c80c4802b011477f81091ef600540998eaa802b3fac0848f7b0de600547f381091ef603440228eff21f6246c26584f91eba38c449985db025900560848f7b027a3fac29780451dfe00547f281d71eba025c09481fd03a6054c0cb817d0336028c08e830d01fe088c7f1829b06263f8417b822f05c1065e022810903ae04f42a381f282a713342ad844d00de044c02788290f8a474c3cc87cd102a462c0a98481032e15f20ebc19b02fa0874a30419b9fd604240cd8f7a827b04247bd8feb027a066e2b786f2827b05f47f581091ef603440228eff027a066c7f390e521f650942ed84f91eba24cc718419b833638c4817817d021201144d981f30c0a14a20cdcfeb002a3f9455587a90ff61bb20bec1091ef61bcc7f5413d802a3f9426584cd21f63f9a084c0151fca0344051811d1fd604247188aab0f521f7c09e817d1fce15b422f819b01fe04140fd91eb1eb9066e05180d11fd604240be8fe70ada063c79980151fca38c455587ad01f23fac718810f00d2047436b8fe304160b2c2af8e0f1a0a3f7a0bec0d10d62156c068813d002a3f940848e3115561ea43e987ad021e01a408e8e1b1fde26cc14a8f5d061a025c10287c4827b011477f81270d6104260d280d0802b03440228eff002a3aac1048fe71fd6002c08481d903ae3dec7ae81a51c620e4c57c87a9031e3ccc259813c802b1164068854500be00540be85d3095905f608e85452726033c007817d01a208247f8805f023a1514063856f0ae2) (q (ReplayFast.packedGroup 6 0xda466c89e118fe09fc5fb8ce286d300145a0835518be2b1213fc27f12310d561a683ed0f1a0c7c9998ce3044e0d3499785c7123218c463f85d114290ce623b847319b231fc3628339069b029c67243398c06242a197c6bf0e5a2672196c48f015d0ca65df91c916a109d62ce921684b7179c13a825a825306dc1b78402804f009c094416b804e05aa193c027246d062e013818a80e7009c039431b804e470218bc02706d10c36013879885ff009c7da42fd804e238217bc02728a90bd60138ffc85e7009c3cb42ef804e20a2173c0270f890b6601387a285af009c8be42d5804e306a161c02722bd0ab6013916085573e6452d429b8bce16f42df42338e5a1dba0f6d3cd0eea51ba0f5c5c90b09079eab88c0e827f04fc17482eb1b5d04fe6c782e71b2103965ad834d05d23ee206cc01b0d5d035606a90290dfa41b206ac6f70df2408205bc46b2419026e62a8ce481332cb44fc80ab14ed025e5918ffb19c9025617780e2812709f409f4027814e009c04992a110e1009e013890c8127025414d88a1012a024c04b809b0132271c94e89b90bd6255c80889a925560f4c28189ca812b009c00e80d5016e036407281e7103a02520f3c1bf0466232a04ac0b701b2182c0f388cb03ee025c04a81991d15079e06c80b703ce0fdc9f782ab1121079e24981c3016e035406c80e5017e233c145805922220fc404a8ec7062e310a072c0e52781036606a861b03d6026c04a80b71db6079c95e80d883cf07ac04d8095016e3b6c1dd81e703da3a7206cc0d501b20b0a0f5d13901aa21dc1b081ea8557025404c83df1d5d07b604d80950c563b5a06ac0b70126025c04a80990c0a071c20c83bb03ea3a2416e82db01aa0f4c53881630a4643fa06ac605038e07d428f8a70816f03540618097013602dc3c586c310663f440f682ab25b2251a155c2ad055507b63c586c30186025c04d8099050e07b47b182f70e290ab604d80952642527c4b042ab812e0aaa05bc0b70559036604d92ab128e3e5c4a540b781aa030c06c891f129e0b541e3857f016e1014203936311f50b5606a80c30c0a036405e8093013610d41e98467137e094423685a1130e17f43a884bb0ade232205bc605016e02f404b809b01323dcc7b28f6b065a10d42b7822308a90366061809b01324aac06c40d5838e03543c582ad818607ae0f580970136026495589bf2022268a155c96729ba267a0f5c09b0132252206cd2e7129503560f5873b05561dfa013c027133625fc99785d5012e026c94d895c804f009c002878d0e760354155944110e103563c680d522aa22ec06c895c8557001406a4027938e0014155887d0c0a025c04d801d038e01f411e931313963e9c013872b1af62d342b7845485570aac00288de8557025c04a82ad11424aec4bd81df0556122a156c0d912f6026c04c83b113964b9c4e342ab88d6026c04a8099262226e4ab2849d12ad0a6e171801c8527359c6af86fb1add0a365ac8b3b24da05ca13fc8d70dc509be518822d17d9073e14e81cf07fd095e8dc830a84a300ec71791ba84871e3c419423f89260072117ca4d07f9087618582d50605084626284c700720ab2104c0051681081e34d83c6840b1a8c67241fd8f163a8a0f7c475234907b695e83610c0a21da086c1c7021904a620391a108520d0c0b540e381c63b22017cb610251001e017800683af116c2da41d587b609ba0e9c383172d06ee32291a683673bd42d8419b806a0e6a0cbc0a716c9062e2bd846e80b7016c0f6418785d63a7a0c2cb610556299a0bec5eb003905c60a7940127f20974235915082d70dc4a889445239244642b5820328a905561ee859e82a71afc0b8414d8da22d0a09fc359030a108ca2b935126723a4442f841307aa0b74149920b0882533c09f814d003606cc13f414d8dd20b8c30f84f31f8e40a482281cd06260bcc7218091010a103472c91a6827f079410886e90906075409f80a70492187c836413f9f9e39ea09ec7510f161dac90c86bf2916206c27a84570fed04b63c5896a81e703cc524411b9a6637a42698de28207040c8d68af881c7008422e40c592e24a7a05dcb370ccd02d633f8af6815f191c33540218042001407180b500460dfc53380af0be60d82057c603015e061a05ac021003a02bc30186c101c602d44cc860301762d2405780e3016a008409f80c5000a007428f85c506c2009442d878b0f1e029c0118a6706de183c284812d19ca1d2c3c3840507fe0b3c053811b253a04f205ac0b513bd04b6604845504460daa071c005015e02ec09680e28237305c5e380ed27d1031600280af110205ac05786c1025a12c2057c6030d820534057805f0aa102be0a98603017605340028021003a04fc5a485c50f1e1b047e98999023603a4387942f015e03141c283db06a90316010814d0d8200743018999169204fc0758c75018a0dda0a9c603029a2d24010813f0b8a00743608f7102a6192c3018fd313321fd408d82c682a73dc4011806500b23a1a0a6c005004202ec3018b490f1e147c290812d06c2008c032805910b6299c1bf814d13ea0ffa0a6c2230842399c860413f806a0ce2096c3610c062d2428f852110b6048c71783fc825329341fd411d8efe1cac1fd40bb8176047430186c1025a0d842f981290efd04f65308b430692332a094c72b0801047636086030176) (ReplayFast.packedGroup 6 0x1cec04082d10aee1c1c67280d31c0a37a433b826d1b55020602b877b0e4e1c9439d87290bee15e408e86911646020208ec6cd0e76166203dc5ad124101d6048805723f60aa4894877b0e761ca425e856d00b715d42fb80a71646187c701405780ae01d403d80a71cce1cec675873d0e76337c39d872b023a0f6c6e9869719ca2f6c6eb805a823b1c9439587290e4e183c39d8b231cfe14243bd87730ef2224408e82cf253a33a2090cb0b02422de203dc05700ea024403d4121ab262a82080ced31ac101ee3bd872b0ee61de43118d3100f622446ed811d23ee383c9a381011aee3b4c6d48081856a374203dc3db1ba101d6392807507b60c8203ac0e701f20244265877b0e5201d415a82bb00f6375c92e8223043617e414d82230436132c6c58d771a6235fc1ab91c480f701ec3958b4d0e56376c6988da91b36010c12283fd01024d1c3d48d77105e04da03dc77b0e52183c14d81cb0bf101d607380f90ef61cec394807b1c0e04142fc864d00e901ee02d80758e562d346e8405b87ca361202bc0910996016c1f58dd306ce024439e873b00ea060402b812119ca372c33886e91ba901d66e9836506b20d9c03a807b02431dec39e8729207a15cc2fb839d1ba101ee69184cb1b9a0e543d988390f52043c07d8dd31b96140403d803510ae060c2978d73024212cc6ea85771ba101ee39e874120320c9203ac0fb0ef61c9c39287290cde12f43488707055e15dc03a85f7053634c47008de71b3637dc0a38df080b70fac1b2835906a6108c3bd87730e5232440fd8237088a048c92e821b035617e414d8d8b1a6235fc085807b03a2016c6a8429b8e76193214cc4e31b9109fe374861f1ba909e639d86e90c3e3812136c2b51ba5089e36c8226846734043688d02844f1b4c683400d8aea0032107cdf91a660f1c5a9922709ca378a0e9c4f11bbd062e68e8d290cee34d2095c74b0c7238cca8893b5080e2c6c21491a102561b8436f82f4830f1b4c3a587850dfe1e0c10783e90e020c7417f417f8e964c9a0bad487004d056662a87d90b9a339209ec22d04ca44bc31983910716102c204814b028a1c7c38d8373085a19743c1818b062d04c6738885c825b15bc8db40f5841a0b52072c7f305b1034e675869719bd02ee5ad80e5196e3aea04bd2cd04f1023e0c38390806720043c594330e6200cc1b389b7011e224435f812d11860e92047c6bf0f16230c0198005025a1cf404b827307e250cc398872d01762d74a2f82bd01a606ac04790df1ad6170420140d38f1650cc39889b7268e0ff204bc03306ce04f40968661003a3ae2047c12d003a24ea019c78b2619002e019800b17962d3462a835d15520562019c7352365002e8d9808f01a6023c39a8033019e0c7c363812d07ae0d7413e84a1004205d4113817f0466002c00d87131809023e39a803316c2191c067808f173d00ce4b5831f012e07a439a8b610e660d8406787770f1617dc77987090aea04c421f8b23078e00cc07a829b1a8e327a07ac0f50d8e17640d481b304fa54e2098c733063e07a407586c710a6253413e866d060a0c2c1fb81d32519025e39a8b610c8a1cb43998361019e1cf41d9834104da1ddc3c585f702620ecc20f80a70f92025a136c6450e6a0ecc363919882eb171c0ba8d468483008407183610a3a2d3430e42339cda3ae408282410c32107c1fe422786c648820bfc17f0bb108261a6816b82d63364197827d041231fc197816b19b21b1c4c482331952033c13f8a4304da19b48d3846b0e5a191c3b5876f0eee1e2c2e38ce31232512c423822719a2142414c868284ff08cc654800516820cbc0b58cd90d8e032c336426d84fe2ffc0028b4107be0bdc5d74233865e05ac66c89890672128c119835514861824363832d019e09b43b38a8a86ab05ac66c8071078e09fc5ff820918fe0cbc4c480cf045a15fca3f86330b8e2854300829a867305ac66c8ca1065d08ce0b58cd9065e175411991a6841308240b58cd9065e17ac52183391952053c7fc816b19b20cbc2f58a43067232a40a793af0b9233941e3832b276a2eba19cc16b19b205fc0b58cd904fa0cba0b5c16b067210fc672433982d60ce465489b719c60cac03fc3c70b9201fa19cc49502d507860f086fe85ef5444a22856b080e0dc4213842923924464088820305ed05ae13f8bff175e101c0028b41084e10a4088816a865f082419c8ce3158a0cbc66c89e919ca0d545d78c5f06d31a9419583c686ab0cbc66c959315890ce61978cd9069a00145a08ac504ca26dc8e48bae865f0d3413f8bff158a0ce4521800516820cbc67180271e062ebc202832b2a8a0f1c2e3837f1c9e161c50a862e865f00145a083f1136e44fc1978bae867309fc5ff80051682286467189b704e62ebca5e8ca884ff0d3499785c7000a2d0450783ef11ca0f1c9e38ca90e5e1cc413f8ce30b0e18bc50a813b14860ce46a0427f869a0fbc9e3872d265e2394654827f19b200145a085c728be11ac6a09023148509fe1aa8a4304fe0d343c68a0f07de08ec1e384490d4a0d9c671435586aa32a40028b41029e0d3499785c7141e17a41e3435591ca0d3213fc00516820d54562827f18be336213fc27f148600145a0834d265e171c9e4872d06d231fc3d286b9291a32a21b4c34d04fe290c4728a0f195210c41e3427f869a0fb499785c70f1a))) (q (ReplayFast.packedGroup 6 0x370c3168d82803314f44574015802a003439e873b0e8200646e08df9008a006c046813f008609941728d0b1b6a0cfc86383d5182d010e0068015003237e404682b10ef202b402183048033005402b808d0032010c39e873b0e8202c4022801b19ca03641ed91c900b1036600d87410e7a1cec022800d04ca342c37e86f70dd2371a058c00d1b8a36741728db88033023400a801900870f6c863401980ae003400c9265002a1de418280ad1b8a36746dc804309962d4c10793171c0a4d9c6f94043801a00543bc8057060a02b46e28db9061e00646ce8043068e1bec3748e04815b1cf439d801b13e1023602b800d0599016e39e873b0e82016c60b4057802a0ac46e9873b003609fa00cc0190562348a00cc0151a66006c39d873d001a348469686fd1a1627243a08045022a1de41668d1b011a1ef4132830b060a21948638d2b075e0ed42ac8d251a2e0c4c10582c2802b015c699800d002a02b402b866f0ef237e400c8e050d0e37a45a980d91ba60ac405840198e4e1c9436680190d1500560568057021e00543438df91c0a006600c8d9d0562374a00cc6fb062a1cf439f8019099613946f184a50a7a14bc4108d528033010c39d87410df6065c18a873d0e7e0d1c1328d0b2a1632fa00ac00d021e499414f80ad00ae19bc39e87411bf237a43838b5301b2156c36690191c5636740218ea10f521eac3fd87a720e637cc4328f711b72006400a916704d5043e02b8d3281b32d4c28083c681630c2c6ce886500863a846f991ed23a902b602b800d1b89015e056800d00ae0ac46dd40ad815a003402b8d211b8213c43378d9112521ec440b80d8815b003402b8d211b8213c41e3810f0cde1cec39f87790dee371c3438dbd0a0214142ad85c702360ac47158d911252010c3d487ab25121fec3db87a71b7e212c43284531a8a0c2c7b8808704d609a405880ad0d46249c097411b801a36ec02bc66f0236015c37c86fd1bf61a1c6f284df078e14040069265027e010c93892890f5637b43db857110ca3534646852f18cd015e337811b0246132c06c883d00ad04fe6cb82b11b99048e39e873f078e047426f84f11bca377c8ed8687094a14f40328dfb0a5e35340918d9682371cf439f8d2d0dfa046c1e3811d09ae349c69484a50a7a476c343852f1a26019469a8d1b02470c54410411b9a5a1bf4337811b25aa34bc2658d2d0dfa003439e873b0ef21d043578d0b107e1fec69182b11a3602343de84f5061634a443290731a55046e39d873f18ad034e34b8204811b346c32b8d26810f003409f8d451a7e0b946a14081878e173c3b24075801a0b1a02dc2651615016639e873b0119015e3d9892e80970c440438ea0807f029c666400d801a0f1c025803f0102015c2ba923500b20474693405985823734006803f00ae0b042ba923501020a641e3405780b60204025800d0e7a1c9c392873b0d2200441ae80571a52379415e805900e9015e006808100960f1c26b80571a59016e025805a8103012c069403f809600fc02dc2b7056a348a01fc05b001a1cf43b9873b0ef2046c160803f04f600446e9403f80b600fc00683c70e7a1cec04080110ec60d7467286a715a90206040811b8236012c00d8d328237016c025800d0ef61cec3bc8ce5023615340c5405b8e4e1c94346805b0e0d046e025800d0e7a1cec39f811a80b71de4006804b0ef61cf439d873f056e0abc69a8d331a36006c02d88af023712942d28d2680b7006c025800d21f634ac39e873b0a7a50846938d1f0cae1acc684404b809600343bc90fb0ef6046c02d88ae82371cf439f800d094a0f1c39d922d0bb2046a03dd33713f1012e03c800d078e2d4c00683c709e2137c6f2403f801a0f1c39e87270e4a1cfc3a082e3007e012c15e8a3d055e2954262807a823737842758dfe80f7046c03d8ed51a5101ee26884df1a4d00fe091803f00af0b046e6403f824600fc02b800d078e01ec69681379bca137c6fc4123807e015c171800d078e016428a807b801a14f400683c70e761cfc2ec81ac80b300343bd877900a6016487d805b8a7a152a02cc2c11b960b0400683c709ae374a02bc00d078e1dec39e873f0ef2353402b8d49094a22bc2a88d4b08b2136425580591a25015e00683c709c6354a01fc03f014a0b8c00683c70ef61cf439f877900b601ec03a88af094a015c08e81d31a4d047627584e31a59015e39e873f001a1dec3bc80a505c600fc02d807b00ea22bc252873b0582015c6e44075878e1dec39e873f0ef2379427184f11bba01d4694407b80b60294006877b0e7a1cec39f87791bd222bc25280571bc5016e00683c700f6137c269805b1bc501ee03d80d39a6602061608dd280f7029400683c70ef61cf439f877909a2135c6ef8d2d00eb12940b2834b0101016e191800d0e7e0d2c170403f814a00341e3877b0e7a1cfc3bc803f094a0594457805b00ea137c1a5807b010301642c4407b9a3e0ba468d403f814a00341e3877b0ef200fc03d88af00b6134403a407b801a1cf439d873f0b4a006c03acd9d05d236e202dcd9505d236ca02bc0a70b4900fe6c982e91b610036006872b16c100363bd873b0e52015c01f84bd001a15b42b9805a807f029c03a85c70122015c3b9873b0ef202042b8870b0e0e140413c861f08d6219403d89211a6a37ec6f58d550b2200fa040c0570e7a) (q (ReplayFast.packedGroup 6 0x16602280590d7e029c528822d135600145a8801100162b4c21481e7011e050c0a788c319722f9c0348bdf191e21fc6a7803b0eba06dc4c24059800a029c528801119e633f4897840503ce0c4c19b89a516a20164569826506520dfc5ed807480b300145288011225e10145a8863b045a26941718059059e1adc94e887f08161e041bc8633036e4a0494f814b087501d66728b23082204f2034c0950d7e1274258405ba7d22bb202bc8b92889011602b8045002255bc5fd404580ae0114008800515da2dbc5de822d17762864897842d1506101419b8059059e23545dc8c5512222eda02cc3fb07fe0dbc0db80c50715015e0228a03000a27bc0088a1302ea293a022ca3f008a012e0088bfa808b012c21f8cd500220dfc116912f080a102c20483fd07f606dc1678045134a33f436886b703b6079c38b86410c86052c0a28343205a0c32022c75306fe0112025c011000a2c0421f8b510ea60dfc8978405008b0ff4a7983dd0789006e1168ef909da18ca008c011008a1d14274801a808b006c2098cfd10be33fc1bf83fb059e1b4435b871701b9006e00880a7177e1d3400d8cfd0da20372021c00516a2317c5694041829e16041c783c704ba0244557819b0649006e008801b014e33fa00dc0a70082006c0088cf3063e004445340418022029c5fb8cfe8037001400880a716a100460028b3d0082004400d8cce8083283c1e383ef27c616bc104401b91ca329450783c708ee555451f401986de0ff200acccf002300cc66a400d82120072001c0430032000c00a87270e4a003402282b90d190036001800d0ee61de438883c700361cf439d8707002237a426a8df880330f1c00d80191b96136c6e94019878e006c00c8dc909ce374a00dc003002a1cf439387250e760104021801b1bfe004434682b91b9d01060218040808b00641e38003001a1dcc3bc87110ef61cf439d873f00224c5c7028dc51bf2378c2a586fb0441010639d873f0bb1000e0218045002a1dec3b98779078e06a40ce80031ad21a2426d84e71aca00646b14003808a00540d4804b000647bc0068dff247632ea001c045002a01043bc800d00060c2c1f582b9022e0c1404e82e3033a06440d48069078e012c3bd873d0e761cfc39481491b12370c6ba8da7101637646be83f70bf244840768b0f2129010615f801480070054022819d03520f1c025800d0e7a1cec0018041029237fc91d81ae8083356c0408d68800701a400a8045033a1dec00187f503e60fac0d4804b0082016c040800d1b86016417283f71b6d000e00a8045033a06a40258075010e000c02b81491b31015e00a8045033a01a43bd81f90096015c0d480750e761d0413283eb13f22c2c69d83f702920162001c00d1ab6357c175800280eb1cec5654069808a068c00a4059801a37646e184251b11012e02191ef25a9011600a873d0e7e373402183c71ba6138c26b8dc92406372a021c091002901068f78d98807b029c6574015802a006e006923a802b003439d873f0e82010c02c801b00d2499403a803d07b6020c3d48045034e0634025833b014e0054020854902ea2ed2020cdf51aea37f42ae820d05dd005600a8059003600f41f5804503320634021807500960cfc1ed80a700f6010410b877b0e4e1c9439d8729085e186c8db84431d7218340f281d10c3e040c6aa407b801a49946ae82931aae2264080404b807a01140d381990096359c0a48df4809700f41f5800d00ea010c00a86fd1d1a1cf439d874122ae305c3128b0a808b003400a82c7014e010c03a803d01620f6c1f5873b008a0974025873d19be0cfc39f873d0e761d041c88a7716763d04116828d02e653bc4fc404b8e761d040538b0b2a462de2022c03d07d601641ed80750036010c00a8045014e02c412e80410e760034932873d011a0b8c056807b009647245e3407b82861cfc39e873b0e820524116807b0519012e44e86250dfa36948e4804a816336346c340ad81061ec4407873b0e7e1d045f78b0b068a053c06d831102163602046c73b0e820234090825d0e761d0419f897914ed023639e873b066901d6006801505960f6c03a873b0aa501d600680151d1a1cec3a091c9032d00f600680150595006e691803d1a2a006c02c83c70342141a01ec08d00ea00f2046c01b00b2141c1e34075834e348a01ec1430036349c6968d190c5634c403a852f0a6214dc6958d13014601641e38015001a1dec16382cb0a0e14040ca845f284a44f401e893d019901d602c80751a5a005468e806d008634643158d3100360f1c00682cb0a0e0f6c1f581951a2e07fc18b8d351132349444383a116ed01d60218d2d0dfa34ca00dc04504ba11ac69680430e7a1cec69986fd003634449b88d0a80b3005400682c709961cf439f805900ea349c6968a3d08ae34a426b8d3280eb016469684e31a65016602c80751bbe04746fc407580b2132c09b873d0e7e0054006856923b501661998045802a01d200cc73f0e7a12943bd87790031010e0068dc11a42010c2788dc4808701140068dc11b7606840cc8042808b00346af80a7008a1cec3a0873f001a348400a8d9f24ca05246e18dbb032a0fac6b888831da6109a02bc73d0e761cfc0a88cc0808b00346e08d21002a367c932800d1b76074402080451ae23b4c0a48dc3034e360c2138e16808b00340ca818d0087) (ReplayFast.packedGroup 6 0x6dc32680a90bc5008600280210b2e002c053863b035609741ae8edf0e1e1ddc90e865d06c202da0d5c02306ba483a011c35d004506a65f7912f146506560ca8429027105b6143800a80470b3c00285970016029c31d89070d6d006e0058597014e032c0d38423006218ec011801b078d00c63078a7d0c99008e2cb800b014e032c0d3813b0a1a18ec2e98031002206a486e8023004a12642c6816c806318042cd8c8b11ee121c1408030803704ec0468109003621ba0d4c5970022193409d808d02124eaca22912f059e05242028cb1039d069e0058597014e0084303861b06c24834235937104ba0d7431d870f116e483a065c6c30c12032c06180210c3607220d1c1c5002105f603a8140819705f4065800b014e051c03a814882fb090c02c40cb8016165c053863b0b2e04ec1bf80cb002219340be93ab1f2a17920d0c60902a606763c887da83371b2449e835b02650576116815c833331541a640a7814e337a04cc0a7013102d605380b4832b029c13740f3814e03ca0c8c0a70795063605385648317029c3de4187814e09220c2c0a70c3d060e05382968303029c441417d814e23fa054c0a7015105c6053895882d7029c46d4159814e265a0a8c0a7139905360538cea8293029c5da4147814e2d1a0a2c0a718f105060538b9a827f029c559413d814e2cb209dc0a7190904e60538bec826f029c4a94135814e28c2097c0a714c504ae0538af68253029c59d4123814e2ea2090c0a7157d04760538ae08237029c5464117814e286a089c0a71595043e0538a768217029c4fc4109814e2922083c0a71419040e0538976820324e489540419cea11ac02040ef829a065a076c0a7049241b2057c6c5091a02ba070ca5f00210376113823281b7166c008403986fe00e206cc143019b220400840cb8b3604ea05fc1c301861b2412b80be818b17dc00840b19d6e0042056c473078d0296360878f00c5026e962837f04b6402a04ad4dd17dd023e0a08e5880e31df4185405980e2300c02c8a9503fa023202cc08d00e2300c02c89b716d9016602c8bfd000a564c57f407180e20f1c2c3805917fa1a9404681eb17de12bc3f6820880e3023402c8bfd011e1a5c038408f811a001457f805917fa242462f818700e34ba41044059811e2f8402c8a1100e2315400e4071811a00cc6018c010da2082461780110e960b7c3c182cf0c1e38da02cc08d0066300c0478be1000a2bfc02c8209070202541e38a9500e232840658bee80b30234487815516da52f402c4095811e2f840558c01011a00cc601800515fe1b441c082df27220f1c167840500e22fbc1a481292575023e0028aff011a00cc601890f0d8a0f0c0be8a1102e22fbc0388607093a127c3d28139078e32842e38555026a183c8a7408d814e3012001c003284d021e00188308107000c3f440818006218203dc003098501a600192e080cb000c922406380061dfa01cc0030e7100de3018010802b1d4c3b54011802a019401c80370f1a004403183c704760fbc22483372846193c0b58cd50d3e1b8a032c003002200dc3c6883118f5018e01b9457002901662578bee807300dc507801597f6001459e803900ea005201cc037175626dc66a8bab002a00dc1b48bab002a016401c833f006e0cac1e380632816196438e88b11969018e008846b08ea11dc63788cf156d016601b83df0c6e004201cc037002a2eac1ef842d084e1c1438081130812102c3c086d30daa0b5c000862504ce0c6c30d9025056e38fa00ac03902ea005201cc0391755011634f83c6807300e400ac015006d00e601c8ccf158201141e385870dea00dc62a83dd0dd241ac836869f23c90116195803680730b8c0224037814e00e4679806304ba016401b8cff0d860d7418282cf0e1e1b344218cfc806f018c01c8cf300d2019401c8cf3006e323c32a80e119f901a60318069007233cc002807b181e2d440ba8bbf078e09740ea80d280f7018c03483c704ba0f3c02c406980d200e46798cff0d4a00dc647847500c901a601b8c8f007233cc23a825d00b21b0c1ae830b014a15fc29f4065a81633f2031c037191e00e4679800516a207bc67e803919e618ec1e3800516a200dc6478011072245dc32e8143197211ac2e9810680b300145a88037191e00e4679801115a609941c5871f0cba11ac23a8479078e324c65c404384ca469201cc005008a002c67e8cff02b2303c022800b19fe2d4401c8175177d00e60228cfd0b86026a01bc011008633fc4d58059003a05f401b88cf0072019403183508073233c06186c10c1612ac71780ef0482154201bc01d007200dc02dc0250515016600e88cf01be121400280e2808726ac008804319e617ac3628faf00b2123471788c303090166008804319e63ebc2f580590e6a191c324818480b3010c35c8cf280af06fc07f40438086011600e80108087010c0028b5101a6004406186c9008a0c1c62e833706b20aec12e8c0f2392109c4ee8bbe808b0b3c4888cfc808700440228042809708d4a814045821233f200cc477078d0046002804b002227bc116805900b500460258045002200cc00c89b700ae2eda00cc045002226dc025801900ea280a00cc0110096011400c814f00d101d609582f680d344bc1398e968033012c94081b7225e0e34202801880b300444db80448023004402c80a7181d)))) (q (q (ReplayFast.packedGroup 6 0xc0a3800b0e6e0ff40db8109007a4acc02c400b8016001c006801b0006042405380590b2e051c31d8075045a008c307836103f606dc3e3803c804708b40a380210c66008c0a7804f0291008e116814705c6040c091837f26c6013c216842907f606dc0a5831308160b3c0ee843b0d75006e0038005004500360068007011a006a006c01b000e0084025837f07f60b3c001800b014e165c00681b710861b7429782e3012a01445198103013606a494f822d0816011c80b90ee80a32474006401b800e0084025837f07f60b3c00681b70016029c2cb800305c642a409c88430db61b740028147003604dc09a8163028a3bc40ed81df07220144114822b22f1012e002804a813728cc9408bee809700340db800b014e000c0a3809b00961844676409b8046001a006c597000e008400580a724fe0ffc167809b034e003204dc0070006002c053802124fe4d8c0a383fd06de0e34025c0b500ea060201fd1c90281001e0a6800b014e165c003837f000a1b4431d82e3028e459c42182cf03560fec38d8405071601640ac8789084e10a412385630686012a005c17b0136002c2cb85c30331002e2cb83890016045c01f409b8712002c2cb800706fe026c0df4007800e165a01fc03f17de268409141178006051c08b814f276a0e342a981510b2d045e08b812e820f0e240b18194814b029401b874d0261038e083812301c6258c0a040e382360964776407d8b2e0d34071807d05d2143a08bc10702ea045a0b1c145029e04d20a8c71f06de1c6c0d5412d844e154a08ec2270239033ea05859681970b3c0714035806a0e14127824d09fa4212061c0a7031609fc0cb40bfa6e2165a05ec01f050a0542051d0dd0b2d02760d68196810f028c0fe407d8db21d2c16f8a250f09019e23c91a480c7000c00e405b81fe0a5410a8e8f0021012e1018942801b4a74289813a800f053402c89a10291000e00681c700061b240618087000e1e441e6809d0095000e03380a70b2e18ec00681cf038e000c01083fd0e6e07f428488a8800700340e3800326a21da4031840500fa259402d407d801a071c001807d0b2e14247c7939708da0d340ce872f0e661a2a031c0030b2e00340e781c707fa1cdc0fe819d0a1211b41a64003801a073c0e3879100c6000c1ff83fd05f61cdc0fa81fd025a0042001c00d039e071c05e82dd05f60fcc0fa81f70c320854001805b03fa188c0ea81d3017d000e2cb850908da0d343aa8003226e149c07080bf82c643fa05ec597039e071c20087370e621cd41bf81fd002214247c780cf113211b419886950699003605f800d00ce029c2cb80bd063e008493f9363028e032c289817d0271032e31d88a8817b02f40a640bf801a05b205ec00d0dea02fc05e8086817f06842cb400d819606c4043879100ce029c0db80cb0b2e06c495a81b5001a083c1ac80be836b18449ba803e8363165c0a681a18a8204ea065c1b7000e068430880cb26ea05120d0c8590b2d06760e7807d03fa00447c793970ade2254044417b800a051a025c60b0186012c0e388cb00fa08f434280ff03de016a0b6c087000e02f6465823b0f210286a7c81fc80cf17ac0b680a1258202f40d0859718aa0d340c2863f185e32243a5814522b2163c20280670e45038e2cb834d030a0b7a067c40107fe088c99d40bd82da02840e7819c814302840e381cf01c61f6c5e580cf0ade07f439b81d503a60ff41448251087210dc05e821c819f038c0e781c700fa08f45e580ff045e29348db804b0e6e1cd41c3838507fe0ee417c81fd164e092a050c53b019e1f64050827d06b206c2067c19904fa024c1ac817b194217ac244820d02da19bc37486c704fa144461880cf04aa29343d7857909ee24aa0d8c6c7061602f418282dd03620cb40da416f8502417a071c1cf038e016c070801101461ccc23286c704a20a241e4866a80b7071c0e78204800f01a4305878b004208fc02d800702de0a2a02dc0690f16008411f80df0482038c1c3805a85271a2c1a6428d9d8a40841758fc0850f18ec32e940b041e062a140d0690bba3da213fd5230aa509ee07a80c4821f043c9a2810a8197001406542798412081c66e427587da0a9a139c0db01ea16fa137c34d040e029a134c26920d509b626683c684d7135c1e3426989b20f1a12dc4e5078d095e26f83c6849313b41e3424389b60f1a11bc4e3078d08d626883c6846713ac1e342278b0e0f1a110c4e7078d086e2e483c6841f1a941e3420d8bb614aa008c5f9002108162fd801083fb17f400841fb8bfe00420f7c51f002107060e080108397072c00841eb8a4600420f3c521002107360e68010838f071c00841d58b4200420e9c5a30021073e302801081eb180400840498ace03d200bc049002d07262478274838b551442641c380d60c9a06bc0d7094906fe52e834c807319143aa8038835f0b4c1e386a50f4a029a0d6c5830279013e940804f225d06ae86d9341264d06569da813c827f11d41e3410d89f2490205bc843014d02a609e8265027d023600281a680430084002831f0047006c046402180461b0cab5840500420d349c8859680430c7c2028021000a09742cb800b032a008c05481c7021a38dc2008f8f04460dfc23840a9816e0fd405440b7804602dc2004195814e06548bb81a8816f10141bf864d08c502a600880230802) (q (ReplayFast.packedGroup 6 0x3be412486328037001400580030036051c06d8607014e25540894025801601648978108801b001c005c031005a000c01e800d0c0e1b249d9803b004a002c12e911d241a029c23580be804b165c364800305a600943fe80a7029a083c6204025800618442cb82d300c6097401a8025014e02fc9d88221046e18ba012c0030c0e0b4c36493b3093a017401281c9126d00ee001802d007a003430382d3000a051c171850921f600ec225859d023e0edc0f38143033e06243088e1f007e50a43fe403f8b2e029c02085e104ce132201dc509000600b401e800d0c0e1b249d98597000a051c01d803f03de184402d87fd014e4a74167829d0102483a02dc0030c0e018c12e803521fe353c020815b25f501062cb8003014e18ec4ad85e0807f000c30386c9276600ec717888d1d4a022405881cb039a066a01dc6c92a8100362cb8005007a051c01d8031029a000c3b486d102a200343c1860f0c2203d400880b1039a002c284825d22ce0e3c053814316c60a2201ec03d00c600c4020859700761da4001813b029a1b4408487830c1e18440898011015623f201ec041007a1cb43978031000a000c0c3809d007e125c41d403f8062060c0538265007600fc2c1814c808300c40028041014e00f4396803b0006051c0a6811304ca06bc32f806708d6050c02d4041800617b4016403d807a0104038814300ce044a038c005006200ec01e80a70082000c169805b08d60a1c2cb4067800a00c400182d3014e00ec0618227041e1bfc23480ee80b7000c1698e291a7a03342c687370b8e1844080812d0c5d010601e8063008211ac0898005014e00c405f80a704ca02a404e810e8083001401880a7000634e40c38041022500f60168031000619142f6803d19c219940c3846b0276018c028c0f30a7d00f601680030bda01441388283007a1914018803b0ed21dd43be86630b2e1b440068d4f0fba446c4b98c2480a300f4016800300761da47a88aaf0946123c1e085971ee231cc14e403d8062053201dce91005900c60188923000500c601d802d06ce00c41ea88628063000c002836700621da44838782807700ec8118005063e2fdc053803d008208dc131813d01524692020c13b027e02fc132810e8077165c002831f17ee029c067803b276100f618f8112805b0014016834d0b2e000c3a586d900621e0a016c02d008200f40534041805a0614374800307d60102016c18500060d342cb863f005a12743629417096100b600182d3030a165c1a68005014e09bc01683590d9233d2016d3b1031600b408e86fe809706cc0014041935a03b201ec34d027605342c180d30fd900ee09f80a88023036c13d400f807607340084003800a051c2cb804b0082003c0288769000605440c686d1007a1e0c0a78611071e097400540418226016c12e8265014e018c028803d0b2e012c37a8109029e01f4748946f02a21b141f580410275016e01e806328020422022c0450fd9014602883eb009501460a6804b00a20c7c03880a700b605ec12e885f01c602940838067007901c60a68bf70095016e025902302990146025814d17ee029c002805102520c7c090826502c2351c2ec8fc280a3053402581611a8e0534025816117ee029c00c831f204600141b385b3032205cc2d6854f009a099413087190e4216442c9826f02d60bcc16283ad0faa0a3c7ec812a808f0064023404f8da2165a025c05900c6001c01e8113000a051c084814f02b9011e107854e805f050c2e98272804b43ec2a5402387be009472080230042416a011d5a30eee1dd41ef9545092a43ec835825b20a24a3c22b898b01e2008a012d5a30eee1dd41ef8495003e00840128e3b1c7a43ec11b8e3908ae008c4c54025803e568c3bb877507be1254119806f2096415422b84c521f6008e011855100be05548ed4023a48e51bc25240218042095c1358e3c804309a4720400f9d22515c18f9339030a165c1678093016d000e0018108801b02f40b8400b800e000c00580e701f6105c0e5822f0e6e0d640068777006e013c2238025042e149c0fd400d800e002c0e580e701f608bc39b8359082e0ffc2cb82cf070a1cd405c80f903fa142402d84470eea0c2c007824b253a029a005c00b01d2001c1a782db241e000c18180c7004a03f4010802e8017001c005800d06b2008600380230e6e00843ba877d00220fd478a40218e6e0c141f983f900221ddc78a401183fa44dc008400d809600940058737000e000c0278047001a03fc06381eb00420c0a006c007063e49ec2cb87350e621cdc00680a700a20a441818119088e0fd40fe85091f1e11b414940518e6e0b3c1fc80a0809f1df43bb803700e2177c06383f30232111a025c359000d011e0058737000e1b2401b802303ce07f41fc83590609008e01b80830d920e1c39b8e2f026603041af830903de00861fc81fc801b1cd400680af196638ba006c73504960e141c3873700060d643ec887307e60fe4455800f088e1ddc0fe400b8016001c18f814c8017165c00581bb014e18ec368800710860b3c0d593390ed1002e2cb8007063e108c00182e3069a002c053800d0d8e011426e943d093617342ef400d8d8e165c3688701066e032c182400b869a18fc36880d302fe1f0c9d884b90e0219e4036831124b604542ad880d055a1fe42079042800f001400d80070042) (ReplayFast.packedGroup 6 0x40118003002600043a9802f0326511a000c003002600040178007004a00240c9819f034a3cdc7858f81001619bc3a88595005250cc81f8777003e43ec03d873707ea00f200fc69305da1bba005c02f0012064c79b81a51f0207fc8358007204200940098001003e131c82f90550ac25242004c00700260b2a003c0030026002401785d5057a38f483580070466412c4c58457001628f2012c00d0aae408401281e9207d0096012801300020c44036802f00560bbc17387a907323cdc0c98189031e38f478589bd1f0100ae017820b04023cdc0c78f80804b00bc1f38111034a3e02009c00d00120acc71e8013054a41ac003823300c2412c8369235247e07a48348781207d004e00182b300460acc10880068013000c01780090b2a26dc0098193033e069479b8f0b1f0207fc093802500720adc8104025800600bc00981931e6e067c78581271f8201340d28f8103fe00242ca8001048a007c82f802b00060004004906b0b2a4df483686730411004e01a82c88013002414782c90026417c7e08009048a00bc0c9819f034a3cdc7858f8103fe013409380250057415422881c2804b000c006802520d600bc0c98f37033e3c2c0938fc1009a06947c080850116004c82f8009048a01b42ea802b0cde07b401491db207e412c9358657089e0b8c072402b800600bc2ea937d0752262c83686690062412a012cfcb0011004e87d8009051e004c00fd0fb20aa41ac33a820880270b1409286928013000c7e0802f000a000401a8193033e069415b8f371e163e04810906b004a1d44a198775001200ec762828d00260c2c01581d9250e273c1b883a28013000c0068035004a1d44a198777054607b4835801f056e408401781a51f02022c7e0803f2096195c11a905500c2002406a8461097e194c02b803c807f000c006905f0ea250cc3bb82a503da00bc0d28f810222064c79b81ff00d602147e085d500ee075c0329055112a158401e82f107f240fc10c9008807b07f429d816e804b000c01a82b7204200bc0d28f810222064c79b81ff033e3c2c093806b20d63f0401c839f2b460a8442787770faa1f5c3db87eb10923b1401d905f007a332482a85610cb601cc4dd831320da402481f86f107ee009201ec03b0eee1dd4810802f034a3e0408881931e6e07fc0cf904b0a9608d4817805320aa07440f98291021a08c41fb830120d100ee001802f0baa4c2c87d904b046a415201cc00302223f04026906b005e1754863821120124154123830f046a0dec825905f06964c2c3d78ec5005640fa01ac0031c7a00bc2ea802320d6001c119821120961d440f684a523b650cc02f87750eee22ba017c00321e200bc833898b20960884835403181ba00640dc402fa0ce4154121906a804b05bc1024021843602b46a0401b801a01d45f7400f801a000c0078bef0036329c4af8b9d00661d4caa283dd02aa32b42e3820928ee101450c854306fe523c55a8c6d078a0ef4340401b801a55bc5f7400f800a0034001800f17de08b465680110ea610a41128227041e0782008c00d17de32b45ce8175165d003e007800d17de08b49f48b9c801f26dc001400d8006283c007801108d600340568019003633740108c82801b006c00680248023006c0068011004b003c6564011801e00940088a470037006c1138045041100460018011265e171c6a0402d8e960822012c0030f1a025a008c003141e000c00880052846003c1558209008a2d12007c00307de4cbc3c68367001e069427f87148037508c0014011800a0034597801b08d600440028b3f0043000c9e4872d0d71006e001932f0b8e006ca2580368037000c008800512161b1459f401192c6000c5078005001a004403f8b2e802300145a2400f800626dc001942304e900364728002800f0084003905a8017000c3a893cd0782404a003c06f20a9000e0058007000a002c02c802500360044006813b00060144079810908d6036474f400d804a006c016800d04c604ea006c00301ea036c018800d1ab202cc32486471496003a016c011005e044a008c025006a070400d8003005a059c00180f5019a07e47598010805b009400180f50016003406d803102a600d40e0802d03c6079413980cd034a233411c801101fa03da008c00d000632f43118010806b009400d800301ea036c05881fd20661a3a016c003004a036c006802d091e1a3a016c003004a03d406d801b005a00d40d180e103fa15bc8db81f118a6291201ac003001a009407a80db0062145a016c003004a03d406d802d0063027c043402d8006057c28b800c804b00940168611003e000c0068153021208b477c863300aa0922016c01b022605340278add0b0604ea012c113004a00b40a683e1069900be0848a19029900b600d8113001a000c3088063028e04ec084815d045a3be40a186330b8e094c1314025828e19bc00d800d02760bdc0a480390b1a1844051401b80960036031802d004a1024205800d014e00bc00d81590276044c0848005028e099494180430f7e0e2c23d833d0e420dcc308850b0bc100be006800301b600c47108113014e000c06d80f512aa00140018031005a006c0858099005e3a7a018c00d00c600c400d813a8063029c09f801b04c60142016c00b00b1006e005805900c604240068005028e000c00d861105a6029c0898c5f045a))) (q (ReplayFast.packedGroup 5 0x22007c0011e7e41dc1cf905d009200bc19d8278801b001400380010076013c00f803d0b8e037401881b9008e09e42a74005800200ec0278007003e00f42e3804b000601043ba8777032602140cf81a50cda199c1e28be308d62d8420d808f07ee10f40e6920f0fea02ec29c80050b5a06e2002c001073e3cfc7878f89250e3b2a000c02f00460004006800f00a609740198005176647245a2400f84120034019800f1766544436c8ce6801f008c1138044801b001c007803d002200340098cdd0003089c00040138412006410393f6801b00bc008800f000e00f4002801300320034104820728162d0a006c007007a00440098019001a003c104820707b2004c003803d0022006400785c70412081ca0583d1006a2b1c03494ac80272eb40028b3f009e1cbc0088007007a003400794450c1e101c01680050c22004c2528c7d04c60084056853f239246843c2801720a1004e01b8361018900460068b9d194e001400d8b2e801f008c028866f001e00fc0008263044e00ac17b8b98801f001c00f800f0002089c00e8039004a1ddc02888cf01be03240b284590a12399414580d7043e09dc1e48105036e07bc94d8cac801f014400385c7000a003c014800d002233740098019168a35045234011800a0144006866f000e171c008802f0c6a01341168027140900a6003822719ba007c11380131592006400385c7000a05cc132927c8023001c2e38005008e0042007c2e3005200040288227005e3374113800f00ea282a007c0070b8e010c00f800e808700646a0402980a2001c2e380050002089c068802913ee234c3a684071df208b43c2861705fa10aa01fc00505560002011c03d000d003600f80078002010c003803f001a262c011824902ee416a011c03f001a262c82b826b20e10036021803f004641341369057098e49042ba800d1629008e021803f02ae05dc82384c7001a05dc82385750ae62d52004d0fb24820312003c0070011000e0118002802b005400140338066000a029c1ed000501462ca8002801b00340f4404fa27e000a026c00d0631012ead180028087551400140419d62000a01fd0f1000500f62eb800280771d4c00140398ea2000a01ac78b000500be0068058805700345f54029801a2c22012c76b0005007e2ea80028027003c51d400b87e2000a003c003095e17540034009800606f400680030bae25b4112809122521cb42838811207a115c07e80eb01f6223c0e2836d2366037c902817902d1001e048825f102203ac07d81c48003000c00085d7044a02444b69129065643ac3978811042640f43bb80eb01f6031492481c502de078c5c840018006) (q (ReplayFast.packedGroup 2 0x64c000803b06fe0f12002c005000200ec02786e8800b000401d8007000a00340c982b3288d00360008007001300f400140058002001c01e80050006000401d800703260adca234005800200ec0278007007a00140068e43205241dc0c9819f034a3cfc7878f89024e044400a90790eee003c26284610c22) (ReplayFast.packedGroup 1 0xb0002001c0048003000e064c00082a52ac5000e0008007007a001403c8002800b0004003803d00060014307800d080a00b43c3400d800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39636 : (runProg 6 (evenMask 217) (s39636,get4 s39636 0) p39636).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3906 := (m.poolC true [21] [2, 4] 0 1 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h48 h54 h58 h61 h63 h64 h76 h84 h93 h94 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u112 := (R u48 Z2454 48)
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
  have u191 := (R Z3882 u208 208)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s39636 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3517,Z7631,(R u1 Z3 1)⟩,⟨(R u7 Z713 7),(R (R Z4957 u43 43) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R Z5621 u43 43) u107 107) u117 117),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u126 Z2380 126),(R Z6702 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z4190,(R Z7782 u104 104),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z905 84),(R (R Z5213 u43 43) u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1735,(R (R (R Z5721 u43 43) u107 107) u117 117),Z1735,Z1735⟩,⟨Z2655,Z6900,Z2655,Z2655⟩⟩,⟨⟨Z334,Z4422,Z334,Z334⟩,⟨Z1121,Z5344,Z1121,Z1121⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5853 u117 117),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7107,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4592 u43 43) u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 Z1276 121),Z5446,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2042,Z6298,Z2042,Z2042⟩,⟨(R u63 Z3231 63),(R (R Z7448 u28 28) u104 104),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3645,(R (R Z7692 u28 28) u104 104),(R u65 Z21 65)⟩,⟨(R u71 Z749 71),Z4996,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1604 u127 127),(R Z5648 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6759 u104 104),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4247,(R (R Z7825 u104 104) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z948 84),Z5245,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1757,(R Z5748 u117 117),Z1757,Z1757⟩,⟨Z2674,Z6947,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z368 71),Z4460,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1149 7),(R (R Z5364 u43 43) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1902,Z5986,Z1902,Z1902⟩,⟨(R u57 Z2947 57),(R Z7168 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4635 u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1358,Z5467,Z1358,Z1358⟩,⟨(R u121 Z2126 121),(R Z6410 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3324,(R Z7484 u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3794,(R Z7737 u28 28),(R u1 Z37 1)⟩,⟨(R Z808 u112 112),(R (R Z5023 u43 43) u107 107),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R Z1653 u94 94),Z5670,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u57 Z2524 57),(R (R Z6846 u28 28) u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z292,Z4289,Z292,Z292⟩,⟨(R u84 Z1013 84),(R (R Z5277 u43 43) u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1813 u107 107),Z5777,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 Z2812 126),(R Z6990 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z436,Z4514,Z436,Z436⟩,⟨Z1198,(R (R Z5385 u43 43) u107 107),Z1198,Z1198⟩,⟨Z1955,Z6050,Z1955,Z1955⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7267 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z629,(R Z4712 u117 117),Z629,Z629⟩,⟨Z1388,Z5494,Z1388,Z1388⟩,⟨Z2186,(R Z6514 u104 104),Z2186,Z2186⟩,⟨Z3382,(R (R Z7526 u28 28) u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4056,(R Z7755 u28 28),(R u65 Z69 65)⟩,⟨Z871,(R Z5052 u117 117),Z871,Z871⟩,⟨(R u65 Z1700 65),(R Z5698 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2596,Z6884,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z317 7),Z4320,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1072 u117 117),Z5310,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1829,(R (R (R Z5807 u43 43) u107 107) u117 117),Z1829,Z1829⟩,⟨(R u63 Z2843 63),(R Z7027 u104 104),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z476,Z4559,Z476,Z476⟩,⟨Z1223,(R Z5412 u117 117),Z1223,Z1223⟩,⟨(R u7 Z1990 7),Z6134,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7336,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z4933 u117 117),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1431 84),(R (R Z5599 u43 43) u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6614,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3443,(R Z7578 u28 28),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3545,(R (R Z7647 u28 28) u104 104),(R u1 Z7 1)⟩,⟨(R u7 Z720 7),(R Z4962 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u63 Z1562 63),Z5627,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u126 Z2393 126),Z6717,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u84 Z183 84),Z4207,Z7800,(R u84 Z183 84)⟩,⟨Z909,(R Z5218 u117 117),Z909,Z909⟩,⟨Z1741,Z5727,Z1741,Z1741⟩,⟨Z2659,Z6920,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4433 u43 43) u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1127 u94 94),Z5349,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1871,(R Z5858 u117 117),Z1871,Z1871⟩,⟨Z2913,(R Z7131 u28 28),Z2913,Z2913⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4604 u43 43) u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1288,Z5451,Z1288,Z1288⟩,⟨(R u48 Z2050 48),Z6334,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7452 u28 28),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3661,(R Z7696 u28 28),(R u65 Z25 65)⟩,⟨Z761,(R (R Z5003 u43 43) u107 107),Z761,Z761⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5655,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u48 Z2461 48),(R Z6788 u104 104),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z265,Z4262,Z7831,Z265⟩,⟨Z958,(R Z5254 u117 117),Z958,Z958⟩,⟨Z1761,(R (R Z5756 u43 43) u107 107),Z1761,Z1761⟩,⟨Z2683,(R Z6957 u116 116),Z2683,Z2683⟩⟩,⟨⟨(R u1 Z392 1),Z4476,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),(R Z5369 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1921 u117 117),Z6002,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2952 121),Z7179,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z592 76),Z4643,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1368,Z5471,Z1368,Z1368⟩,⟨Z2145,Z6438,Z2145,Z2145⟩,⟨Z3351,(R Z7491 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R Z7742 u28 28),(R u1 Z41 1)⟩,⟨(R u1 Z823 1),(R (R Z5027 u43 43) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1658 u94 94),(R (R (R Z5676 u43 43) u107 107) u117 117),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2542 121),Z6859,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z296,Z4294,Z296,Z296⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5282 u43 43) u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1817 u107 107),(R Z5783 u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2818 126),(R (R Z6999 u28 28) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z450,Z4531,Z450,Z450⟩,⟨Z1206,Z5391,Z1206,Z1206⟩,⟨Z1960,Z6070,Z1960,Z1960⟩,⟨(R u57 Z3022 57),(R (R Z7285 u104 104) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u93 Z637 93),Z4721,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1392,(R Z5499 u117 117),Z1392,Z1392⟩,⟨(R u48 Z2253 48),(R Z6538 u28 28),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3388,Z7536,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4074,(R (R Z7760 u28 28) u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z885 u20 20),Z5197,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1706,(R Z5703 u117 117),Z1706,Z1706⟩,⟨(R Z2610 u116 116),Z6888,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4324,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1082,Z5317,Z1082,Z1082⟩,⟨Z1833,(R (R (R Z5812 u43 43) u107 107) u117 117),Z1833,Z1833⟩,⟨(R (R Z2872 u117 117) u127 127),Z7062,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u76 Z480 76),Z4570,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u84 Z1227 84),Z5432,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u7 Z1996 7),Z6154,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3118 u116 116),(R (R Z7357 u28 28) u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z683,Z4941,Z683,Z683⟩,⟨(R u76 Z1436 76),(R Z5604 u117 117),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2323,(R Z6646 u116 116),Z2323,Z2323⟩,⟨Z3449,(R Z7591 u28 28),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3611,Z7661,(R u1 Z13 1)⟩,⟨(R u71 Z733 71),(R (R Z4982 u43 43) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1574 u29 29),Z5638,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z6721 u28 28),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z4231,(R Z7809 u104 104),(R u84 (R u76 Z187 76) 84)⟩,⟨Z935,Z5236,Z935,Z935⟩,⟨Z1749,Z5738,Z1749,Z1749⟩,⟨(R Z2663 u116 116),Z6926,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4437,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),(R (R Z5354 u43 43) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1877,(R Z5869 u117 117),Z1877,Z1877⟩,⟨(R Z2928 u104 104),Z7148,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z4610 u43 43) u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5456,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 Z2091 57),Z6358,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3315 u112 112) u127 127),Z7465,(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3670,(R Z7723 u104 104),(R u65 Z29 65)⟩,⟨(R Z779 u12 12),Z5010,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1638,Z5660,Z1638,Z1638⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R Z6808 u28 28),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨Z270,Z4269,(R Z7843 u104 104),Z270⟩,⟨(R u84 Z998 84),(R Z5264 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1765,Z5762,Z1765,Z1765⟩,⟨Z2731,Z6974,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z418 65),Z4491,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),Z5374,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1925,Z6018,Z1925,Z1925⟩,⟨(R u121 Z2957 121),Z7211,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z596 76),Z4682,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1373,(R (R (R Z5477 u43 43) u107 107) u117 117),Z1373,Z1373⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6462,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3357,Z7506,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R (R Z7746 u28 28) u116 116),(R u1 Z45 1)⟩,⟨(R u65 Z847 65),Z5034,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1672 1),Z5682,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,Z6866,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z304 7),(R Z4300 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1027,Z5289,Z1027,Z1027⟩,⟨Z1821,(R (R Z5791 u43 43) u107 107),Z1821,Z1821⟩,⟨(R u63 Z2827 63),Z7016,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z460,Z4544,Z460,Z460⟩,⟨Z1212,Z5395,Z1212,Z1212⟩,⟨(R Z1974 u104 104),Z6090,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z3046 121),Z7301,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z652,Z4922,Z652,Z652⟩,⟨(R u76 Z1423 76),Z5588,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2282,(R Z6558 u28 28),Z2282,Z2282⟩,⟨Z3415,(R Z7547 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4087 u43 43) u107 107),(R (R Z7764 u28 28) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z894 84),Z5202,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1720,Z5711,Z1720,Z1720⟩,⟨Z2619,Z6892,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z326 71),Z4338,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5322,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1837,Z5825,Z1837,Z1837⟩,⟨(R Z2876 u127 127),Z7074,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z484,(R Z4575 u117 117),Z484,Z484⟩,⟨(R u57 Z1239 57),Z5437,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2019 71),Z6190,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3123 u116 116),(R Z7381 u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R Z699 u94 94),Z4946,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5609,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2334,Z6662,Z2334,Z2334⟩,⟨Z3491,(R (R Z7595 u28 28) u116 116),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3635,(R Z7673 u104 104),(R u1 Z17 1)⟩,⟨(R u71 Z742 71),(R Z4987 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1584,(R Z5643 u117 117),Z1584,Z1584⟩,⟨(R u63 Z2415 63),Z6741,(R u63 Z2415 63),(R u63 Z2415 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4239 u117 117),(R Z7813 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z942 u20 20),Z5241,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1753,(R Z5743 u117 117),Z1753,Z1753⟩,⟨Z2668,Z6931,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z362 71),Z4450,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1143 7),(R Z5359 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1894,Z5970,Z1894,Z1894⟩,⟨(R u57 Z2940 57),(R Z7163 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z584 76),(R (R Z4614 u43 43) u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1338,Z5461,Z1338,Z1338⟩,⟨(R Z2105 u43 43),Z6386,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3320,(R Z7480 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3696,Z7729,(R u65 Z33 65)⟩,⟨(R u76 Z795 76),(R Z5017 u117 117),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1642,Z5666,Z1642,Z1642⟩,⟨(R u57 Z2509 57),(R Z6840 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z288,(R (R Z4278 u43 43) u107 107),(R Z7847 u104 104),Z288⟩,⟨(R u84 Z1004 84),Z5271,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z1791 u43 43),Z5766,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6980 u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4498 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1184,Z5379,Z1184,Z1184⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6034,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7253 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z620 u29 29),Z4687,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1377,Z5483,Z1377,Z1377⟩,⟨Z2177,(R Z6486 u116 116),Z2177,Z2177⟩,⟨Z3375,(R Z7512 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3911,(R Z7751 u28 28),(R u65 Z65 65)⟩,⟨(R u65 Z856 65),Z5045,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1692 65),Z5693,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6875 u104 104),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z310 7),Z4304,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1049 u29 29),Z5301,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1825,(R (R Z5802 u43 43) u107 107),Z1825,Z1825⟩,⟨(R u63 Z2836 63),Z7023,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u76 Z469 76),Z4548,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u84 Z1219 84),Z5406,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1981 7),Z6110,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3071,Z7314,Z3071,Z3071⟩⟩,⟨⟨Z663,Z4927,Z663,Z663⟩,⟨Z1427,Z5593,Z1427,Z1427⟩,⟨(R (R Z2289 u107 107) u112 112),Z6586,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3427,(R Z7558 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z141,Z4112,(R (R Z7768 u28 28) u116 116),Z141⟩,⟨(R u84 Z901 84),Z5209,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1729,Z5715,Z1729,Z1729⟩,⟨(R Z2634 u179 179),(R Z6896 u104 104),(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨(R u71 Z330 71),Z4349,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,Z5340,Z1108,Z1108⟩,⟨Z1853,Z5830,Z1853,Z1853⟩,⟨Z2885,Z7078,Z2885,Z2885⟩⟩,⟨⟨Z493,Z4582,Z493,Z493⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5441,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R Z2024 u104 104),Z6234,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z3204 126),Z7399,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z704 u94 94),Z4950,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u93 Z1490 93),Z5615,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2344 u125 125),(R (R Z6682 u104 104) u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3501,(R Z7613 u104 104),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3519,(R Z7633 u28 28),(R u1 Z4 1)⟩,⟨(R u7 Z714 7),Z4958,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5622 u43 43) u107 107),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 Z2382 126),Z6706,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z4192,Z7791,(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z906 84),Z5214,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1736,(R (R Z5722 u43 43) u107 107),Z1736,Z1736⟩,⟨Z2656,(R Z6907 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z335 7),Z4424,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1123 u94 94),Z5346,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1868 u116 116),Z5854,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7122,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4600 u43 43) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u121 Z1277 121),Z5448,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u48 Z2044 48),Z6306,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z7449 u28 28),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3647,(R Z7693 u28 28),(R u65 Z22 65)⟩,⟨(R u71 Z751 71),Z4997,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1606,Z5650,Z1606,Z1606⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z6762 u116 116),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4253,Z7827,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z950 84),(R (R Z5249 u43 43) u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1758,Z5750,Z1758,Z1758⟩,⟨Z2677,(R Z6949 u28 28),Z2677,Z2677⟩⟩,⟨⟨(R Z386 u104 104),Z4462,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u71 Z1158 71),Z5365,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1908,(R Z5990 u28 28),Z1908,Z1908⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7171,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u76 Z589 76),Z4639,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5468,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u121 Z2128 121),Z6422,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3325,(R Z7486 u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3795,(R Z7738 u28 28),(R u1 Z38 1)⟩,⟨Z811,(R (R Z5024 u43 43) u107 107),Z811,Z811⟩,⟨(R Z1654 u94 94),(R (R Z5672 u43 43) u107 107),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u57 Z2525 57),(R Z6847 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z293,Z4290,Z293,Z293⟩,⟨(R u84 Z1017 84),(R (R Z5279 u43 43) u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1814,(R Z5779 u117 117),Z1814,Z1814⟩,⟨(R u126 Z2813 126),(R Z6995 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z440,Z4516,Z440,Z440⟩,⟨Z1202,(R (R (R Z5386 u43 43) u107 107) u117 117),Z1202,Z1202⟩,⟨Z1956,Z6054,Z1956,Z1956⟩,⟨Z3018,(R Z7273 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u93 Z631 93),(R Z4713 u117 117),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1389,(R Z5495 u117 117),Z1389,Z1389⟩,⟨Z2187,Z6518,Z2187,Z2187⟩,⟨Z3384,(R Z7527 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4058,(R Z7756 u28 28),(R u65 Z70 65)⟩,⟨Z873,Z5054,Z873,Z873⟩,⟨(R u65 Z1701 65),Z5699,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2605,Z6885,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z318 71),Z4321,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1076,Z5314,Z1076,Z1076⟩,⟨Z1830,(R (R Z5808 u43 43) u107 107),Z1830,Z1830⟩,⟨Z2848,(R Z7032 u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u76 Z477 76),Z4565,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1224,(R Z5413 u117 117),Z1224,Z1224⟩,⟨(R u7 Z1992 7),Z6138,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7337,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z679,Z4935,Z679,Z679⟩,⟨(R u76 Z1432 76),Z5600,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6622 u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3445,(R Z7588 u28 28),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3546,(R Z7649 u28 28),(R u1 Z9 1)⟩,⟨(R u7 Z722 7),Z4963,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u63 Z1563 63),(R Z5628 u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u126 Z2394 126),Z6718,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z4208,(R Z7801 u116 116),(R u84 (R u76 Z184 76) 84)⟩,⟨Z910,Z5219,Z910,Z910⟩,⟨Z1743,(R Z5728 u117 117),Z1743,Z1743⟩,⟨(R Z2660 u116 116),(R Z6922 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4434 u43 43) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1128 u94 94),Z5350,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1873,Z5860,Z1873,Z1873⟩,⟨(R (R Z2925 u104 104) u116 116),(R (R Z7132 u28 28) u104 104),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u76 Z577 76),(R (R (R Z4606 u43 43) u107 107) u117 117),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5452,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2053,Z6338,Z2053,Z2053⟩,⟨(R u126 Z3301 126),Z7458,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3663,Z7698,(R u65 Z26 65)⟩,⟨Z772,Z5006,Z772,Z772⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5657,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u48 Z2463 48),(R Z6791 u116 116),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z267,Z4264,(R Z7834 u104 104),Z267⟩,⟨Z961,Z5256,Z961,Z961⟩,⟨Z1762,(R (R (R Z5757 u43 43) u107 107) u117 117),Z1762,Z1762⟩,⟨(R Z2689 u20 20),(R Z6961 u28 28),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4478 u43 43) u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1167 71),Z5370,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1922 u117 117),Z6006,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2953 121),(R Z7192 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z593 76),Z4644,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1369,(R (R Z5473 u43 43) u107 107),Z1369,Z1369⟩,⟨Z2151,(R Z6442 u116 116),Z2151,Z2151⟩,⟨Z3352,(R Z7502 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,(R (R Z7743 u28 28) u104 104),(R u1 Z42 1)⟩,⟨(R u65 Z840 65),Z5030,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,(R (R Z5677 u43 43) u107 107),Z1659,Z1659⟩,⟨(R u121 Z2547 121),(R Z6861 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z297,Z4296,Z297,Z297⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5283 u43 43) u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1818,(R Z5784 u117 117),Z1818,Z1818⟩,⟨(R Z2821 u117 117),(R Z7000 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z457,(R Z4539 u117 117),Z457,Z457⟩,⟨(R Z1207 u20 20),Z5392,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z1971 u104 104),Z6074,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7288 u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u93 Z641 93),Z4723,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1393,(R Z5503 u117 117),Z1393,Z1393⟩,⟨(R u48 Z2254 48),(R Z6542 u28 28),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3390,Z7539,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4076,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z887 u20 20),Z5198,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1712,Z5705,Z1712,Z1712⟩,⟨Z2611,Z6889,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z322 71),Z4328,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1088,(R (R Z5318 u43 43) u107 107),Z1088,Z1088⟩,⟨Z1834,(R (R Z5814 u43 43) u107 107),Z1834,Z1834⟩,⟨(R (R Z2873 u117 117) u127 127),Z7069,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u76 Z481 76),Z4572,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1228,Z5433,Z1228,Z1228⟩,⟨(R u7 Z1997 7),Z6158,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3119 u116 116),(R Z7365 u104 104),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z687,Z4942,Z687,Z687⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5605,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2326,Z6650,Z2326,Z2326⟩,⟨Z3471,(R (R Z7592 u28 28) u104 104),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3613,Z7667,(R u1 Z14 1)⟩,⟨(R u71 Z736 71),Z4983,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u93 Z1580 93),(R Z5639 u117 117),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u48 Z2405 48),Z6725,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z194,Z4232,(R (R Z7810 u104 104) u116 116),Z194⟩,⟨(R Z938 u20 20),Z5237,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1750,(R Z5739 u117 117),Z1750,Z1750⟩,⟨(R Z2664 u116 116),(R Z6927 u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z343 7),Z4446,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),Z5355,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1879,Z5954,Z1879,Z1879⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z7153 u104 104),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4611 u43 43) u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1322,Z5458,Z1322,Z1322⟩,⟨(R u57 Z2093 57),Z6370,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3317,(R Z7469 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3689,(R Z7726 u104 104),(R u65 Z30 65)⟩,⟨(R u76 Z785 76),(R (R Z5012 u43 43) u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1639,Z5661,Z1639,Z1639⟩,⟨(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R Z6813 u104 104),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨Z285,Z4270,(R (R Z7844 u104 104) u116 116),Z285⟩,⟨(R u84 Z999 84),Z5266,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1787 u43 43),Z5763,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2735,Z6975,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z421 65),Z4492,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),Z5376,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1928,(R Z6022 u116 116),Z1928,Z1928⟩,⟨(R u121 Z2961 121),(R Z7217 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z597 76),Z4683,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1374,(R (R Z5478 u43 43) u107 107),Z1374,Z1374⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6466,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3359,(R Z7507 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R Z7747 u28 28),(R u65 Z62 65)⟩,⟨(R u65 Z849 65),Z5042,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1674 1),(R Z5683 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2564,(R Z6867 u116 116),Z2564,Z2564⟩⟩,⟨⟨(R u7 Z306 7),Z4301,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1030,Z5290,Z1030,Z1030⟩,⟨Z1822,(R (R (R Z5792 u43 43) u107 107) u117 117),Z1822,Z1822⟩,⟨(R u63 Z2830 63),(R Z7017 u104 104),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R Z461 u12 12),Z4545,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1213 84),Z5403,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1975,(R Z6094 u116 116),Z1975,Z1975⟩,⟨(R u121 Z3048 121),Z7304,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z653,Z4924,Z653,Z653⟩,⟨Z1424,(R (R Z5589 u43 43) u107 107),Z1424,Z1424⟩,⟨(R u76 Z2283 76),(R (R Z6562 u28 28) u116 116),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3422,(R Z7550 u116 116),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4098,(R Z7765 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z895,Z5203,Z895,Z895⟩,⟨Z1723,Z5712,Z1723,Z1723⟩,⟨Z2620,Z6893,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z327 71),Z4345,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5323 u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1838,Z5826,Z1838,Z1838⟩,⟨(R (R Z2877 u117 117) u127 127),Z7075,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z485,Z4578,Z485,Z485⟩,⟨(R u57 Z1244 57),Z5438,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2021 71),(R Z6194 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3200 126),(R Z7383 u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z701 u94 94),Z4947,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u93 Z1484 93),Z5611,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2336,(R Z6666 u116 116),Z2336,Z2336⟩,⟨Z3495,(R Z7596 u28 28),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,Z7675,(R u1 Z18 1)⟩,⟨(R u71 Z745 71),Z4989,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1585,Z5644,Z1585,Z1585⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z6743 u104 104),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4240 u117 117),(R Z7821 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z943,Z5242,Z943,Z943⟩,⟨Z1754,Z5744,Z1754,Z1754⟩,⟨Z2669,(R Z6936 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z363 71),Z4452,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),Z5360,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1897,Z5974,Z1897,Z1897⟩,⟨(R u57 Z2941 57),(R Z7164 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4615 u43 43) u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1339 u94 94),Z5462,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u121 Z2115 121),Z6390,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3321,(R (R Z7481 u104 104) u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3706,Z7731,(R u65 Z34 65)⟩,⟨(R u76 Z796 76),Z5018,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1649,Z5667,Z1649,Z1649⟩,⟨(R u57 Z2512 57),(R Z6841 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z289,(R (R Z4279 u43 43) u107 107),(R Z7849 u116 116),Z289⟩,⟨(R u84 Z1007 84),Z5272,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1794,Z5774,Z1794,Z1794⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6982 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4500 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1191,Z5380,Z1191,Z1191⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6038,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7254 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z621,(R Z4696 u117 117),Z621,Z621⟩,⟨Z1379,(R Z5484 u117 117),Z1379,Z1379⟩,⟨Z2180,(R Z6494 u28 28),Z2180,Z2180⟩,⟨Z3376,Z7518,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3935,(R (R Z7752 u28 28) u116 116),(R u65 Z66 65)⟩,⟨Z859,(R Z5047 u117 117),Z859,Z859⟩,⟨(R u65 Z1694 65),(R Z5694 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z6876 u104 104) u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z314 7),Z4305,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u93 Z1051 93),Z5305,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1826,(R (R (R Z5803 u43 43) u107 107) u117 117),Z1826,Z1826⟩,⟨(R u63 Z2839 63),Z7024,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4554 u43 43) u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u84 Z1220 84),(R Z5408 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1984 7),Z6114,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3079,Z7316,Z3079,Z3079⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z4928 u43 43) u107 107),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5594 u117 117),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2295,Z6590,Z2295,Z2295⟩,⟨Z3428,Z7561,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4114,(R Z7771 u104 104),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z902 84),Z5210,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1731,(R (R Z5717 u43 43) u107 107),Z1731,Z1731⟩,⟨(R Z2635 u179 179),Z6897,(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R u71 Z331 71),Z4359,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1112,Z5341,Z1112,Z1112⟩,⟨Z1859,(R Z5832 u117 117),Z1859,Z1859⟩,⟨Z2888,Z7079,Z2888,Z2888⟩⟩,⟨⟨(R Z514 u12 12),Z4583,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1270 121),Z5443,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u48 Z2032 48),Z6270,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u126 Z3205 126),(R Z7413 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z705,Z4954,Z705,Z705⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5617 u43 43) u107 107),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R Z2345 u125 125),(R Z6686 u104 104),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3503,Z7615,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3521,Z7636,(R u1 Z5 1)⟩,⟨(R u7 Z716 7),Z4960,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,(R (R Z5623 u43 43) u107 107),Z1553,Z1553⟩,⟨(R u126 Z2384 126),(R Z6710 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z4203,(R Z7798 u104 104),(R u84 (R u76 Z181 76) 84)⟩,⟨Z907,Z5216,Z907,Z907⟩,⟨Z1739,(R (R Z5723 u43 43) u107 107),Z1739,Z1739⟩,⟨Z2657,Z6913,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z336 7),Z4428,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1124 u94 94),Z5347,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5855,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7124,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4602 u43 43) u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5449,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u48 Z2045 48),(R Z6310 u28 28),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z7450 u28 28),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3649,(R Z7694 u28 28),(R u65 Z23 65)⟩,⟨Z754,(R Z4998 u117 117),Z754,Z754⟩,⟨Z1614,Z5653,Z1614,Z1614⟩,⟨(R (R Z2453 u107 107) u127 127),Z6767,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩⟩,⟨⟨Z247,Z4255,(R Z7828 u116 116),Z247⟩,⟨(R u84 Z952 84),Z5250,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1759,(R (R Z5753 u43 43) u107 107),Z1759,Z1759⟩,⟨Z2678,Z6953,Z2678,Z2678⟩⟩,⟨⟨Z387,Z4472,Z387,Z387⟩,⟨(R u71 Z1161 71),Z5367,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1919,Z5994,Z1919,Z1919⟩,⟨(R u121 Z2949 121),Z7173,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u76 Z590 76),Z4641,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5469 u117 117),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R Z2131 u107 107),(R Z6430 u104 104),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3326,Z7487,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R Z7740 u28 28),(R u1 Z39 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5025 u43 43) u107 107) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1655 u94 94),(R (R Z5674 u43 43) u107 107),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u121 Z2535 121),Z6856,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z294,Z4291,Z294,Z294⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5280 u43 43) u107 107),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1815 u107 107),Z5780,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 Z2815 126),(R (R Z6996 u28 28) u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z446,(R (R Z4520 u43 43) u107 107),Z446,Z446⟩,⟨(R Z1203 u20 20),(R (R Z5387 u43 43) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1957,Z6058,Z1957,Z1957⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7276 u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z632,(R Z4714 u117 117),Z632,Z632⟩,⟨Z1390,Z5496,Z1390,Z1390⟩,⟨Z2188,(R Z6526 u116 116),Z2188,Z2188⟩,⟨Z3385,(R (R Z7529 u28 28) u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4060,(R (R Z7757 u28 28) u116 116),(R u65 Z71 65)⟩,⟨Z882,Z5193,Z882,Z882⟩,⟨(R u65 Z1703 65),Z5700,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2607 u116 116),Z6886,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4322,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1077,Z5315,Z1077,Z1077⟩,⟨Z1831,(R (R Z5809 u43 43) u107 107),Z1831,Z1831⟩,⟨Z2857,Z7033,Z2857,Z2857⟩⟩,⟨⟨(R u76 Z478 76),Z4566,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u84 Z1225 84),Z5415,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1993 7),Z6142,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3103,(R Z7338 u104 104),Z3103,Z3103⟩⟩,⟨⟨Z680,Z4937,Z680,Z680⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5602,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6634 u104 104),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3446,(R Z7589 u28 28),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3547,(R (R Z7650 u28 28) u116 116),(R u1 Z11 1)⟩,⟨(R u7 Z723 7),Z4964,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u63 Z1571 63),Z5629,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2396 u112 112),Z6719,(R Z2396 u112 112),(R Z2396 u112 112)⟩⟩,⟨⟨(R u76 Z185 76),Z4215,Z7804,(R u76 Z185 76)⟩,⟨Z915,Z5220,Z915,Z915⟩,⟨Z1744,Z5729,Z1744,Z1744⟩,⟨(R Z2661 u116 116),Z6924,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4435 u43 43) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1129,Z5352,Z1129,Z1129⟩,⟨Z1874,(R Z5864 u117 117),Z1874,Z1874⟩,⟨(R Z2926 u116 116),(R Z7134 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u76 Z578 76),(R (R (R Z4607 u43 43) u107 107) u117 117),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5454,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2083,(R Z6342 u116 116),Z2083,Z2083⟩,⟨(R u126 Z3303 126),(R Z7463 u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3665,(R Z7707 u104 104),(R u65 Z27 65)⟩,⟨(R u48 Z774 48),Z5007,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5658,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u48 Z2472 48),Z6794,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨Z268,Z4266,(R Z7838 u116 116),Z268⟩,⟨Z969,(R (R Z5259 u43 43) u107 107),Z969,Z969⟩,⟨Z1763,(R (R Z5758 u43 43) u107 107),Z1763,Z1763⟩,⟨(R Z2690 u20 20),Z6965,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4480 u43 43) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),Z5371,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1923 u117 117),(R Z6010 u104 104),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2955 121),Z7193,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z594 76),Z4676,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1370,(R (R Z5475 u43 43) u107 107),Z1370,Z1370⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6446,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3353,Z7503,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,(R Z7744 u28 28),(R u1 Z43 1)⟩,⟨(R u65 Z843 65),(R Z5032 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),(R (R Z5678 u43 43) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),(R Z6864 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z298,(R Z4298 u117 117),Z298,Z298⟩,⟨(R (R u84 Z1022 84) u116 116),Z5287,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1819,Z5786,Z1819,Z1819⟩,⟨Z2825,Z7003,Z2825,Z2825⟩⟩,⟨⟨Z458,(R Z4540 u117 117),Z458,Z458⟩,⟨(R u84 Z1209 84),(R Z5393 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z1972 u104 104),(R Z6082 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7297 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u93 Z644 93),Z4724,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1421,(R Z5504 u117 117),Z1421,Z1421⟩,⟨Z2256,(R (R Z6550 u28 28) u104 104),Z2256,Z2256⟩,⟨Z3412,(R Z7541 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4080,(R (R Z7762 u28 28) u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z891 84),(R (R Z5199 u43 43) u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1717,(R (R Z5708 u43 43) u107 107),Z1717,Z1717⟩,⟨(R Z2612 u116 116),Z6890,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4329,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5319,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1835,Z5823,Z1835,Z1835⟩,⟨(R Z2874 u117 117),Z7071,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4573 u117 117),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1232,(R (R Z5434 u43 43) u107 107),Z1232,Z1232⟩,⟨(R u71 Z2016 71),(R Z6162 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3120,Z7373,Z3120,Z3120⟩⟩,⟨⟨Z689,(R (R Z4943 u43 43) u107 107),Z689,Z689⟩,⟨(R u84 Z1438 84),Z5606,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2330,(R Z6654 u104 104),Z2330,Z2330⟩,⟨Z3472,(R Z7593 u28 28),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3632,(R Z7668 u104 104),(R u1 Z15 1)⟩,⟨(R u71 Z739 71),Z4985,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u93 Z1581 93),Z5640,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z6726 u104 104),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4233,(R Z7811 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z940 u20 20),(R (R Z5238 u43 43) u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1751,Z5740,Z1751,Z1751⟩,⟨Z2665,Z6928,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z344 7),Z4447,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),Z5357,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1888,Z5958,Z1888,Z1888⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z7156 u116 116),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4612 u43 43) u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1336 u94 94),Z5459,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u57 Z2100 57),Z6374,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3318,Z7471,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,Z7727,(R u65 Z31 65)⟩,⟨Z787,Z5015,Z787,Z787⟩,⟨Z1640,(R (R Z5663 u43 43) u107 107),Z1640,Z1640⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),Z6818,(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨Z286,Z4272,(R Z7845 u104 104),Z286⟩,⟨(R u84 Z1001 84),(R (R Z5268 u43 43) u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1788,(R Z5764 u117 117),Z1788,Z1788⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6976,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z422 65),Z4494,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),Z5377,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1931,Z6026,Z1931,Z1931⟩,⟨(R u121 Z2962 121),(R Z7251 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z598 76),Z4684,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1375,(R (R Z5479 u43 43) u107 107),Z1375,Z1375⟩,⟨Z2164,(R Z6474 u104 104),Z2164,Z2164⟩,⟨Z3372,Z7509,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3899,(R (R Z7749 u28 28) u104 104),(R u65 Z63 65)⟩,⟨(R u65 Z851 65),(R Z5043 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1680 u161 161),Z5684,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨Z2570,(R Z6869 u104 104),Z2570,Z2570⟩⟩,⟨⟨(R u7 Z308 7),Z4302,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1044 u29 29),Z5298,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1823,(R (R Z5793 u43 43) u107 107),Z1823,Z1823⟩,⟨(R u63 Z2833 63),(R Z7020 u116 116),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R Z462 u12 12),Z4546,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u84 Z1215 84),(R Z5404 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z1976 u104 104),Z6098,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z3059 121),Z7308,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z654,Z4925,Z654,Z654⟩,⟨(R u84 Z1425 84),Z5590,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u76 Z2284 76),(R Z6566 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3424,Z7553,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4104,(R (R Z7766 u28 28) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z897,(R Z5204 u117 117),Z897,Z897⟩,⟨Z1724,(R Z5713 u117 117),Z1724,Z1724⟩,⟨Z2623,Z6894,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z328 71),Z4347,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1103,Z5324,Z1103,Z1103⟩,⟨Z1846,(R Z5828 u117 117),Z1846,Z1846⟩,⟨Z2878,Z7076,Z2878,Z2878⟩⟩,⟨⟨Z486,Z4580,Z486,Z486⟩,⟨(R u57 Z1245 57),(R Z5439 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2022 71),Z6218,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3201 126),(R Z7388 u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4948 u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u93 Z1485 93),Z5612,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2339,(R Z6674 u104 104),Z2339,Z2339⟩,⟨Z3498,(R Z7607 u104 104),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R Z7676 u116 116),(R u65 Z19 65)⟩,⟨(R u71 Z746 71),Z4992,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u93 Z1590 93),Z5645,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6746 u116 116),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4243,(R Z7823 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z945 84),(R Z5243 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1755,Z5745,Z1755,Z1755⟩,⟨Z2671,Z6940,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z365 71),(R Z4454 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),Z5361,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1898,Z5978,Z1898,Z1898⟩,⟨(R u57 Z2945 57),(R (R Z7165 u104 104) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4616 u43 43) u107 107),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1340 u94 94),(R (R Z5464 u43 43) u107 107),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u121 Z2117 121),(R Z6394 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3322,(R Z7482 u104 104),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z35,Z3756,(R Z7733 u28 28),Z35⟩,⟨Z798,Z5019,Z798,Z798⟩,⟨Z1650,(R Z5668 u117 117),Z1650,Z1650⟩,⟨(R u57 Z2515 57),(R (R Z6843 u28 28) u104 104),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z290,(R (R Z4280 u43 43) u107 107),(R Z7851 u116 116),Z290⟩,⟨(R u84 Z1008 84),(R Z5273 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1797,(R Z5775 u117 117),Z1797,Z1797⟩,⟨(R (R Z2745 u61 61) u181 181),Z6986,(R (R Z2745 u61 61) u181 181),(R (R Z2745 u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z430 65),Z4504,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1196,(R (R Z5382 u43 43) u107 107),Z1196,Z1196⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6042,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7255 u28 28) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z625 u29 29),Z4700,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1384,Z5485,Z1384,Z1384⟩,⟨Z2183,Z6506,Z2183,Z2183⟩,⟨Z3378,(R Z7520 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3951,(R Z7753 u28 28),(R u65 Z67 65)⟩,⟨Z864,Z5049,Z864,Z864⟩,⟨(R u65 Z1695 65),Z5695,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6879 u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z315 7),Z4306,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u93 Z1054 93),(R Z5307 u117 117),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1827,(R (R Z5804 u43 43) u107 107),Z1827,Z1827⟩,⟨(R u63 Z2840 63),(R Z7025 u116 116),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z472,(R (R Z4555 u43 43) u107 107),Z472,Z472⟩,⟨(R u84 Z1221 84),Z5409,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u7 Z1986 7),Z6118,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7322 u28 28),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4931,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1429 84),Z5596,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2310,Z6602,Z2310,Z2310⟩,⟨Z3430,Z7563,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4115,Z7776,(R Z163 u12 12)⟩,⟨(R u84 Z903 84),Z5211,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1732,(R (R Z5719 u43 43) u107 107),Z1732,Z1732⟩,⟨Z2651,Z6898,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z332 71),Z4361,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1114,Z5342,Z1114,Z1114⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5833 u117 117),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2897,Z7091,Z2897,Z2897⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R Z4590 u43 43) u107 107),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u121 Z1271 121),Z5444,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u48 Z2035 48),Z6278,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u126 Z3207 126),Z7428,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4955,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5619 u43 43) u107 107),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R Z2346 u125 125),Z6690,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3505,(R Z7616 u116 116),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,(R Z7641 u116 116),(R u1 Z6 1)⟩,⟨(R u7 Z719 7),Z4961,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u63 Z1560 63),Z5626,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u126 Z2391 126),Z6713,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u76 Z182 76),Z4204,Z7799,(R u76 Z182 76)⟩,⟨Z908,Z5217,Z908,Z908⟩,⟨Z1740,Z5726,Z1740,Z1740⟩,⟨Z2658,Z6919,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z337 7),Z4430,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1126 u94 94),(R Z5348 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5857 u117 117),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2908,Z7127,Z2908,Z2908⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4603 u43 43) u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5450 u117 117),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u48 Z2047 48),(R Z6330 u104 104),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R Z7451 u28 28) u116 116),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3651,(R (R Z7695 u28 28) u116 116),(R u65 Z24 65)⟩,⟨Z758,Z5000,Z758,Z758⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z5654 u43 43) u107 107),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u48 Z2459 48),Z6786,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨Z263,Z4261,(R Z7830 u116 116),Z263⟩,⟨Z956,Z5253,Z956,Z956⟩,⟨Z1760,(R (R Z5755 u43 43) u107 107),Z1760,Z1760⟩,⟨Z2680,Z6956,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z389 1),Z4474,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),Z5368,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1920 u117 117),Z5998,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2951 121),(R Z7178 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z591 76),Z4642,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R Z1365 u28 28) u155 155),Z5470,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2136,Z6434,Z2136,Z2136⟩,⟨Z3327,(R Z7488 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3800,(R Z7741 u28 28),(R u1 Z40 1)⟩,⟨(R u1 Z817 1),(R (R Z5026 u43 43) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1656 u94 94),(R (R Z5675 u43 43) u107 107),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2541 121),(R Z6858 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z295,Z4292,Z295,Z295⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R (R Z5281 u43 43) u107 107) u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1816 u107 107),Z5781,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u126 Z2816 126),(R Z6998 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z447,Z4523,Z447,Z447⟩,⟨(R Z1205 u20 20),(R (R Z5388 u43 43) u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1959,Z6066,Z1959,Z1959⟩,⟨(R u57 Z3020 57),(R Z7283 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4715 u117 117),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1391,Z5497,Z1391,Z1391⟩,⟨Z2242,Z6530,Z2242,Z2242⟩,⟨Z3386,(R Z7530 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z88,Z4062,(R (R Z7759 u28 28) u104 104),Z88⟩,⟨Z884,Z5195,Z884,Z884⟩,⟨(R u65 Z1704 65),(R Z5702 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2608 u116 116),Z6887,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4323,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1079,Z5316,Z1079,Z1079⟩,⟨Z1832,(R (R (R Z5811 u43 43) u107 107) u117 117),Z1832,Z1832⟩,⟨Z2858,(R Z7058 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u76 Z479 76),Z4567,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u84 Z1226 84),Z5431,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u7 Z1995 7),(R Z6150 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3116,(R Z7354 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z682,Z4940,Z682,Z682⟩,⟨(R u84 Z1435 84),Z5603,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6642,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3447,(R Z7590 u28 28),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3550,(R Z7651 u28 28),(R u1 Z12 1)⟩,⟨(R u7 Z725 7),Z4981,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u63 Z1572 63),Z5630,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2401,Z6720,Z2401,Z2401⟩⟩,⟨⟨(R u84 Z186 84),Z4216,(R Z7808 u104 104),(R u84 Z186 84)⟩,⟨Z917,Z5235,Z917,Z917⟩,⟨Z1746,Z5730,Z1746,Z1746⟩,⟨(R Z2662 u116 116),Z6925,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4436 u43 43) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),Z5353,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1876,Z5866,Z1876,Z1876⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7136 u28 28),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u76 Z579 76),(R (R (R Z4608 u43 43) u107 107) u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z5455 u43 43) u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u57 Z2089 57),Z6354,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3305 126),Z7464,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3666,(R Z7713 u104 104),(R u65 Z28 65)⟩,⟨(R u48 Z778 48),(R Z5008 u117 117),(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1637,(R Z5659 u117 117),Z1637,Z1637⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),Z6795,(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩⟩,⟨⟨Z269,Z4268,Z7841,Z269⟩,⟨(R u84 Z997 84),Z5263,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1764,(R (R Z5759 u43 43) u107 107),Z1764,Z1764⟩,⟨(R Z2691 u20 20),(R Z6972 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u65 Z415 65),Z4490,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),(R (R Z5373 u43 43) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1924,Z6014,Z1924,Z1924⟩,⟨(R u121 Z2956 121),Z7199,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4679 u117 117),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1372,(R (R Z5476 u43 43) u107 107),Z1372,Z1372⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6450,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3355,Z7504,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R Z7745 u28 28),(R u1 Z44 1)⟩,⟨(R u65 Z845 65),Z5033,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1666 1),Z5681,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2556 u117 117),Z6865,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4299 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1023,(R Z5288 u117 117),Z1023,Z1023⟩,⟨Z1820,(R (R Z5790 u43 43) u107 107),Z1820,Z1820⟩,⟨Z2826,Z7010,Z2826,Z2826⟩⟩,⟨⟨Z459,Z4543,Z459,Z459⟩,⟨Z1210,Z5394,Z1210,Z1210⟩,⟨(R Z1973 u104 104),Z6086,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z3033 57),Z7298,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z647,Z4921,Z647,Z647⟩,⟨(R u84 Z1422 84),Z5506,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u48 Z2259 48),(R Z6554 u28 28),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3413,Z7545,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4082,(R Z7763 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z892 84),Z5200,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1718,Z5709,Z1718,Z1718⟩,⟨Z2613,(R Z6891 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z325 71),Z4331,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5321,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1836,(R Z5824 u117 117),Z1836,Z1836⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7072 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z483,(R Z4574 u117 117),Z483,Z483⟩,⟨Z1235,Z5435,Z1235,Z1235⟩,⟨(R u71 Z2018 71),Z6166,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3121 u116 116),(R Z7378 u104 104),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z693,Z4944,Z693,Z693⟩,⟨(R u76 Z1439 76),(R (R Z5608 u43 43) u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2332,Z6658,Z2332,Z2332⟩,⟨Z3489,(R Z7594 u28 28),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3633,(R Z7671 u116 116),(R u1 Z16 1)⟩,⟨(R u71 Z740 71),Z4986,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u93 Z1582 93),Z5641,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u63 (R u48 Z2411 48) 63),(R Z6729 u116 116),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4236,Z7812,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z941 u20 20),Z5239,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1752,Z5741,Z1752,Z1752⟩,⟨Z2667,(R Z6930 u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z361 71),Z4448,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),Z5358,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1893,Z5962,Z1893,Z1893⟩,⟨(R u57 Z2939 57),(R Z7158 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4613 u43 43) u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1337 u94 94),(R Z5460 u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u57 Z2102 57),(R Z6382 u104 104),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3319,(R Z7472 u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,(R Z7728 u116 116),(R u65 Z32 65)⟩,⟨(R u76 Z790 76),Z5016,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1641,Z5664,Z1641,Z1641⟩,⟨Z2507,Z6823,Z2507,Z2507⟩⟩,⟨⟨Z287,Z4274,(R (R Z7846 u104 104) u116 116),Z287⟩,⟨(R u84 Z1002 84),Z5269,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1790 u43 43),Z5765,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6977 u104 104),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z424 65),Z4496,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,(R Z5378 u117 117),Z1182,Z1182⟩,⟨Z1937,Z6030,Z1937,Z1937⟩,⟨(R u121 Z2963 121),(R (R Z7252 u28 28) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z599,Z4686,Z599,Z599⟩,⟨Z1376,Z5482,Z1376,Z1376⟩,⟨Z2171,Z6478,Z2171,Z2171⟩,⟨Z3373,(R Z7510 u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3906,(R Z7750 u28 28),(R u65 Z64 65)⟩,⟨(R u65 Z854 65),Z5044,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),Z5685,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,(R Z6874 u104 104),Z2576,Z2576⟩⟩,⟨⟨(R u7 Z309 7),Z4303,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1046,(R Z5299 u117 117),Z1046,Z1046⟩,⟨Z1824,(R (R Z5794 u43 43) u107 107),Z1824,Z1824⟩,⟨(R u63 Z2834 63),(R Z7022 u104 104),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u76 Z467 76),Z4547,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1217,Z5405,Z1217,Z1217⟩,⟨Z1977,Z6102,Z1977,Z1977⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7310 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z657,Z4926,Z657,Z657⟩,⟨(R u76 Z1426 76),Z5592,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2288 76),(R Z6582 u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3425,(R Z7557 u104 104),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4106 u117 117),(R Z7767 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z899,Z5206,Z899,Z899⟩,⟨Z1726,Z5714,Z1726,Z1726⟩,⟨Z2632,Z6895,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z329 71),Z4348,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1105,Z5325,Z1105,Z1105⟩,⟨Z1848,Z5829,Z1848,Z1848⟩,⟨Z2884,(R Z7077 u104 104),Z2884,Z2884⟩⟩,⟨⟨Z491,Z4581,Z491,Z491⟩,⟨(R u121 Z1265 121),Z5440,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2023 71),Z6222,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3202 126),(R Z7393 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z703 u94 94),Z4949,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u93 Z1487 93),(R Z5613 u117 117),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2342 u125 125),(R Z6678 u104 104),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3500,Z7609,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R Z7679 u104 104),(R u65 Z20 65)⟩,⟨(R u71 Z748 71),(R (R Z4993 u43 43) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u93 Z1591 93),(R Z5647 u117 117),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z6757,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4244,(R Z7824 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z947 84),Z5244,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1756,(R Z5747 u117 117),Z1756,Z1756⟩,⟨Z2672,Z6943,Z2672,Z2672⟩⟩,⟨⟨(R u71 Z366 71),Z4459,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),Z5363,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1899,Z5982,Z1899,Z1899⟩,⟨(R u57 Z2946 57),(R Z7166 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z587 76),Z4627,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1341,Z5465,Z1341,Z1341⟩,⟨(R u121 Z2119 121),Z6406,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3323,Z7483,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,(R (R Z7736 u28 28) u104 104),(R u1 Z36 1)⟩,⟨(R u76 Z801 76),(R (R Z5021 u43 43) u107 107),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1652,Z5669,Z1652,Z1652⟩,⟨(R u57 Z2518 57),(R Z6845 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z291,Z4282,(R Z7852 u116 116),Z291⟩,⟨(R u84 Z1010 84),Z5275,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1803,Z5776,Z1803,Z1803⟩,⟨(R u126 Z2809 126),Z6988,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4506,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1197,(R (R Z5384 u43 43) u107 107),Z1197,Z1197⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6046,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7256 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4711 u117 117),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1385,Z5486,Z1385,Z1385⟩,⟨Z2185,Z6510,Z2185,Z2185⟩,⟨Z3380,(R Z7525 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3959 u117 117),(R (R Z7754 u28 28) u104 104),(R u65 Z68 65)⟩,⟨Z869,(R Z5051 u117 117),Z869,Z869⟩,⟨(R u65 Z1698 65),Z5696,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6881 u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z316 7),Z4307,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u93 Z1060 93),(R Z5308 u117 117),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1828,(R (R Z5805 u43 43) u107 107),Z1828,Z1828⟩,⟨(R u63 Z2842 63),Z7026,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z473,(R (R Z4556 u43 43) u107 107),Z473,Z473⟩,⟨Z1222,Z5410,Z1222,Z1222⟩,⟨(R u7 Z1987 7),Z6126,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7335,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4932,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u76 Z1430 76),Z5598,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2313,(R Z6610 u104 104),Z2313,Z2313⟩,⟨Z3441,(R Z7568 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4189,(R Z7777 u104 104),(R Z164 u20 20)⟩,⟨(R u84 Z904 84),Z5212,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1734,(R (R Z5720 u43 43) u107 107),Z1734,Z1734⟩,⟨Z2652,(R Z6899 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z333 71),Z4363,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1118,(R (R Z5343 u43 43) u107 107),Z1118,Z1118⟩,⟨(R Z1866 u104 104),Z5835,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7097 u28 28),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4591 u43 43) u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5445 u43 43) u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u48 Z2041 48),Z6282,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z7434 u28 28),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4956,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5620 u43 43) u107 107),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2347 u125 125),(R Z6694 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3506,(R Z7630 u116 116),Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39636 ok39636)
